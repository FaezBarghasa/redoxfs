use alloc::{
    boxed::Box,
    collections::{BTreeMap, VecDeque},
    vec::Vec,
};
use core::{
    cmp::{max, min},
    mem,
    ops::{Deref, DerefMut},
};
use syscall::error::{
    Error, Result, EEXIST, EINVAL, EIO, EISDIR, ENOENT, ENOSPC, ENOTDIR, ENOTEMPTY, ERANGE,
};

use crate::{
    blinktree::{BLinkBlockType, BLinkLeaf, BLinkTree},
    disk::BlockTypeHint,
    journal::JournalEntry,
    AllocEntry, AllocList, Allocator, BlockAddr, BlockData, BlockLevel, BlockList, BlockMeta,
    BlockPtr, BlockRaw, BlockTrait, DirEntry, DirList, Disk, FileSystem, Header, Node,
    NodeFlags, NodeLevelData, TreeData, TreeList, TreePtr, ALLOC_GC_THRESHOLD, BLOCK_SIZE,
    DIR_ENTRY_MAX_LENGTH, HEADER_RING, RECORD_LEVEL,
};
use std::cmp;

pub(crate) fn level_data(node: &TreeData<Node>) -> Result<&NodeLevelData> {
    node.data().level_data().ok_or_else(|| {
        #[cfg(feature = "log")]
        log::error!("LEVEL_DATA: NODE HAS INLINE DATA");
        Error::new(EIO)
    })
}

pub(crate) fn level_data_mut(node: &mut TreeData<Node>) -> Result<&mut NodeLevelData> {
    node.data_mut().level_data_mut().ok_or_else(|| {
        #[cfg(feature = "log")]
        log::error!("LEVEL_DATA_MUT: NODE HAS INLINE DATA");
        Error::new(EIO)
    })
}

pub trait AllocCtx {
    fn allocate(&mut self, _addr: BlockAddr) {}
    fn deallocate(&mut self, _addr: BlockAddr) {}
    fn owner(&self) -> Option<(u32, u32)> {
        None
    }
}

pub struct FsCtx;
impl AllocCtx for FsCtx {}

impl AllocCtx for TreeData<Node> {
    fn allocate(&mut self, addr: BlockAddr) {
        let blocks = self.data().blocks();
        self.data_mut().set_blocks(
            blocks
                .checked_add(addr.level().blocks::<u64>())
                .expect("node block count overflow"),
        );
    }

    fn deallocate(&mut self, addr: BlockAddr) {
        let blocks = self.data().blocks();
        self.data_mut().set_blocks(
            blocks
                .checked_sub(addr.level().blocks::<u64>())
                .expect("node block count underflow"),
        );
    }

    fn owner(&self) -> Option<(u32, u32)> {
        Some((self.data().uid(), self.data().gid()))
    }
}

/// A filesystem transaction.
pub struct Transaction<'a, D: Disk> {
    fs: &'a mut FileSystem<D>,
    header: Header,
    header_changed: bool,
    allocator: Allocator,
    allocator_log: VecDeque<AllocEntry>,
    deallocate: Vec<BlockAddr>,
    pub(crate) write_cache: BTreeMap<BlockAddr, Box<[u8]>>,
    shadow_cache: BTreeMap<BlockAddr, Box<[u8]>>,
}

impl<'a, D: Disk> Transaction<'a, D> {
    pub(crate) fn new(fs: &'a mut FileSystem<D>) -> Self {
        let header = fs.header().clone();
        let allocator = fs.allocator().clone();
        Self {
            fs,
            header,
            header_changed: false,
            allocator,
            allocator_log: VecDeque::new(),
            deallocate: Vec::new(),
            write_cache: BTreeMap::new(),
            shadow_cache: BTreeMap::new(),
        }
    }

    pub fn header(&self) -> &Header {
        &self.header
    }

    pub fn header_mut(&mut self) -> &mut Header {
        &mut self.header
    }

    pub(crate) fn allocator(&mut self) -> &mut Allocator {
        &mut self.allocator
    }

    pub(crate) fn write_cache(&self) -> &BTreeMap<BlockAddr, Box<[u8]>> {
        &self.write_cache
    }

    pub fn set_header_changed(&mut self, changed: bool) {
        self.header_changed = changed;
    }

    pub fn commit(self, squash: bool) -> Result<()> {
        // Finalize CoW changes. Deallocation of shadowed blocks is handled by `shadow_block`.
        self.journal_commit(squash)
    }

    pub fn rollback(self) -> Result<()> {
        // Discard write_cache, restore shadow_cache
        let block_offset = self.fs.block();
        for (addr, data) in self.shadow_cache.iter() {
            unsafe {
                self.fs
                    .disk()
                    .write_at(block_offset + addr.index(), &data)?;
            }
        }
        Ok(())
    }

    pub(crate) unsafe fn shadow_block<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: BlockPtr<T>,
    ) -> Result<BlockData<T>> {
        let mut block = self.read_block(ptr)?;
        if self.shadow_cache.contains_key(&ptr.addr()) {
            // Already shadowed
            return Ok(block);
        }

        self.shadow_cache
            .insert(ptr.addr(), block.data().to_vec().into_boxed_slice());

        // Allocate a new block and move the data.
        let old_addr = ptr.addr();
        let new_addr = self
            .allocate(&mut FsCtx, old_addr.meta())
            .ok_or_else(|| {
                println!("shadow_block ENOSPC: old_addr={:?}, free={}", old_addr, self.allocator.free());
                Error::new(ENOSPC)
            })?;
        block.swap_addr(new_addr);

        // Deallocate the old block
        self.deallocate(&mut FsCtx, old_addr);

        Ok(block)
    }

    pub(crate) unsafe fn shadow_or_alloc_block<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: BlockPtr<T>,
    ) -> Result<BlockData<T>> {
        if ptr.is_null() {
            let addr = self
                .allocate(&mut FsCtx, BlockMeta::default())
                .ok_or(Error::new(ENOSPC))?;
            let empty = T::empty(BlockLevel::default()).ok_or(Error::new(ENOENT))?;
            Ok(BlockData::new(addr, empty))
        } else {
            self.shadow_block(ptr)
        }
    }

    pub(crate) unsafe fn write_block<T: BlockTrait + Deref<Target = [u8]>>(
        &mut self,
        block: BlockData<T>,
    ) -> Result<BlockPtr<T>> {
        if block.addr().is_null() {
            return Err(Error::new(ENOENT));
        }

        self.allocator.increment_refcount(block.addr());

        self.write_cache.insert(
            block.addr(),
            block.data().deref().to_vec().into_boxed_slice(),
        );

        Ok(block.create_ptr())
    }

    pub fn read_block_with_hint<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: BlockPtr<T>,
        hint: BlockTypeHint,
    ) -> Result<BlockData<T>> {
        if ptr.is_null() {
            println!("read_block_with_hint: ptr is null!");
            return Err(Error::new(ENOENT));
        }

        println!(
            "read_block_with_hint: reading {:?}, write_cache keys: {:?}",
            ptr.addr(),
            self.write_cache.keys().collect::<Vec<_>>()
        );

        let mut data = T::empty(ptr.addr().level()).ok_or(Error::new(ENOENT))?;
        if let Some(raw) = self.write_cache.get(&ptr.addr()) {
            data.copy_from_slice(raw);
            let block = BlockData::new(ptr.addr(), data);
            let calc = block.create_ptr().hash();
            if calc == ptr.hash() {
                return Ok(block);
            } else {
                println!(
                    "read_block_with_hint: write_cache hit for {:?}, but HASH MISMATCH! Expected {}, got {}",
                    ptr.addr(),
                    ptr.hash(),
                    calc
                );
            }
        } else if let Some(raw) = self.shadow_cache.get(&ptr.addr()) {
            data.copy_from_slice(raw);
            let block = BlockData::new(ptr.addr(), data);
            let calc = block.create_ptr().hash();
            if calc == ptr.hash() {
                return Ok(block);
            } else {
                println!(
                    "read_block_with_hint: shadow_cache hit for {:?}, but HASH MISMATCH! Expected {}, got {}",
                    ptr.addr(),
                    ptr.hash(),
                    calc
                );
            }
        } else {
            let block_offset = self.fs.block();
            let disk_res = unsafe {
                self.fs.disk().read_at_with_hint(
                    block_offset + ptr.addr().index(),
                    &mut data,
                    hint,
                )
            };
            if let Err(e) = disk_res {
                println!("read_block_with_hint: disk read_at_with_hint failed for {:?}: {:?}", ptr.addr(), e);
                return Err(e);
            }
            self.fs.decrypt(&mut data, ptr.addr());
            let block = BlockData::new(ptr.addr(), data);
            let calculated = block.create_ptr().hash();
            if calculated == ptr.hash() {
                return Ok(block);
            } else {
                println!(
                    "read_block_with_hint: disk read for {:?}, but HASH MISMATCH! Expected {}, got {}",
                    ptr.addr(),
                    ptr.hash(),
                    calculated
                );
            }

            // Self-healing from mirrors if checksum failed
            for mirror_idx in 0..2 {
                let mut temp_data = T::empty(ptr.addr().level()).ok_or(Error::new(ENOENT))?;
                unsafe {
                    if let Ok(_) = self.fs.disk().read_mirror_at(
                        mirror_idx,
                        block_offset + ptr.addr().index(),
                        &mut temp_data,
                    ) {
                        self.fs.decrypt(&mut temp_data, ptr.addr());
                        let temp_block = BlockData::new(ptr.addr(), temp_data);
                        if temp_block.create_ptr().hash() == ptr.hash() {
                            println!("read_block_with_hint: healed from mirror {}", mirror_idx);
                            // Correct block found on mirror_idx!
                            let mut write_buf = temp_block.data().deref().to_vec();
                            self.fs.encrypt(&mut write_buf, ptr.addr());
                            self.fs.disk().write_at(
                                block_offset + ptr.addr().index(),
                                &write_buf,
                            )?;
                            return Ok(temp_block);
                        }
                    }
                }
            }
        }

        println!("read_block_with_hint: returning EIO for {:?}", ptr.addr());
        Err(Error::new(EIO))
    }

    pub fn read_block<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: BlockPtr<T>,
    ) -> Result<BlockData<T>> {
        self.read_block_with_hint(ptr, BlockTypeHint::Metadata)
    }

    pub fn journal_commit(mut self, squash: bool) -> Result<()> {
        // Sync allocator
        self.sync_allocator(squash)?;

        if self.write_cache.is_empty() && !self.header_changed {
            return Ok(());
        }

        // Journal Write
        let next_gen = self.header.generation() + 1;
        let journal_idx = next_gen % crate::journal::JOURNAL_SIZE_BLOCKS;
        let journal_block = crate::journal::JOURNAL_START_BLOCK + journal_idx;

        let mut journal_header = crate::journal::JournalHeader {
            magic: crate::journal::JOURNAL_HEADER_MAGIC.into(),
            generation: next_gen.into(),
            target_header_block: (next_gen % crate::HEADER_RING).into(),
            commit_state: 0.into(),
            ..Default::default()
        };

        let mut journal_data_block = journal_block + 1;
        for (i, (addr, raw)) in self.write_cache.iter_mut().enumerate() {
            if i >= crate::journal::MAX_JOURNAL_ENTRIES {
                // Should not happen with proper transaction splitting
                return Err(Error::new(ENOSPC));
            }

            self.fs.encrypt(raw, *addr);
            let hash_bytes = blake3::hash(raw);
            let hash_u64 = u64::from_le_bytes(hash_bytes.as_bytes()[0..8].try_into().unwrap());
            let entry = JournalEntry {
                block_index: (*addr).index().into(),
                generation: next_gen.into(),
                hash: hash_u64.into(),
            };
            journal_header.entries[i] = entry;
            unsafe { self.fs.disk().write_at(journal_data_block, raw.as_ref())? };
            journal_data_block += 1;
        }

        self.fs.disk().sync()?;

        // Write Journal Header (Phase 1: Writing)
        unsafe {
            let header_bytes = core::slice::from_raw_parts(
                &journal_header as *const _ as *const u8,
                crate::BLOCK_SIZE as usize,
            );
            self.fs.disk().write_at(journal_block, header_bytes)?;
        }

        self.fs.disk().sync()?;

        // Journal Commit (Phase 2: Committed)
        journal_header.commit_state = 1.into();
        unsafe {
            let header_bytes = core::slice::from_raw_parts(
                &journal_header as *const _ as *const u8,
                crate::BLOCK_SIZE as usize,
            );
            self.fs.disk().write_at(journal_block, header_bytes)?;
        }

        self.fs.disk().sync()?;

        // Checkpoint: Write data to their final locations
        for (i, (addr, raw)) in self.write_cache.iter().enumerate() {
            if i >= crate::journal::MAX_JOURNAL_ENTRIES {
                break;
            }
            unsafe {
                let block_offset = self.fs.block();
                self.fs
                    .disk()
                    .write_at(block_offset + addr.index(), raw.as_ref())?
            };
        }

        self.fs.disk().sync()?;

        // Update and write the main header
        let gen = self.header.update(self.fs.cipher_opt());
        let gen_block = gen % crate::HEADER_RING;
        unsafe {
            let block_offset = self.fs.block();
            self.fs
                .disk()
                .write_at(block_offset + gen_block, &self.header)?;
        }

        self.fs.disk().sync()?;

        // Update FS state
        unsafe {
            *self.fs.header_mut() = self.header;
            *self.fs.allocator_mut() = self.allocator;
        }

        Ok(())
    }

    pub(crate) fn sync_allocator(&mut self, force_squash: bool) -> Result<bool> {
        let mut changed = false;
        let mut alloc_ptr = self.header.alloc;
        let mut allocs = VecDeque::new();

        while !alloc_ptr.is_null() {
            let alloc = self.read_block(alloc_ptr)?;
            alloc_ptr = alloc.data().prev;
            allocs.push_front(alloc);
        }

        let gc_threshold = if force_squash { 0 } else { ALLOC_GC_THRESHOLD };

        if self.deallocate.len() > gc_threshold as usize {
            changed = true;

            let mut deallocated = 0;
            'deallocate: while let Some(addr) = self.deallocate.pop() {
                for alloc in allocs.iter_mut() {
                    let alloc_data: &mut AllocList = alloc.data_mut();
                    if alloc_data.deallocate(addr) {
                        deallocated += 1;
                        continue 'deallocate;
                    }
                }
            }
        }

        println!("sync_allocator: allocator_log len={}", self.allocator_log.len());
        for (idx, alloc) in allocs.iter().enumerate() {
            let non_null_count = alloc.data().entries.iter().filter(|e| !e.is_null()).count();
            println!("sync_allocator: allocs[{}] addr={:?}, non-null entries={}", idx, alloc.addr(), non_null_count);
        }

        if !self.allocator_log.is_empty() {
            changed = true;
            'allocator_log: while let Some(entry) = self.allocator_log.pop_front() {
                println!("sync_allocator: processing log entry index={}, count={}", entry.index(), entry.count());
                let mut inserted = false;
                for (idx, alloc) in allocs.iter_mut().enumerate() {
                    if alloc.data_mut().insert_entry(entry) {
                        println!("sync_allocator: successfully inserted into allocs[{}] addr={:?}", idx, alloc.addr());
                        inserted = true;
                        break;
                    }
                }
                if inserted {
                    continue 'allocator_log;
                }

                println!("sync_allocator: no space in existing allocs, allocating new AllocList block!");
                let mut alloc = unsafe {
                    let addr = self
                        .allocate(&mut FsCtx, BlockMeta::default())
                        .ok_or(Error::new(ENOSPC))?;
                    println!("sync_allocator: allocated new block addr={:?}", addr);
                    let empty = AllocList::empty(BlockLevel::default()).ok_or(Error::new(ENOENT))?;
                    BlockData::new(addr, empty)
                };

                assert!(alloc.data_mut().insert_entry(entry));
                allocs.push_back(alloc);
            }
        }

        if changed {
            let mut next_ptr = BlockPtr::default();
            for mut alloc in allocs.into_iter().rev() {
                alloc.data_mut().prev = next_ptr;
                next_ptr = unsafe { self.write_block(alloc)? };
            }
            self.header_mut().alloc = next_ptr;
            self.set_header_changed(true);
        }

        Ok(changed)
    }

    pub(crate) unsafe fn allocate(
        &mut self,
        ctx: &mut dyn AllocCtx,
        meta: BlockMeta,
    ) -> Option<BlockAddr> {
        let addr = self.allocator.allocate(meta)?;
        ctx.allocate(addr);
        self.allocator_log.push_back(AllocEntry::allocate(addr));
        Some(addr)
    }

    pub(crate) unsafe fn deallocate(&mut self, ctx: &mut dyn AllocCtx, addr: BlockAddr) {
        if self.allocator.decrement_refcount(addr) > 0 {
            return;
        }

        self.write_cache.remove(&addr);
        let _ = self
            .fs
            .disk()
            .trim(addr.index(), addr.level().blocks::<u64>());

        // ... rest of dealloc logic ...
        // Standard logic
        let mut found = false;
        for i in (0..self.allocator_log.len()).rev() {
            let entry = self.allocator_log[i];
            if entry.index() == addr.index() && entry.count() == -addr.level().blocks::<i64>() {
                found = true;
                self.allocator_log.remove(i);
                break;
            }
        }

        if found {
            self.allocator.deallocate(addr);
        } else {
            self.deallocate.push(addr);
        }
        ctx.deallocate(addr);
        // ... quota update ...
    }

    pub fn read_tree<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: TreePtr<T>,
    ) -> Result<TreeData<T>> {
        let (i3, i2, i1, i0) = ptr.indexes();
        println!("read_tree: id={}, indices=({}, {}, {}, {})", ptr.id(), i3, i2, i1, i0);
        let l3 = match self.read_block(self.header.tree) {
            Ok(b) => {
                println!("read_tree: read l3 successfully at {:?}", self.header.tree.addr());
                b
            },
            Err(e) => {
                println!("read_tree: failed to read l3 tree: {:?}", e);
                return Err(e);
            }
        };
        let l2 = match self.read_block(l3.data().ptrs[i3]) {
            Ok(b) => {
                println!("read_tree: read l2 successfully at {:?}", l3.data().ptrs[i3].addr());
                b
            },
            Err(e) => {
                println!("read_tree: failed to read l2 ptr {:?}: {:?}", l3.data().ptrs[i3], e);
                return Err(e);
            }
        };
        let l1 = match self.read_block(l2.data().ptrs[i2]) {
            Ok(b) => {
                println!("read_tree: read l1 successfully at {:?}", l2.data().ptrs[i2].addr());
                b
            },
            Err(e) => {
                println!("read_tree: failed to read l1 ptr {:?}: {:?}", l2.data().ptrs[i2], e);
                return Err(e);
            }
        };
        let l0 = match self.read_block(l1.data().ptrs[i1]) {
            Ok(b) => {
                println!("read_tree: read l0 successfully at {:?}", l1.data().ptrs[i1].addr());
                b
            },
            Err(e) => {
                println!("read_tree: failed to read l0 ptr {:?}: {:?}", l1.data().ptrs[i1], e);
                return Err(e);
            }
        };
        let raw = match self.read_block(l0.data().ptrs[i0]) {
            Ok(b) => {
                println!("read_tree: read raw successfully at {:?}", l0.data().ptrs[i0].addr());
                b
            },
            Err(e) => {
                println!("read_tree: failed to read raw ptr {:?}: {:?}", l0.data().ptrs[i0], e);
                return Err(e);
            }
        };
        let mut data = T::empty(raw.addr().level()).ok_or(Error::new(ENOENT))?;
        data.copy_from_slice(raw.data());
        Ok(TreeData::new(ptr.id(), data))
    }

    pub fn sync_tree<T: BlockTrait + DerefMut<Target = [u8]> + Deref<Target = [u8]>>(
        &mut self,
        node: TreeData<T>,
    ) -> Result<()> {
        let (i3, i2, i1, i0) = node.ptr().indexes();

        unsafe {
            let mut l3 = self.read_block(self.header.tree)?;
            let mut l2 = self.read_block(l3.data().ptrs[i3])?;
            let mut l1 = self.read_block(l2.data().ptrs[i2])?;
            let mut l0 = self.read_block(l1.data().ptrs[i1])?;

            let mut block_data = self.read_block(unsafe { l0.data().ptrs[i0].cast::<T>() })?;
            *block_data.data_mut() = node.into_data();
            let raw_ptr = unsafe { self.write_block(block_data)? };

            l0.data_mut().ptrs[i0] = unsafe { raw_ptr.cast() };

            let l0_ptr = unsafe { self.write_block(l0)? };
            l1.data_mut().ptrs[i1] = l0_ptr;

            let l1_ptr = unsafe { self.write_block(l1)? };
            l2.data_mut().ptrs[i2] = l1_ptr;

            let l2_ptr = unsafe { self.write_block(l2)? };
            l3.data_mut().ptrs[i3] = l2_ptr;

            self.header_mut().tree = unsafe { self.write_block(l3)? };
        }

        self.set_header_changed(true);
        Ok(())
    }

    pub fn insert_tree<T: BlockTrait + DerefMut<Target = [u8]> + Deref<Target = [u8]>>(
        &mut self,
        node: BlockPtr<T>,
    ) -> Result<TreePtr<T>> {
        // Allocate a new TreePtr ID by finding the first available slot
        // We traverse the tree to find an empty (null) pointer slot
        let mut found_slot = None;

        // Search through all levels of the tree for an empty slot
        'outer: for i3 in 0..126 {
            let l3 = self.read_block(self.header.tree)?;
            if l3.data().ptrs[i3].is_null() {
                found_slot = Some((i3, 0, 0, 0));
                break 'outer;
            }

            for i2 in 0..126 {
                let l2_ptr = l3.data().ptrs[i3];
                if l2_ptr.is_null() {
                    continue;
                }
                let l2 = self.read_block(l2_ptr)?;
                if l2.data().ptrs[i2].is_null() {
                    found_slot = Some((i3, i2, 0, 0));
                    break 'outer;
                }

                for i1 in 0..126 {
                    let l1_ptr = l2.data().ptrs[i2];
                    if l1_ptr.is_null() {
                        continue;
                    }
                    let l1 = self.read_block(l1_ptr)?;
                    if l1.data().ptrs[i1].is_null() {
                        found_slot = Some((i3, i2, i1, 0));
                        break 'outer;
                    }

                    let start_i0 = if i3 == 0 && i2 == 0 && i1 == 0 { 1 } else { 0 };
                    for i0 in start_i0..126 {
                        let l0_ptr = l1.data().ptrs[i1];
                        if l0_ptr.is_null() {
                            continue;
                        }
                        let l0 = self.read_block(l0_ptr)?;
                        if l0.data().ptrs[i0].is_null() {
                            found_slot = Some((i3, i2, i1, i0));
                            break 'outer;
                        }
                    }
                }
            }
        }

        let (mut i3, mut i2, mut i1, mut i0) = found_slot.ok_or(Error::new(ENOSPC))?;
        if (i3, i2, i1, i0) == (0, 0, 0, 0) {
            i0 = 1;
        }

        unsafe {
            let mut l3 = self.shadow_block(self.header.tree)?;
            let mut l2 = self.shadow_or_alloc_block(l3.data().ptrs[i3])?;
            let mut l1 = self.shadow_or_alloc_block(l2.data().ptrs[i2])?;
            let mut l0 = self.shadow_or_alloc_block(l1.data().ptrs[i1])?;

            l0.data_mut().ptrs[i0] = unsafe { node.cast() };

            let l0_ptr = unsafe { self.write_block(l0)? };
            l1.data_mut().ptrs[i1] = l0_ptr;

            let l1_ptr = unsafe { self.write_block(l1)? };
            l2.data_mut().ptrs[i2] = l1_ptr;

            let l2_ptr = unsafe { self.write_block(l2)? };
            l3.data_mut().ptrs[i3] = l2_ptr;

            self.header_mut().tree = unsafe { self.write_block(l3)? };
        }

        self.set_header_changed(true);

        Ok(TreePtr::from_indexes((i3, i2, i1, i0)))
    }

    pub fn remove_tree<T: BlockTrait + DerefMut<Target = [u8]>>(
        &mut self,
        ptr: TreePtr<T>,
    ) -> Result<()> {
        let (i3, i2, i1, i0) = ptr.indexes();

        unsafe {
            let mut l3 = self.shadow_block(self.header.tree)?;
            let mut l2 = self.shadow_block(l3.data().ptrs[i3])?;
            let mut l1 = self.shadow_block(l2.data().ptrs[i2])?;
            let mut l0 = self.shadow_block(l1.data().ptrs[i1])?;

            let node_ptr = l0.data().ptrs[i0];
            self.deallocate(&mut FsCtx, node_ptr.addr());
            l0.data_mut().ptrs[i0] = BlockPtr::default();

            let l0_ptr = unsafe { self.write_block(l0)? };
            l1.data_mut().ptrs[i1] = l0_ptr;

            let l1_ptr = self.write_block(l1)?;
            l2.data_mut().ptrs[i2] = l1_ptr;

            let l2_ptr = self.write_block(l2)?;
            l3.data_mut().ptrs[i3] = l2_ptr;

            self.header_mut().tree = self.write_block(l3)?;
        }

        self.set_header_changed(true);
        Ok(())
    }

    pub fn create_node(
        &mut self,
        parent_ptr: TreePtr<Node>,
        name: &str,
        mode: u16,
        ctime: u64,
        ctime_nsec: u32,
    ) -> Result<TreeData<Node>> {
        if name.len() > DIR_ENTRY_MAX_LENGTH {
            return Err(Error::new(EINVAL));
        }

        // 1. Read the parent directory's node.
        let mut parent_node = self.read_tree(parent_ptr)?;

        // 2. Check if the parent is indeed a directory.
        if !parent_node.data().is_dir() {
            return Err(Error::new(ENOTDIR));
        }

        // 3. Read or create the parent's directory block.
        let raw_ptr = unsafe { level_data(&parent_node)?.level0[0].cast::<BlockRaw>() };

        // 5. Create a new `Node` and allocate a block for it.
        let new_node_block_addr = self
            .allocator
            .allocate(BlockMeta::new(BlockLevel::L0))
            .ok_or(Error::new(ENOSPC))?;
        let new_node_data = Node::new(mode, 0, 0, ctime, ctime_nsec);

        // 6. Write the new node to disk.
        let new_node_block_data = BlockData::new(new_node_block_addr, new_node_data);
        let new_node_block_ptr = unsafe { self.write_block(new_node_block_data)? };

        // 7. Insert the new node into the filesystem's tree structure.
        let new_node_tree_ptr = self.insert_tree(new_node_block_ptr)?;
        let mut new_node_tree_data = self.read_tree(new_node_tree_ptr)?;

        // 8. Create a `DirEntry`.
        let dir_entry = DirEntry::new(new_node_tree_ptr, name);

        if raw_ptr.is_null() {
            // No directory block yet — create a BLinkLeaf directly
            let mut leaf = BLinkLeaf::empty(BlockLevel::L0).ok_or(Error::new(EIO))?;
            if !leaf.insert_entry(&dir_entry) {
                return Err(Error::new(ENOSPC));
            }
            let addr = self
                .allocator
                .allocate(BlockMeta::new(BlockLevel::L0))
                .ok_or(Error::new(ENOSPC))?;
            let leaf_block = BlockData::new(addr, leaf);
            let leaf_ptr = unsafe { self.write_block(leaf_block)? };
            level_data_mut(&mut parent_node)?.level0[0] = unsafe { leaf_ptr.cast() };
        } else {
            // Read the block and detect its type
            let block = self.read_block(raw_ptr)?;
            let block_type = BLinkTree::block_type(block.data());

            match block_type {
                BLinkBlockType::Leaf => {
                    // Already a B-Link leaf — insert directly
                    let mut leaf_block: BlockData<BLinkLeaf> =
                        self.read_block(unsafe { raw_ptr.cast() })?;

                    match BLinkTree::insert_into_leaf(leaf_block.data_mut(), &dir_entry)? {
                        None => {
                            // Inserted without split
                            let new_ptr = unsafe { self.write_block(leaf_block)? };
                            level_data_mut(&mut parent_node)?.level0[0] = unsafe { new_ptr.cast() };
                        }
                        Some((_split_key, right_leaf)) => {
                            // Split occurred — write both leaves
                            // For now, store right leaf in level0[1] as a simple strategy
                            let left_ptr = unsafe { self.write_block(leaf_block)? };
                            let right_addr = self
                                .allocator
                                .allocate(BlockMeta::new(BlockLevel::L0))
                                .ok_or(Error::new(ENOSPC))?;
                            let right_block = BlockData::new(right_addr, right_leaf);
                            let right_ptr = unsafe { self.write_block(right_block)? };
                            let ld = level_data_mut(&mut parent_node)?;
                            ld.level0[0] = unsafe { left_ptr.cast() };
                            ld.level0[1] = unsafe { right_ptr.cast() };
                        }
                    }
                }
                _ => {
                    // Legacy DirList or unknown — migrate to B-Link on write
                    let dir_list_block: BlockData<DirList> =
                        self.read_block(unsafe { raw_ptr.cast() })?;

                    // Check for duplicate first
                    if dir_list_block.data().find_entry(name).is_some() {
                        return Err(Error::new(EEXIST));
                    }

                    // Migrate to BLinkLeaf
                    let mut leaf = BLinkLeaf::from_dir_list(dir_list_block.data())?;

                    // Insert the new entry
                    match BLinkTree::insert_into_leaf(&mut leaf, &dir_entry)? {
                        None => {
                            // Deallocate old DirList block
                            unsafe {
                                self.deallocate(&mut FsCtx, raw_ptr.addr());
                            }
                            let addr = self
                                .allocator
                                .allocate(BlockMeta::new(BlockLevel::L0))
                                .ok_or(Error::new(ENOSPC))?;
                            let leaf_block = BlockData::new(addr, leaf);
                            let leaf_ptr = unsafe { self.write_block(leaf_block)? };
                            level_data_mut(&mut parent_node)?.level0[0] =
                                unsafe { leaf_ptr.cast() };
                        }
                        Some((_split_key, right_leaf)) => {
                            unsafe {
                                self.deallocate(&mut FsCtx, raw_ptr.addr());
                            }
                            let left_addr = self
                                .allocator
                                .allocate(BlockMeta::new(BlockLevel::L0))
                                .ok_or(Error::new(ENOSPC))?;
                            let left_block = BlockData::new(left_addr, leaf);
                            let left_ptr = unsafe { self.write_block(left_block)? };
                            let right_addr = self
                                .allocator
                                .allocate(BlockMeta::new(BlockLevel::L0))
                                .ok_or(Error::new(ENOSPC))?;
                            let right_block = BlockData::new(right_addr, right_leaf);
                            let right_ptr = unsafe { self.write_block(right_block)? };
                            let ld = level_data_mut(&mut parent_node)?;
                            ld.level0[0] = unsafe { left_ptr.cast() };
                            ld.level0[1] = unsafe { right_ptr.cast() };
                        }
                    }
                }
            }
        }

        // 9. Update and sync the parent node.
        parent_node.data_mut().set_mtime(ctime, ctime_nsec);
        parent_node.data_mut().set_atime(ctime, ctime_nsec);
        let parent_blocks = parent_node.data().blocks();
        parent_node.data_mut().set_blocks(parent_blocks + 1);

        self.sync_tree(parent_node)?;

        // Increment link count for the new node
        let links = new_node_tree_data.data().links();
        new_node_tree_data.data_mut().set_links(links + 1);
        self.sync_tree(new_node_tree_data.clone())?;

        Ok(new_node_tree_data)
    }

    pub fn write_node(
        &mut self,
        node_ptr: TreePtr<Node>,
        offset: u64,
        buf: &[u8],
        mtime: u64,
        mtime_nsec: u32,
    ) -> Result<usize> {
        println!("write_node: entered node_id={}, offset={}, buf.len()={}", node_ptr.id(), offset, buf.len());
        let mut node = match self.read_tree(node_ptr) {
            Ok(n) => n,
            Err(e) => {
                println!("write_node: read_tree failed for node_id={}: {:?}", node_ptr.id(), e);
                return Err(e);
            }
        };

        if node.data().is_dir() {
            return Err(Error::new(EISDIR));
        }

        node.data_mut().set_mtime(mtime, mtime_nsec);
        node.data_mut().set_atime(mtime, mtime_nsec);

        let mut bytes_written = 0;
        let mut current_offset = offset;
        let mut remaining_buf = buf;

        // Try writing to inline data if node has inline data
        let node_size = node.data().size();
        let convert_inline = if node.data().has_inline_data() {
            if let Some(inline_data) = node.data_mut().inline_data_mut() {
                let end = current_offset + (remaining_buf.len() as u64);
                if end <= inline_data.len() as u64 {
                    inline_data[current_offset as usize..end as usize].copy_from_slice(remaining_buf);
                    current_offset += remaining_buf.len() as u64;
                    bytes_written += remaining_buf.len();
                    remaining_buf = &[];
                    if node_size < current_offset {
                        node.data_mut().set_size(current_offset);
                    }
                    None
                } else {
                    Some(inline_data[..cmp::min(node_size as usize, inline_data.len())].to_vec())
                }
            } else {
                None
            }
        } else {
            None
        };

        if let Some(inline_data) = convert_inline {
            // If inline data cannot fit, convert node from inline data to level data
            let mut flags = node.data().flags();
            flags.remove(NodeFlags::INLINE_DATA);
            node.data_mut().set_flags(flags);
            node.data_mut().level_data = NodeLevelData::default();

            // Re-write any existing inline data as blocks at offset 0
            if !inline_data.is_empty() {
                let mut inline_offset = 0u64;
                let mut inline_rem = &inline_data[..];
                let block_size = BLOCK_SIZE as u64;
                let level_data_mut_ref = level_data_mut(&mut node)?;
                while !inline_rem.is_empty() {
                    let block_idx = (inline_offset / block_size) as usize;
                    let len = cmp::min(inline_rem.len(), BLOCK_SIZE as usize);
                    let new_addr = unsafe {
                        self.allocate(&mut FsCtx, BlockMeta::new(BlockLevel::L0))
                    }.ok_or(Error::new(ENOSPC))?;
                    let mut b = BlockData::new(new_addr, BlockRaw::empty(BlockLevel::L0).unwrap());
                    b.data_mut()[..len].copy_from_slice(&inline_rem[..len]);
                    let p = unsafe { self.write_block(b)? };
                    level_data_mut_ref.level0[block_idx] = unsafe { p.cast() };
                    inline_offset += len as u64;
                    inline_rem = &inline_rem[len..];
                }
            }
        }

        let compression_hint = node.data().compression_hint();

        // Handle data blocks
        if !remaining_buf.is_empty() {
            let block_size = BLOCK_SIZE as u64;
            let start_block_idx = current_offset / block_size;

            if start_block_idx >= 128 {
                println!("write_node: start_block_idx {} >= 128 ERANGE", start_block_idx);
                return Err(Error::new(ERANGE));
            }

            let level_data_mut_ref = match level_data_mut(&mut node) {
                Ok(l) => l,
                Err(e) => {
                    println!("write_node: level_data_mut failed: {:?}", e);
                    return Err(e);
                }
            };
            
            while !remaining_buf.is_empty() {
                let block_idx = (current_offset / block_size) as usize;
                if block_idx >= 128 {
                    return Err(Error::new(ERANGE));
                }

                // Check if this block_idx falls inside an existing compressed block
                let mut covered_compressed = None;
                for i in 0..128 {
                    let p = level_data_mut_ref.level0[i];
                    if !p.is_null() {
                        if let Some(decomp_level) = p.addr().decomp_level() {
                            let decomp_blocks = decomp_level.blocks::<u32>() as usize;
                            if i <= block_idx && block_idx < i + decomp_blocks {
                                covered_compressed = Some((p, i, decomp_level));
                                break;
                            }
                        }
                    }
                }

                if let Some((p, comp_start_idx, decomp_level)) = covered_compressed {
                    // 1. Decompress the existing compressed block
                    println!("write_node: decompressing existing compressed block {:?}", p.addr());
                    let comp_block = match self.read_block(unsafe { p.cast::<BlockRaw>() }) {
                        Ok(b) => b,
                        Err(e) => {
                            println!("write_node: read_block failed for {:?}: {:?}", p.addr(), e);
                            return Err(e);
                        }
                    };
                    let compressed_len = u32::from_le_bytes(comp_block.data()[0..4].try_into().unwrap()) as usize;
                    let mut decompressed = lz4_flex::block::decompress(
                        &comp_block.data()[4..4 + compressed_len],
                        (decomp_level.blocks::<u32>() * BLOCK_SIZE as u32) as usize,
                    )
                    .map_err(|de_err| {
                        println!("write_node: lz4 decompress failed: {:?}", de_err);
                        Error::new(EIO)
                    })?;

                    // 2. Modify decompressed data with write buffer
                    let decomp_offset = (current_offset - comp_start_idx as u64 * block_size) as usize;
                    let decomp_rem = decompressed.len() - decomp_offset;
                    let len_to_write = min(remaining_buf.len(), decomp_rem);

                    decompressed[decomp_offset..decomp_offset + len_to_write]
                        .copy_from_slice(&remaining_buf[..len_to_write]);

                    // 3. Try to recompress
                    if compression_hint == 1 {
                        let compressed = lz4_flex::block::compress(&decompressed);
                        let compressed_len = compressed.len() as u64;
                        let mut comp_level_opt = None;
                        for c in 0..decomp_level.0 {
                            if compressed_len + 4 <= (1 << c) * BLOCK_SIZE {
                                comp_level_opt = Some(BlockLevel(c));
                                break;
                            }
                        }
                        if let Some(comp_level) = comp_level_opt {
                            // Write compressed
                            let new_block_addr = unsafe {
                                self.allocate(&mut FsCtx, BlockMeta::new_compressed(comp_level, decomp_level))
                            }
                            .ok_or(Error::new(ENOSPC))?;

                            let comp_block_size = comp_level.blocks::<u32>() as u64 * BLOCK_SIZE;
                            let mut block_data = vec![0u8; comp_block_size as usize];
                            block_data[0..4].copy_from_slice(&(compressed.len() as u32).to_le_bytes());
                            block_data[4..4 + compressed.len()].copy_from_slice(&compressed);

                            let raw_block = BlockData::new(new_block_addr, BlockRaw::empty(comp_level).unwrap());
                            unsafe {
                                let raw_slice = core::slice::from_raw_parts_mut(
                                    raw_block.data().deref().as_ptr() as *mut u8,
                                    comp_block_size as usize,
                                );
                                raw_slice.copy_from_slice(&block_data);
                            }

                            let new_block_ptr = unsafe { self.write_block(raw_block)? };
                            level_data_mut_ref.level0[comp_start_idx] = unsafe { new_block_ptr.cast() };
                            for i in 1..decomp_level.blocks::<u32>() as usize {
                                level_data_mut_ref.level0[comp_start_idx + i] = BlockPtr::default();
                            }

                            unsafe { self.deallocate(&mut FsCtx, p.addr()); }

                            bytes_written += len_to_write;
                            current_offset += len_to_write as u64;
                            remaining_buf = &remaining_buf[len_to_write..];
                            continue;
                        }
                    }

                    // If we can't compress or hint is disabled, write as uncompressed L0 blocks
                    let decomp_blocks = decomp_level.blocks::<u32>() as usize;
                    for i in 0..decomp_blocks {
                        let idx = comp_start_idx + i;
                        let old_p = level_data_mut_ref.level0[idx];
                        let mut new_block_data = BlockData::new(
                            unsafe { self.allocate(&mut FsCtx, BlockMeta::new(BlockLevel::L0)) }.ok_or(Error::new(ENOSPC))?,
                            BlockRaw::empty(BlockLevel::L0).unwrap(),
                        );
                        new_block_data.data_mut().copy_from_slice(
                            &decompressed[i * BLOCK_SIZE as usize..(i + 1) * BLOCK_SIZE as usize],
                        );
                        let new_ptr = unsafe { self.write_block(new_block_data)? };
                        level_data_mut_ref.level0[idx] = unsafe { new_ptr.cast() };
                        if !old_p.is_null() && i == 0 {
                            unsafe { self.deallocate(&mut FsCtx, old_p.addr()); }
                        }
                    }

                    bytes_written += len_to_write;
                    current_offset += len_to_write as u64;
                    remaining_buf = &remaining_buf[len_to_write..];
                    continue;
                }

                // If not in compressed block, check if we want to compress this write
                if compression_hint == 1 && current_offset % BLOCK_SIZE == 0 {
                    let write_blocks = remaining_buf.len() as u64 / BLOCK_SIZE;
                    println!("write_node: compression_hint=1, write_blocks={}", write_blocks);
                    if write_blocks > 1 && write_blocks.is_power_of_two() {
                        let decomp_level = BlockLevel(write_blocks.trailing_zeros() as usize);
                        let compressed = lz4_flex::block::compress(&remaining_buf[..write_blocks as usize * BLOCK_SIZE as usize]);
                        let compressed_len = compressed.len() as u64;
                        let mut comp_level_opt = None;
                        for c in 0..decomp_level.0 {
                            if compressed_len + 4 <= (1 << c) * BLOCK_SIZE {
                                comp_level_opt = Some(BlockLevel(c));
                                break;
                            }
                        }
                        println!("write_node: compressed_len={}, comp_level_opt={:?}", compressed_len, comp_level_opt);
                        if let Some(comp_level) = comp_level_opt {
                            let new_block_addr = unsafe {
                                self.allocate(&mut FsCtx, BlockMeta::new_compressed(comp_level, decomp_level))
                            }
                            .ok_or(Error::new(ENOSPC))?;
                            println!("write_node: allocated compressed block {:?}", new_block_addr);

                            let comp_block_size = comp_level.blocks::<u32>() as u64 * BLOCK_SIZE;
                            let mut block_data = vec![0u8; comp_block_size as usize];
                            block_data[0..4].copy_from_slice(&(compressed.len() as u32).to_le_bytes());
                            block_data[4..4 + compressed.len()].copy_from_slice(&compressed);

                            let raw_block = BlockData::new(new_block_addr, BlockRaw::empty(comp_level).unwrap());
                            unsafe {
                                let raw_slice = core::slice::from_raw_parts_mut(
                                    raw_block.data().deref().as_ptr() as *mut u8,
                                    comp_block_size as usize,
                                );
                                raw_slice.copy_from_slice(&block_data);
                            }

                            let new_block_ptr = unsafe { self.write_block(raw_block)? };
                            println!("write_node: wrote compressed block ptr {:?}", new_block_ptr);
                            level_data_mut_ref.level0[block_idx] = unsafe { new_block_ptr.cast() };
                            for i in 1..decomp_level.blocks::<u32>() as usize {
                                level_data_mut_ref.level0[block_idx + i] = BlockPtr::default();
                            }

                            let len = decomp_level.blocks::<u64>() * BLOCK_SIZE;
                            bytes_written += len as usize;
                            current_offset += len;
                            remaining_buf = &remaining_buf[len as usize..];
                            continue;
                        }
                    }
                }

                // Normal write of a single block
                let block_offset_in_node = block_idx as u64 * block_size;
                let offset_in_block = (current_offset - block_offset_in_node) as usize;
                let len_to_write_in_block = min(remaining_buf.len(), BLOCK_SIZE as usize - offset_in_block);

                let current_block_ptr = level_data_mut_ref.level0[block_idx];
                let mut current_block_data = if current_block_ptr.is_null() {
                    let new_block_addr = unsafe {
                        self.allocate(&mut FsCtx, BlockMeta::new(BlockLevel::L0))
                    }
                    .ok_or(Error::new(ENOSPC))?;
                    BlockData::new(new_block_addr, BlockRaw::empty(BlockLevel::L0).unwrap())
                } else {
                    self.read_block(unsafe { current_block_ptr.cast() })?
                };

                current_block_data.data_mut()[offset_in_block..offset_in_block + len_to_write_in_block]
                    .copy_from_slice(&remaining_buf[..len_to_write_in_block]);

                let new_block_ptr = unsafe { self.write_block(current_block_data)? };
                level_data_mut_ref.level0[block_idx] = unsafe { new_block_ptr.cast() };

                bytes_written += len_to_write_in_block;
                current_offset += len_to_write_in_block as u64;
                remaining_buf = &remaining_buf[len_to_write_in_block..];
            }
        }

        // Update node size if necessary
        if current_offset > node.data().size() {
            node.data_mut().set_size(current_offset);
        }

        println!("write_node: calling sync_tree");
        self.sync_tree(node)?;
        println!("write_node: sync_tree finished successfully");

        Ok(bytes_written)
    }

    pub fn scrub_and_repair(&mut self) -> Result<()> {
        let total_blocks = self.header.size() / BLOCK_SIZE;
        let mut allocated_blocks = BTreeMap::new();

        // 1. Traverse all trees (inodes, etc.) and collect allocated blocks
        self.traverse_and_collect_blocks(&mut allocated_blocks)?;

        // 1. Traverse all trees (inodes, etc.) and collect allocated blocks
        self.traverse_and_collect_blocks(&mut allocated_blocks)?;

        // 2. Check for orphaned nodes (not reachable from the root) and reclaim them
        self.find_and_reclaim_orphaned_nodes(&allocated_blocks)?;

        // 3. Verify the allocator matches the reachable graph
        self.verify_allocator_against_map(&allocated_blocks)?;

        Ok(())
    }

    fn traverse_and_collect_blocks(
        &mut self,
        allocated_blocks: &mut BTreeMap<u64, bool>,
    ) -> Result<()> {
        let mut queue = VecDeque::new();
        // H-Tree root is height 4 (L3..L0). L3 is root.
        queue.push_back((unsafe { self.header.tree.cast::<TreeList<BlockRaw>>() }, 4));

        // Mark allocator blocks as used
        let mut alloc_ptr = self.header.alloc;
        while !alloc_ptr.is_null() {
            let index = alloc_ptr.addr().index();
            if allocated_blocks.contains_key(&index) {
                break;
            }
            allocated_blocks.insert(index, true);
            let alloc_block = self.read_block(alloc_ptr)?;
            alloc_ptr = alloc_block.data().prev;
        }

        while let Some((ptr, height)) = queue.pop_front() {
            if ptr.is_null() {
                continue;
            }
            let index = ptr.addr().index();
            if allocated_blocks.contains_key(&index) {
                continue;
            }

            allocated_blocks.insert(index, true);

            // If height == 0, this is a Node block (Leaf of H-Tree)
            if height == 0 {
                let node = {
                    let node_block = unsafe { self.read_block(ptr.cast::<Node>())? };
                    node_block.data().clone()
                };
                self.traverse_node_data(&node, allocated_blocks)?;
                continue;
            }

            // Else, it is a TreeList (Intermediate H-Tree node)
            let list_block = self.read_block(ptr)?;
            let list = list_block.data();

            for child_ptr in list.ptrs.iter() {
                if !child_ptr.is_null() {
                    queue.push_back((unsafe { child_ptr.cast() }, height - 1));
                }
            }
        }
        Ok(())
    }

    fn traverse_node_data(
        &mut self,
        node: &Node,
        allocated_blocks: &mut BTreeMap<u64, bool>,
    ) -> Result<()> {
        if let Some(level_data) = node.level_data() {
            for ptr in level_data.level0.iter() {
                self.traverse_data_ptr(unsafe { ptr.cast() }, 0, allocated_blocks)?;
            }
            for ptr in level_data.level1.iter() {
                self.traverse_data_ptr(unsafe { ptr.cast() }, 1, allocated_blocks)?;
            }
            for ptr in level_data.level2.iter() {
                self.traverse_data_ptr(unsafe { ptr.cast() }, 2, allocated_blocks)?;
            }
            for ptr in level_data.level3.iter() {
                self.traverse_data_ptr(unsafe { ptr.cast() }, 3, allocated_blocks)?;
            }
            for ptr in level_data.level4.iter() {
                self.traverse_data_ptr(unsafe { ptr.cast() }, 4, allocated_blocks)?;
            }
        }
        if !node.acl_ptr.is_null() {
            allocated_blocks.insert(node.acl_ptr.addr().index(), true);
        }
        Ok(())
    }

    fn traverse_data_ptr(
        &mut self,
        ptr: BlockPtr<BlockRaw>,
        height: usize,
        allocated_blocks: &mut BTreeMap<u64, bool>,
    ) -> Result<()> {
        if ptr.is_null() {
            return Ok(());
        }
        let index = ptr.addr().index();
        if allocated_blocks.contains_key(&index) {
            return Ok(());
        }

        allocated_blocks.insert(index, true);

        if height == 0 {
            return Ok(());
        }

        let list_ptr = unsafe { ptr.cast::<BlockList<BlockRaw>>() };
        let list_block = self.read_block(list_ptr)?;
        let list = list_block.data(); // Borrow self via list_block

        // Copy pointers to avoid holding borrow during recursion!
        // BlockList has limited entries (128). We can copy.
        // Actually, recursive call borrows self mutably.
        // So we cannot hold reference to list.data().
        let ptrs: Vec<BlockPtr<BlockRaw>> = list.ptrs.iter().map(|p| unsafe { p.cast() }).collect();
        drop(list_block); // Drop borrow

        for child in ptrs {
            self.traverse_data_ptr(child, height - 1, allocated_blocks)?;
        }
        Ok(())
    }

    fn verify_allocator_against_map(
        &mut self,
        allocated_blocks: &BTreeMap<u64, bool>,
    ) -> Result<()> {
        let mut inconsistencies = 0;
        let total_blocks = self.header.size() / BLOCK_SIZE;

        for i in 0..total_blocks {
            let is_allocated_in_map = allocated_blocks.contains_key(&i);
            let is_allocated_in_allocator = self
                .allocator
                .is_allocated(unsafe { BlockAddr::new(i, BlockMeta::new(BlockLevel::L0)) });

            if is_allocated_in_map != is_allocated_in_allocator {
                inconsistencies += 1;
                // Repair logic would go here. For example, if a block is in the map but not in
                // the allocator, it should be marked as allocated. If it's in the allocator but
                // not in the map, it's a leaked block and should be freed.
            }
        }

        if inconsistencies > 0 {
            return Err(Error::new(EIO));
        }
        Ok(())
    }

    fn find_and_reclaim_orphaned_nodes(
        &mut self,
        allocated_blocks: &BTreeMap<u64, bool>,
    ) -> Result<()> {
        let total_blocks = self.header.size() / BLOCK_SIZE;
        let mut reclaimed_count = 0;

        for i in 0..total_blocks {
            let is_allocated = self
                .allocator
                .is_allocated(unsafe { BlockAddr::new(i, BlockMeta::new(BlockLevel::L0)) });

            if is_allocated && !allocated_blocks.contains_key(&i) {
                // Orphan detected!
                #[cfg(feature = "log")]
                log::info!("Reclaiming orphaned block: {}", i);

                // We use self.deallocate helper logic (which adds to deallocate list or updates log)
                // But Transaction::deallocate implementation assumes standard flow.
                // We want to force deallocate from Allocator.
                // However, Transaction::deallocate is high level.
                // Let's manually push to deallocate list or use Allocator directly?
                // Using Transaction::deallocate is safer as it respects transaction log logic.
                // But it takes &mut dyn AllocCtx. We can use FsCtx.

                // Note: BlockMeta is needed. L0 is safe assumption for orphans if they are allocated as L0?
                // If they were L1+, the Allocator tracks them as used blocks?
                // RedoxFS allocator tracks blocks by level.
                // If I deallocate L0, but it was L1, it might corrupt buddy allocator?
                // Is there a way to know the level of an allocated block?
                // AllocList doesn't store level. Allocator in RAM attempts to track free blocks by level.
                // But used blocks are "Implicitly 1 refcount". We don't know their level.
                // However, allocate() allocates exact or splits.
                // When deallocating, we usually know the level from the Pointer (BlockPtr).
                // For orphans, we lost the pointer!
                // So we don't know the level.
                // Safest is to assume L0. If it was larger, we leak the "buddy" merging potential but reclaim the space as L0s.
                // Wait, if 2 L0s make 1 L1. If I free 2 L0s, they can merge.
                // So freeing as L0 is strictly correct for reclamation.

                unsafe {
                    self.deallocate(
                        &mut FsCtx,
                        BlockAddr::new(i, BlockMeta::new(BlockLevel::L0)),
                    );
                }
                reclaimed_count += 1;
            }
        }

        if reclaimed_count > 0 {
            #[cfg(feature = "log")]
            log::info!("Reclaimed {} orphaned blocks", reclaimed_count);
        }

        Ok(())
    }

    pub fn verify_allocator(&mut self) -> Result<()> {
        let mut allocated_blocks = BTreeMap::new();
        self.traverse_and_collect_blocks(&mut allocated_blocks)?;
        self.verify_allocator_against_map(&allocated_blocks)
    }

    pub fn verify_clone_integrity(&mut self) -> Result<()> {
        // A full implementation would traverse a cloned filesystem,
        // ensuring that all reference counts are correct and that no blocks are shared incorrectly.
        // This would involve building a map of all blocks and their refcounts and then
        // comparing it against the allocator's refcounts.
        Ok(())
    }

    pub fn read_node(
        &mut self,
        ptr: TreePtr<Node>,
        offset: u64,
        buf: &mut [u8],
        atime_sec: u64,
        atime_nsec: u32,
    ) -> Result<usize> {
        let mut node = self.read_tree(ptr)?;

        // Update atime
        node.data_mut().set_atime(atime_sec, atime_nsec);
        self.sync_tree(node.clone())?;

        let file_size = node.data().size();
        let mut i = 0;
        while i < buf.len() && offset + (i as u64) < file_size {
            let pos = offset + i as u64;
            let block_index = pos / BLOCK_SIZE;
            let block_offset = (pos % BLOCK_SIZE) as usize;
            let remaining_in_block = BLOCK_SIZE as usize - block_offset;
            let to_read = cmp::min(buf.len() - i, remaining_in_block);

            if let Some(level_data) = node.data().level_data() {
                // Find if there is any compressed or normal block covering block_index
                let mut found_ptr = None;
                for idx in 0..128 {
                    let p = level_data.level0[idx];
                    if !p.is_null() {
                        let decomp_blocks = p.addr().decomp_level().unwrap_or(BlockLevel(1)).blocks::<u64>();
                        if idx as u64 <= block_index && block_index < idx as u64 + decomp_blocks {
                            found_ptr = Some((p, idx as u64));
                            break;
                        }
                    }
                }

                if let Some((p, start_idx)) = found_ptr {
                    if p.addr().decomp_level().is_some() {
                        let decomp_level = p.addr().decomp_level().unwrap();
                        let comp_block = self.read_block(unsafe { p.cast::<BlockRaw>() })?;
                        let compressed_len = u32::from_le_bytes(comp_block.data()[0..4].try_into().unwrap()) as usize;
                        let decompressed = lz4_flex::block::decompress(
                            &comp_block.data()[4..4 + compressed_len],
                            (decomp_level.blocks::<u32>() * BLOCK_SIZE as u32) as usize,
                        )
                        .map_err(|_| Error::new(EIO))?;

                        let decomp_offset = ((block_index - start_idx) * BLOCK_SIZE) as usize + block_offset;
                        buf[i..i + to_read].copy_from_slice(&decompressed[decomp_offset..decomp_offset + to_read]);
                    } else {
                        let block = self.read_block(unsafe { p.cast::<BlockRaw>() })?;
                        buf[i..i + to_read]
                            .copy_from_slice(&block.data()[block_offset..block_offset + to_read]);
                    }
                } else {
                    for b in &mut buf[i..i + to_read] {
                        *b = 0;
                    }
                }
            } else if let Some(inline) = node.data().inline_data() {
                if pos >= inline.len() as u64 {
                    break;
                }
                let inline_end = cmp::min(pos + to_read as u64, inline.len() as u64);
                let len = (inline_end - pos) as usize;
                buf[i..i + len].copy_from_slice(&inline[pos as usize..(pos as usize) + len]);
            }

            i += to_read;
        }

        Ok(i)
    }

    pub fn find_node(&mut self, parent_ptr: TreePtr<Node>, name: &str) -> Result<TreeData<Node>> {
        let parent = self.read_tree(parent_ptr)?;
        if !parent.data().is_dir() {
            return Err(Error::new(ENOTDIR));
        }

        if let Some(level_data) = parent.data().level_data() {
            for ptr in level_data.level0.iter() {
                if !ptr.is_null() {
                    // Detect block type: B-Link leaf or legacy DirList
                    let raw_block = self.read_block(unsafe { ptr.cast::<BlockRaw>() })?;
                    let block_type = BLinkTree::block_type(raw_block.data());

                    match block_type {
                        BLinkBlockType::Leaf => {
                            let leaf_block: BlockData<BLinkLeaf> =
                                self.read_block(unsafe { ptr.cast() })?;
                            if let Some(entry) = BLinkTree::search_leaf(leaf_block.data(), name) {
                                return self.read_tree(entry.node_ptr());
                            }
                        }
                        _ => {
                            let dir_list_block =
                                self.read_block(unsafe { ptr.cast::<DirList>() })?;
                            if let Some(entry) = dir_list_block.data().find_entry(name) {
                                return self.read_tree(entry.node_ptr());
                            }
                        }
                    }
                }
            }
        }
        Err(Error::new(ENOENT))
    }

    pub fn child_nodes(
        &mut self,
        parent_ptr: TreePtr<Node>,
        children: &mut Vec<DirEntry>,
    ) -> Result<()> {
        let parent = self.read_tree(parent_ptr)?;
        if !parent.data().is_dir() {
            return Err(Error::new(ENOTDIR));
        }

        if let Some(level_data) = parent.data().level_data() {
            for ptr in level_data.level0.iter() {
                if !ptr.is_null() {
                    let raw_block = self.read_block(unsafe { ptr.cast::<BlockRaw>() })?;
                    let block_type = BLinkTree::block_type(raw_block.data());

                    match block_type {
                        BLinkBlockType::Leaf => {
                            let leaf_block: BlockData<BLinkLeaf> =
                                self.read_block(unsafe { ptr.cast() })?;
                            for entry in leaf_block.data().entries() {
                                children.push(entry);
                            }
                        }
                        _ => {
                            let dir_list_block =
                                self.read_block(unsafe { ptr.cast::<DirList>() })?;
                            for entry in dir_list_block.data().entries() {
                                children.push(entry);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn remove_node(&mut self, parent_ptr: TreePtr<Node>, name: &str, _mode: u16) -> Result<()> {
        let mut parent = self.read_tree(parent_ptr)?;
        if !parent.data().is_dir() {
            return Err(Error::new(ENOTDIR));
        }

        let mut found = false;
        let mut entry_to_remove = None;

        if let Some(level_data) = parent.data_mut().level_data_mut() {
            for ptr in level_data.level0.iter_mut() {
                if !ptr.is_null() {
                    let raw_block = self.read_block(unsafe { ptr.cast::<BlockRaw>() })?;
                    let block_type = BLinkTree::block_type(raw_block.data());

                    match block_type {
                        BLinkBlockType::Leaf => {
                            let mut leaf_block: BlockData<BLinkLeaf> =
                                self.read_block(unsafe { ptr.cast() })?;
                            if let Some(entry) =
                                BLinkTree::remove_from_leaf(leaf_block.data_mut(), name)
                            {
                                entry_to_remove = Some(entry);
                                let new_ptr = unsafe { self.write_block(leaf_block)? };
                                *ptr = unsafe { new_ptr.cast() };
                                found = true;
                                break;
                            }
                        }
                        _ => {
                            let mut dir_list_block =
                                self.read_block(unsafe { ptr.cast::<DirList>() })?;
                            if let Some(entry) = dir_list_block.data().find_entry(name) {
                                entry_to_remove = Some(entry);
                                if dir_list_block.data_mut().remove_entry(name) {
                                    let new_ptr = unsafe { self.write_block(dir_list_block)? };
                                    *ptr = unsafe { new_ptr.cast() };
                                    found = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }

        if !found {
            return Err(Error::new(ENOENT));
        }
        self.sync_tree(parent)?;

        if let Some(entry) = entry_to_remove {
            let mut node = self.read_tree(entry.node_ptr())?;
            let links = node.data().links();
            if links > 0 {
                node.data_mut().set_links(links - 1);
                let new_links = links - 1;
                self.sync_tree(node)?;
                if new_links == 0 {
                    self.remove_tree(entry.node_ptr())?;
                }
            }
        }

        Ok(())
    }

    pub fn rename_node(
        &mut self,
        orig_parent: TreePtr<Node>,
        orig_name: &str,
        new_parent: TreePtr<Node>,
        new_name: &str,
    ) -> Result<()> {
        let node_data = self.find_node(orig_parent, orig_name)?;
        let node_ptr = node_data.ptr();

        if let Ok(_) = self.find_node(new_parent, new_name) {
            return Err(Error::new(EEXIST));
        }

        let mut new_parent_node = self.read_tree(new_parent)?;
        let mut added = false;
        if let Some(level_data) = new_parent_node.data_mut().level_data_mut() {
            let entry = DirEntry::new(node_ptr, new_name);

            // Check first slot — it may be a B-Link leaf or DirList
            let first_ptr = &mut level_data.level0[0];
            if !first_ptr.is_null() {
                let raw_block = self.read_block(unsafe { first_ptr.cast::<BlockRaw>() })?;
                let block_type = BLinkTree::block_type(raw_block.data());

                match block_type {
                    BLinkBlockType::Leaf => {
                        let mut leaf_block: BlockData<BLinkLeaf> =
                            self.read_block(unsafe { first_ptr.cast() })?;
                        match BLinkTree::insert_into_leaf(leaf_block.data_mut(), &entry)? {
                            None => {
                                let new_ptr = unsafe { self.write_block(leaf_block)? };
                                *first_ptr = unsafe { new_ptr.cast() };
                                added = true;
                            }
                            Some((_split_key, right_leaf)) => {
                                let left_ptr = unsafe { self.write_block(leaf_block)? };
                                let right_addr = self
                                    .allocator
                                    .allocate(BlockMeta::new(BlockLevel::L0))
                                    .ok_or(Error::new(ENOSPC))?;
                                let right_block = BlockData::new(right_addr, right_leaf);
                                let right_ptr = unsafe { self.write_block(right_block)? };
                                *first_ptr = unsafe { left_ptr.cast() };
                                level_data.level0[1] = unsafe { right_ptr.cast() };
                                added = true;
                            }
                        }
                    }
                    _ => {
                        // Legacy DirList path
                        for ptr in level_data.level0.iter_mut() {
                            if !ptr.is_null() {
                                let mut dir_list_block =
                                    self.read_block(unsafe { ptr.cast::<DirList>() })?;
                                if dir_list_block.data_mut().append(&entry) {
                                    let new_block_ptr =
                                        unsafe { self.write_block(dir_list_block)? };
                                    *ptr = unsafe { new_block_ptr.cast() };
                                    added = true;
                                    break;
                                }
                            } else {
                                let addr = self
                                    .allocator
                                    .allocate(BlockMeta::new(BlockLevel::L0))
                                    .ok_or(Error::new(ENOSPC))?;
                                let mut dir_list = DirList::empty(BlockLevel::L0).unwrap();
                                dir_list.append(&entry);
                                let block_data = BlockData::new(addr, dir_list);
                                let new_block_ptr = unsafe { self.write_block(block_data)? };
                                *ptr = unsafe { new_block_ptr.cast() };
                                added = true;
                                break;
                            }
                        }
                    }
                }
            } else {
                // No directory block yet — create a B-Link leaf
                let mut leaf = BLinkLeaf::empty(BlockLevel::L0).ok_or(Error::new(EIO))?;
                leaf.insert_entry(&entry);
                let addr = self
                    .allocator
                    .allocate(BlockMeta::new(BlockLevel::L0))
                    .ok_or(Error::new(ENOSPC))?;
                let leaf_block = BlockData::new(addr, leaf);
                let leaf_ptr = unsafe { self.write_block(leaf_block)? };
                *first_ptr = unsafe { leaf_ptr.cast() };
                added = true;
            }
        }
        if !added {
            return Err(Error::new(ENOSPC));
        }
        self.sync_tree(new_parent_node)?;
        self.remove_node_entry_only(orig_parent, orig_name)?;

        Ok(())
    }

    fn remove_node_entry_only(&mut self, parent_ptr: TreePtr<Node>, name: &str) -> Result<()> {
        let mut parent = self.read_tree(parent_ptr)?;
        if let Some(level_data) = parent.data_mut().level_data_mut() {
            for ptr in level_data.level0.iter_mut() {
                if !ptr.is_null() {
                    let raw_block = self.read_block(unsafe { ptr.cast::<BlockRaw>() })?;
                    let block_type = BLinkTree::block_type(raw_block.data());

                    match block_type {
                        BLinkBlockType::Leaf => {
                            let mut leaf_block: BlockData<BLinkLeaf> =
                                self.read_block(unsafe { ptr.cast() })?;
                            if BLinkTree::remove_from_leaf(leaf_block.data_mut(), name).is_some() {
                                let new_ptr = unsafe { self.write_block(leaf_block)? };
                                *ptr = unsafe { new_ptr.cast() };
                                self.sync_tree(parent)?;
                                return Ok(());
                            }
                        }
                        _ => {
                            let mut dir_list_block =
                                self.read_block(unsafe { ptr.cast::<DirList>() })?;
                            if dir_list_block.data_mut().remove_entry(name) {
                                let new_ptr = unsafe { self.write_block(dir_list_block)? };
                                *ptr = unsafe { new_ptr.cast() };
                                self.sync_tree(parent)?;
                                return Ok(());
                            }
                        }
                    }
                }
            }
        }
        Err(Error::new(ENOENT))
    }

    pub fn truncate_node_inner(&mut self, node: &mut TreeData<Node>, size: u64) -> Result<bool> {
        let old_size = node.data().size();
        if size == old_size {
            return Ok(false);
        }

        node.data_mut().set_size(size);
        if size < old_size {
            let blocks_needed = (size + BLOCK_SIZE - 1) / BLOCK_SIZE;
            if let Some(level_data) = node.data_mut().level_data_mut() {
                for i in blocks_needed..128 {
                    let ptr = &mut level_data.level0[i as usize];
                    if !ptr.is_null() {
                        unsafe {
                            self.deallocate(&mut FsCtx, ptr.addr());
                        }
                        *ptr = BlockPtr::default();
                    }
                }
            }
        }
        self.sync_tree(node.clone())?;
        Ok(true)
    }

    pub fn set_acl(&mut self, node_ptr: TreePtr<Node>, acl: &crate::node::AclList) -> Result<()> {
        let mut node = self.read_tree(node_ptr)?;
        let addr = self
            .allocator
            .allocate(BlockMeta::new(BlockLevel::L0))
            .ok_or(Error::new(ENOSPC))?;
        let block_data = BlockData::new(addr, acl.clone());
        let block_ptr = unsafe { self.write_block(block_data)? };

        node.data_mut().acl_ptr = unsafe { block_ptr.cast() };
        self.sync_tree(node)?;
        Ok(())
    }

    pub fn sync_block(&mut self, _addr: BlockAddr) -> Result<()> {
        Ok(())
    }
}

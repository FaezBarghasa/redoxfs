use aes::Aes128;
<<<<<<< HEAD
use alloc::{boxed::Box, collections::VecDeque, sync::Arc, vec};
use spin::Mutex;
use syscall::error::{Error, Result, EINVAL, EIO, EKEYREJECTED, ENOENT, ENOKEY};
use xts_mode::{get_tweak_default, Xts128};
=======
use alloc::{
    collections::{BTreeMap, VecDeque},
    vec,
};
use syscall::error::{EKEYREJECTED, ENOENT, ENOKEY, Error, Result};
use xts_mode::{Xts128, get_tweak_default};
>>>>>>> upstream/master

use crate::{
<<<<<<< HEAD
    journal::{
        JournalHeader, JOURNAL_HEADER_MAGIC, JOURNAL_SIZE_BLOCKS, JOURNAL_START_BLOCK,
        METADATA_START_BLOCK,
    },
    Allocator, BlockAddr, BlockLevel, BlockMeta, Disk, Header, Transaction, BLOCK_SIZE,
    HEADER_RING, RECORD_SIZE,
=======
    Allocator, BLOCK_SIZE, BlockAddr, BlockLevel, BlockMeta, Disk, HEADER_RING, Header,
    RECORD_SIZE, Transaction,
>>>>>>> upstream/master
};
#[cfg(feature = "std")]
use crate::{AllocEntry, AllocList, BlockData, BlockTrait, Key, KeySlot, Node, Salt, TreeList};

fn compress_cache() -> Vec<u8> {
    vec![0; lz4_flex::block::get_maximum_output_size(RECORD_SIZE as usize)]
}

/// A file system.
pub struct FileSystem<D: Disk> {
<<<<<<< HEAD
    disk: D,
    block: u64,
    header: Header,
    allocator: Allocator,
    cipher_opt: Option<Xts128<Aes128>>,
    compress_cache: Box<[u8]>,
=======
    //TODO: make private
    pub disk: D,
    //TODO: make private
    pub block: u64,
    //TODO: make private
    pub header: Header,
    pub(crate) allocator: Allocator,
    pub(crate) cipher_opt: Option<Xts128<Aes128>>,
    pub(crate) compress_cache: Vec<u8>,
    pub node_usages: BTreeMap<u32, u64>,
>>>>>>> upstream/master
}

impl<D: Disk> FileSystem<D> {
    // Accessors for Encapsulation
    pub fn disk(&mut self) -> &mut D {
        &mut self.disk
    }

    pub fn block(&self) -> u64 {
        self.block
    }

    pub fn header(&self) -> &Header {
        &self.header
    }

    pub(crate) fn header_mut(&mut self) -> &mut Header {
        &mut self.header
    }

    pub fn allocator(&self) -> &Allocator {
        &self.allocator
    }

    pub(crate) fn cipher_opt(&self) -> Option<&Xts128<Aes128>> {
        self.cipher_opt.as_ref()
    }

    pub unsafe fn allocator_mut(&mut self) -> &mut Allocator {
        &mut self.allocator
    }

    /// Get diagnostics for the filesystem.
    pub fn get_diagnostics(&self) -> String {
        format!(
            "RedoxFS Diagnostics:\n\
             Disk Size: {} bytes\n\
             Allocated Blocks: {}\n\
             Free Blocks: {}\n\
             Allocator Levels: {}\n",
            self.header.size(),
            (self.header.size() / BLOCK_SIZE) - self.allocator.free(),
            self.allocator.free(),
            self.allocator.levels().len()
        )
    }

    /// Open a file system on a disk, recovering if necessary
    pub fn open(
        mut disk: D,
        password_opt: Option<&[u8]>,
        block_opt: Option<u64>,
<<<<<<< HEAD
        squash: bool,
    ) -> Result<Arc<Mutex<Self>>> {
        // Recovery Logic
        if let Err(_e) = Self::recover_journal(&mut disk) {
            #[cfg(feature = "log")]
            log::warn!("Filesystem recovery failed or not needed: {:?}", _e);
        }

=======
        cleanup: bool,
    ) -> Result<Self> {
>>>>>>> upstream/master
        for ring_block in block_opt.map_or(0..65536, |x| x..x + 1) {
            let mut header = Header::default();
            unsafe { disk.read_at(ring_block, &mut header)? };

            if !header.valid() {
                continue;
            }

            let block = ring_block - (header.generation() % HEADER_RING);
            for i in 0..HEADER_RING {
                let mut other_header = Header::default();
                unsafe { disk.read_at(block + i, &mut other_header)? };

                if !other_header.valid() {
                    continue;
                }

                if other_header.generation() > header.generation() {
                    header = other_header;
                }
            }

            let cipher_opt = match password_opt {
                Some(password) => {
                    if !header.encrypted() {
                        return Err(Error::new(EKEYREJECTED));
                    }
                    match header.cipher(password) {
                        Some(cipher) => Some(cipher),
                        None => return Err(Error::new(ENOKEY)),
                    }
                }
                None => {
                    if header.encrypted() {
                        return Err(Error::new(ENOKEY));
                    }
                    None
                }
            };

            let fs = FileSystem {
                disk,
                block,
                header,
                allocator: Allocator::default(),
                cipher_opt,
                compress_cache: compress_cache(),
                node_usages: BTreeMap::new(),
            };

            let fs_mux = Arc::new(Mutex::new(fs));
            let mut fs = fs_mux.lock();

            unsafe { fs.reset_allocator()? };

<<<<<<< HEAD
            // Squash allocations and sync
            fs.tx(|tx| {
                tx.sync_allocator(squash)?;
                Ok(())
            })?;
=======
            if cleanup {
                fs.cleanup()?
            }
>>>>>>> upstream/master

            return Ok(fs_mux.clone());
        }

        Err(Error::new(ENOENT))
    }

    pub fn recover_journal(disk: &mut D) -> Result<()> {
        let mut max_gen = 0;
        let mut best_journal_idx = None;

        for i in 0..JOURNAL_SIZE_BLOCKS {
            let block_idx = JOURNAL_START_BLOCK + i;
            let mut buffer = [0u8; BLOCK_SIZE as usize];
            unsafe {
                disk.read_at(block_idx, &mut buffer)?;
            }

            let journal_header: &JournalHeader = unsafe { core::mem::transmute(buffer.as_ptr()) };

            if journal_header.magic.to_ne() == JOURNAL_HEADER_MAGIC {
                let gen = journal_header.generation.to_ne();
                if journal_header.commit_state.to_ne() == 1 && gen > max_gen {
                    max_gen = gen;
                    best_journal_idx = Some(i);
                }
            }
        }

        if let Some(idx) = best_journal_idx {
            #[cfg(feature = "log")]
            log::info!("Recovering from journal generation {}", max_gen);
            let journal_block_idx = JOURNAL_START_BLOCK + idx;
            let mut buffer = [0u8; BLOCK_SIZE as usize];
            unsafe {
                disk.read_at(journal_block_idx, &mut buffer)?;
            }
            let journal_header: &mut JournalHeader =
                unsafe { core::mem::transmute(buffer.as_mut_ptr()) };

            // Replay the journal entries
            for (i, entry) in journal_header.entries.iter().enumerate() {
                if entry.block_index.to_ne() == 0 {
                    continue;
                }
                let data_block_idx = journal_block_idx + 1 + i as u64;
                let mut data_buffer = [0u8; BLOCK_SIZE as usize];
                unsafe {
                    disk.read_at(data_block_idx, &mut data_buffer)?;
                    // TODO: Verify hash
                    disk.write_at(entry.block_index.to_ne(), &data_buffer)?;
                }
            }

            // Checkpoint: Write the recovered header
            let mut main_header_bytes = [0u8; BLOCK_SIZE as usize];
            let mut final_header = Header::default();
            unsafe {
                // This assumes the header is the first entry, which is a fragile assumption.
                // A better approach would be to store the header separately or identify it.
                disk.read_at(journal_block_idx + 1, &mut main_header_bytes)?;
                let temp_header: &Header = core::mem::transmute(main_header_bytes.as_ptr());
                final_header = temp_header.clone();
                final_header.generation = max_gen.into();

                disk.write_at(journal_header.target_header_block.to_ne(), &final_header)?;
            }

            // Clear the journal entry
            journal_header.commit_state = 0.into();
            unsafe {
                disk.write_at(journal_block_idx, &buffer)?;
            }
        }

        Ok(())
    }

    pub fn resize(&mut self, new_size_blocks: u64) -> Result<()> {
        let current_blocks = self.header.size() / BLOCK_SIZE;
        if new_size_blocks < current_blocks {
            return Err(Error::new(EINVAL));
        }

        self.tx(|tx| {
            tx.header_mut().size = (new_size_blocks * BLOCK_SIZE).into();
            tx.set_header_changed(true);
            Ok(())
        })
    }

    #[cfg(feature = "std")]
    pub fn create(
        disk: D,
        password_opt: Option<&[u8]>,
        ctime: u64,
        ctime_nsec: u32,
    ) -> Result<Arc<Mutex<Self>>> {
        Self::create_reserved(disk, password_opt, &[], ctime, ctime_nsec)
    }

    #[cfg(feature = "std")]
    pub fn create_reserved(
        mut disk: D,
        password_opt: Option<&[u8]>,
        reserved: &[u8],
        ctime: u64,
        ctime_nsec: u32,
    ) -> Result<Arc<Mutex<Self>>> {
        let disk_size = disk.size()?;
        let disk_blocks = disk_size / BLOCK_SIZE;
        let block_offset = (reserved.len() as u64).div_ceil(BLOCK_SIZE);

        if disk_blocks < (block_offset + METADATA_START_BLOCK + 4) {
            return Err(Error::new(syscall::error::ENOSPC));
        }
        let fs_blocks = disk_blocks - block_offset;

        for block in 0..block_offset as usize {
            let mut data = [0; BLOCK_SIZE as usize];
            let mut i = 0;
            while i < data.len() && block * BLOCK_SIZE as usize + i < reserved.len() {
                data[i] = reserved[block * BLOCK_SIZE as usize + i];
                i += 1;
            }
            unsafe {
                disk.write_at(block as u64, &data)?;
            }
        }

        let mut header = Header::new(fs_blocks * BLOCK_SIZE);
        let cipher_opt = match password_opt {
            Some(password) => {
                header.key_slots[0] = KeySlot::new(
                    password,
                    Salt::new().unwrap(),
                    (Key::new().unwrap(), Key::new().unwrap()),
                )
                .unwrap();
                Some(header.key_slots[0].cipher(password).unwrap())
            }
            None => None,
        };

        let fs = FileSystem {
            disk,
            block: block_offset,
            header,
            allocator: Allocator::default(),
            cipher_opt,
            compress_cache: compress_cache(),
            node_usages: BTreeMap::new(),
        };
        let fs_mux = Arc::new(Mutex::new(fs));
        let mut fs = fs_mux.lock();

        {
            let block = fs.block;
            let header = fs.header;
            unsafe { fs.disk.write_at(block, &header)? };
        }

        println!("create_reserved: Starting transaction 1");
        fs.tx(|tx| unsafe {
            let tree = BlockData::new(
                BlockAddr::new(METADATA_START_BLOCK + 0, BlockMeta::default()),
                TreeList::empty(BlockLevel::default()).unwrap(),
            );
            let mut alloc = BlockData::new(
                BlockAddr::new(METADATA_START_BLOCK + 1, BlockMeta::default()),
                AllocList::empty(BlockLevel::default()).unwrap(),
            );
            let alloc_free = fs_blocks - (METADATA_START_BLOCK + 3);
            alloc.data_mut().entries[0] =
                AllocEntry::new(METADATA_START_BLOCK + 3, alloc_free as i64);

            tx.header_mut().tree = tx.write_block(tree)?;
            tx.header_mut().alloc = tx.write_block(alloc)?;

            tx.set_header_changed(true);
            Ok(())
        })?;

        println!("create_reserved: Starting reset_allocator 1");
        unsafe { fs.reset_allocator()? };

        println!("create_reserved: Starting transaction 2");
        fs.tx(|tx| unsafe {
            println!("create_reserved: tx.header().tree={:?}", tx.header().tree);
            println!("create_reserved: tx.header().alloc={:?}", tx.header().alloc);
            let mut root = BlockData::new(
                BlockAddr::new(METADATA_START_BLOCK + 2, BlockMeta::default()),
                Node::new(Node::MODE_DIR | 0o755, 0, 0, ctime, ctime_nsec),
            );
            root.data_mut().set_links(1);
            let root_ptr = tx.write_block(root)?;
            println!("create_reserved: root_ptr={:?}", root_ptr);
            assert_eq!(tx.insert_tree(root_ptr)?.id(), 1);

            tx.set_header_changed(true);
            Ok(())
        })?;

<<<<<<< HEAD
        println!("create_reserved: Starting reset_allocator 2");
        unsafe { fs.reset_allocator()? };
        println!("create_reserved: Finished successfully");
        drop(fs);
        Ok(fs_mux)
    }

=======
        fs.cleanup()?;

        Ok(fs)
    }

    /// Release unused nodes and squash allocation log, happens on mount (with cleanup) and unmount
    pub fn cleanup(&mut self) -> Result<()> {
        let mut tx = Transaction::new(self);
        tx.release_unused_nodes()?;
        tx.commit(true)
    }

    /// start a filesystem transaction, required for making any changes
>>>>>>> upstream/master
    pub fn tx<F: FnOnce(&mut Transaction<D>) -> Result<T>, T>(&mut self, f: F) -> Result<T> {
        let mut tx = Transaction::new(self);
        match f(&mut tx) {
            Ok(res) => {
                tx.commit(false)?;
                Ok(res)
            }
            Err(err) => {
                tx.rollback()?;
                Err(err)
            }
        }
    }

    pub fn try_tx<F: FnOnce(&mut Transaction<D>) -> Result<T>, T>(
        fs_mux: &Arc<Mutex<Self>>,
        f: F,
    ) -> Result<T> {
        let mut fs = fs_mux.try_lock().ok_or(Error::new(EIO))?;
        fs.tx(f)
    }

    unsafe fn reset_allocator(&mut self) -> Result<()> {
        self.allocator = Allocator::default();
        let mut allocs = VecDeque::new();
        self.tx(|tx| {
            let mut alloc_ptr = tx.header().alloc;
            while !alloc_ptr.is_null() {
                let alloc = tx.read_block(alloc_ptr)?;
                alloc_ptr = alloc.data().prev;
                allocs.push_front(alloc);
            }
            Ok(())
        })?;

        for alloc in allocs {
            for entry in alloc.data().entries.iter() {
                if !entry.is_null() {
                    println!(
                        "reset_allocator: entry index={}, count={}",
                        entry.index(),
                        entry.count()
                    );
                }
                let index = entry.index();
                let count = entry.count();
                if count < 0 {
                    for i in 0..-count {
<<<<<<< HEAD
                        let addr = BlockAddr::new(index + i as u64, BlockMeta::default());
=======
                        //TODO: replace assert with error?
                        let addr =
                            unsafe { BlockAddr::new(index + i as u64, BlockMeta::default()) };
>>>>>>> upstream/master
                        assert_eq!(self.allocator.allocate_exact(addr), Some(addr));
                    }
                } else {
                    for i in 0..count {
                        let addr =
                            unsafe { BlockAddr::new(index + i as u64, BlockMeta::default()) };
                        self.allocator.deallocate(addr);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn decrypt(&mut self, data: &mut [u8], addr: BlockAddr) -> bool {
        if let Some(ref cipher) = self.cipher_opt {
            cipher.decrypt_area(
                data,
                BLOCK_SIZE as usize,
                addr.index().into(),
                get_tweak_default,
            );
            true
        } else {
            false
        }
    }

    pub(crate) fn encrypt(&mut self, data: &mut [u8], addr: BlockAddr) -> bool {
        if let Some(ref cipher) = self.cipher_opt {
            cipher.encrypt_area(
                data,
                BLOCK_SIZE as usize,
                addr.index().into(),
                get_tweak_default,
            );
            true
        } else {
            false
        }
    }
}

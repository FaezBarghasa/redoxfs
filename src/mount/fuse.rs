extern crate fuser as fuser_crate;

mod fuser {
    pub use super::fuser_crate::*;
    pub struct Errno;
    impl Errno {
        #[inline(always)]
        pub fn from_i32(errno: i32) -> i32 {
            errno
        }
    }
}

use std::cmp;
use std::ffi::OsStr;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use self::fuser::MountOption;
use self::fuser::TimeOrNow;
use crate::mount::fuse::TimeOrNow::Now;
use crate::mount::fuse::TimeOrNow::SpecificTime;

use crate::{BLOCK_SIZE, Disk, Node, TreeData, TreePtr, filesystem};

use self::fuser::{
    FileAttr, FileType, Filesystem, ReplyAttr, ReplyCreate, ReplyData, ReplyDirectory, ReplyEmpty,
<<<<<<< HEAD
    ReplyEntry, ReplyStatfs, ReplyWrite, ReplyXattr, Request, Session,
=======
    ReplyEntry, ReplyOpen, ReplyStatfs, ReplyWrite, Request, Session,
>>>>>>> upstream/master
};
use std::time::Duration;

const TTL: Duration = Duration::new(1, 0); // 1 second

const NULL_TIME: Duration = Duration::new(0, 0);

/// Mount a RedoxFS filesystem using FUSE.
///
/// `callback` is called once the filesystem is mounted, with the path to the mountpoint.
pub fn mount<D, P, T, F>(
    mut filesystem: filesystem::FileSystem<D>,
    mountpoint: P,
    callback: F,
) -> io::Result<T>
where
    D: Disk,
    P: AsRef<Path>,
    F: FnOnce(&Path) -> T,
{
    let mountpoint = mountpoint.as_ref();

    let mut options = Vec::new();

    // One of the uses of this redoxfs fuse wrapper is to populate a filesystem
    // while building the Redox OS kernel. This means that we need to write on
    // a filesystem that belongs to `root`, which in turn means that we need to
    // be `root`, thus that we need to allow `root` to have access.
    if cfg!(target_os = "macos") {
        options.push(MountOption::CUSTOM("defer_permissions".to_owned()));
    }

    // This allows redoxfs being run as root (e.g. mounting /dev partition)
    // then accessing it from non root account, with built-in file access check.
    if std::env::var("REDOXFS_FUSE_SHARE").is_ok_and(|s| s == "1") {
        options.push(MountOption::AllowOther);
        options.push(MountOption::AutoUnmount);
        options.push(MountOption::DefaultPermissions);
    }

    let res = {
        let mut session = Session::new(
            Fuse {
                fs: &mut filesystem,
            },
            mountpoint,
            &options,
        )?;

        let res = callback(mountpoint);

        session.run()?;

        res
    };

    // Cleanup on unmount
    filesystem.cleanup()?;

    Ok(res)
}

/// A FUSE filesystem implementation for RedoxFS.
pub struct Fuse<'f, D: Disk> {
    /// The underlying RedoxFS filesystem.
    pub fs: &'f mut filesystem::FileSystem<D>,
}

/// Convert a RedoxFS node to a FUSE file attribute.
fn node_attr(node: &TreeData<Node>) -> FileAttr {
    FileAttr {
        ino: node.id() as u64,
        size: node.data().size(),
        // Blocks is in 512 byte blocks, not in our block size
        blocks: node.data().blocks() * (BLOCK_SIZE / 512),
        blksize: 512,
        atime: SystemTime::UNIX_EPOCH + Duration::new(node.data().atime().0, node.data().atime().1),
        mtime: SystemTime::UNIX_EPOCH + Duration::new(node.data().mtime().0, node.data().mtime().1),
        ctime: SystemTime::UNIX_EPOCH + Duration::new(node.data().ctime().0, node.data().ctime().1),
        crtime: UNIX_EPOCH + NULL_TIME,
        kind: if node.data().is_dir() {
            FileType::Directory
        } else if node.data().is_symlink() {
            FileType::Symlink
        } else {
            FileType::RegularFile
        },
        perm: node.data().mode() & Node::MODE_PERM,
        nlink: node.data().links(),
        uid: node.data().uid(),
        gid: node.data().gid(),
        rdev: 0,
        flags: 0,
    }
}

impl<D: Disk> Filesystem for Fuse<'_, D> {
    // ... (Methods unchanged until statfs) ...
    fn lookup(&mut self, _req: &Request, parent_id: u64, name: &OsStr, reply: ReplyEntry) {
        let parent_ptr = TreePtr::new(parent_id as u32);
        match self
            .fs
            .tx(|tx| tx.find_node(parent_ptr, name.to_str().unwrap()))
        {
            Ok(node) => {
                reply.entry(&TTL, &node_attr(&node), 0);
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn getattr(&mut self, _req: &Request, node_id: u64, _fh: Option<u64>, reply: ReplyAttr) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);
        match self.fs.tx(|tx| tx.read_tree(node_ptr)) {
            Ok(node) => {
                reply.attr(&TTL, &node_attr(&node));
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn setattr(
        &mut self,
        _req: &Request,
        node_id: u64,
        mode: Option<u32>,
        uid: Option<u32>,
        gid: Option<u32>,
        size: Option<u64>,
        atime: Option<TimeOrNow>,
        mtime: Option<TimeOrNow>,
        _ctime: Option<SystemTime>,
        _fh: Option<u64>,
        _crtime: Option<SystemTime>,
        _chgtime: Option<SystemTime>,
        _bkuptime: Option<SystemTime>,
        _flags: Option<u32>,
        reply: ReplyAttr,
    ) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);

        let mut node = match self.fs.tx(|tx| tx.read_tree(node_ptr)) {
            Ok(ok) => ok,
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
                return;
            }
        };
        let mut node_changed = false;

        if let Some(mode) = mode {
            if node.data().mode() & Node::MODE_PERM != mode as u16 & Node::MODE_PERM {
                let new_mode =
                    (node.data().mode() & Node::MODE_TYPE) | (mode as u16 & Node::MODE_PERM);
                node.data_mut().set_mode(new_mode);
                node_changed = true;
            }
        }

        if let Some(uid) = uid {
            if node.data().uid() != uid {
                node.data_mut().set_uid(uid);
                node_changed = true;
            }
        }

        if let Some(gid) = gid {
            if node.data().gid() != gid {
                node.data_mut().set_gid(gid);
                node_changed = true;
            }
        }

        if let Some(atime) = atime {
            let atime_c = match atime {
                SpecificTime(st) => st.duration_since(UNIX_EPOCH).unwrap(),
                Now => SystemTime::now().duration_since(UNIX_EPOCH).unwrap(),
            };
            node.data_mut()
                .set_atime(atime_c.as_secs(), atime_c.subsec_nanos());
            node_changed = true;
        }

        if let Some(mtime) = mtime {
            let mtime_c = match mtime {
                SpecificTime(st) => st.duration_since(UNIX_EPOCH).unwrap(),
                Now => SystemTime::now().duration_since(UNIX_EPOCH).unwrap(),
            };
            node.data_mut()
                .set_mtime(mtime_c.as_secs(), mtime_c.subsec_nanos());
            node_changed = true;
        }

        if let Some(size) = size {
            match self.fs.tx(|tx| tx.truncate_node_inner(&mut node, size)) {
                Ok(ok) => {
                    if ok {
                        node_changed = true;
                    }
                }
                Err(err) => {
                    reply.error(fuser::Errno::from_i32(err.errno));
                    return;
                }
            }
        }

        let attr = node_attr(&node);

        if node_changed {
            if let Err(err) = self.fs.tx(|tx| tx.sync_tree(node)) {
                reply.error(fuser::Errno::from_i32(err.errno));
                return;
            }
        }

        reply.attr(&TTL, &attr);
    }

    fn open(&mut self, _req: &Request<'_>, node_id: u64, _flags: i32, reply: ReplyOpen) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);
        match self.fs.tx(|tx| tx.on_open_node(node_ptr)) {
            Ok(()) => reply.opened(0, 0),
            Err(err) => reply.error(err.errno),
        }
    }

    fn read(
        &mut self,
        _req: &Request,
        node_id: u64,
        _fh: u64,
        offset: i64,
        size: u32,
        _flags: i32,
        _lock_owner: Option<u64>,
        reply: ReplyData,
    ) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);

        let atime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        let mut data = vec![0; size as usize];
        match self.fs.tx(|tx| {
            tx.read_node(
                node_ptr,
                cmp::max(0, offset) as u64,
                &mut data,
                atime.as_secs(),
                atime.subsec_nanos(),
            )
        }) {
            Ok(count) => {
                reply.data(&data[..count]);
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn write(
        &mut self,
        _req: &Request,
        node_id: u64,
        _fh: u64,
        offset: i64,
        data: &[u8],
        _write_flags: u32,
        _flags: i32,
        _lock_owner: Option<u64>,
        reply: ReplyWrite,
    ) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);

        let mtime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        match self.fs.tx(|tx| {
            tx.write_node(
                node_ptr,
                cmp::max(0, offset) as u64,
                data,
                mtime.as_secs(),
                mtime.subsec_nanos(),
            )
        }) {
            Ok(count) => {
                reply.written(count as u32);
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn flush(&mut self, _req: &Request, _ino: u64, _fh: u64, _lock_owner: u64, reply: ReplyEmpty) {
        reply.ok();
    }

    fn release(
        &mut self,
        _req: &Request,
        node_id: u64,
        _fh: u64,
        _flags: i32,
        _lock_owner: Option<u64>,
        _flush: bool,
        reply: ReplyEmpty,
    ) {
        let node_ptr = TreePtr::new(node_id as u32);
        match self.fs.tx(|tx| tx.on_close_node(node_ptr)) {
            Ok(()) => reply.ok(),
            Err(err) => reply.error(err.errno),
        }
    }

    fn fsync(&mut self, _req: &Request, _ino: u64, _fh: u64, _datasync: bool, reply: ReplyEmpty) {
        reply.ok();
    }

    fn readdir(
        &mut self,
        _req: &Request,
        parent_id: u64,
        _fh: u64,
        offset: i64,
        mut reply: ReplyDirectory,
    ) {
        let parent_ptr = TreePtr::new(parent_id as u32);
        let mut children = Vec::new();
        match self.fs.tx(|tx| tx.child_nodes(parent_ptr, &mut children)) {
            Ok(()) => {
                let mut i;
                let skip;
                if offset == 0 {
                    skip = 0;
                    i = 0;
                    let _full = reply.add(parent_id, i, FileType::Directory, ".");

                    i += 1;
                    let _full = reply.add(
                        parent_id,
                        i,
                        FileType::Directory,
                        "..",
                    );
                    i += 1;
                } else {
                    i = offset + 1;
                    skip = offset as usize - 1;
                }

                for child in children.iter().skip(skip) {
                    let node = match self.fs.tx(|tx| tx.read_tree(child.node_ptr())) {
                        Ok(ok) => ok,
                        Err(err) => {
                            reply.error(fuser::Errno::from_i32(err.errno));
                            return;
                        }
                    };

                    let full = reply.add(
                        child.node_ptr().id() as u64,
                        i,
                        if node.data().is_dir() {
                            FileType::Directory
                        } else {
                            FileType::RegularFile
                        },
                        child.name().unwrap(),
                    );

                    if full {
                        break;
                    }

                    i += 1;
                }
                reply.ok();
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn create(
        &mut self,
        _req: &Request,
        parent_id: u64,
        name: &OsStr,
        mode: u32,
        _umask: u32,
        _flags: i32,
        reply: ReplyCreate,
    ) {
        let parent_ptr = TreePtr::<Node>::new(parent_id as u32);
        let ctime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        match self.fs.tx(|tx| {
            let node = tx.create_node(
                parent_ptr,
                name.to_str().unwrap(),
                Node::MODE_FILE | (mode as u16 & Node::MODE_PERM),
                ctime.as_secs(),
                ctime.subsec_nanos(),
            )?;
            tx.on_open_node(node.ptr())?;
            Ok(node)
        }) {
            Ok(node) => {
                reply.created(&TTL, &node_attr(&node), 0, 0, 0);
            }
            Err(error) => {
                reply.error(fuser::Errno::from_i32(error.errno));
            }
        }
    }

    fn mkdir(
        &mut self,
        _req: &Request,
        parent_id: u64,
        name: &OsStr,
        mode: u32,
        _umask: u32,
        reply: ReplyEntry,
    ) {
        let parent_ptr = TreePtr::<Node>::new(parent_id as u32);
        let ctime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        match self.fs.tx(|tx| {
            tx.create_node(
                parent_ptr,
                name.to_str().unwrap(),
                Node::MODE_DIR | (mode as u16 & Node::MODE_PERM),
                ctime.as_secs(),
                ctime.subsec_nanos(),
            )
        }) {
            Ok(node) => {
                reply.entry(&TTL, &node_attr(&node), 0);
            }
            Err(error) => {
                reply.error(fuser::Errno::from_i32(error.errno));
            }
        }
    }

    fn rmdir(&mut self, _req: &Request, parent_id: u64, name: &OsStr, reply: ReplyEmpty) {
        let parent_ptr = TreePtr::<Node>::new(parent_id as u32);
        match self
            .fs
            .tx(|tx| tx.remove_node(parent_ptr, name.to_str().unwrap(), Node::MODE_DIR))
        {
            Ok(_) => {
                reply.ok();
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn unlink(&mut self, _req: &Request, parent_id: u64, name: &OsStr, reply: ReplyEmpty) {
        let parent_ptr = TreePtr::<Node>::new(parent_id as u32);
        match self
            .fs
            .tx(|tx| tx.remove_node(parent_ptr, name.to_str().unwrap(), Node::MODE_FILE))
        {
            Ok(_) => {
                reply.ok();
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn statfs(&mut self, _req: &Request, _ino: u64, reply: ReplyStatfs) {
        let bsize = BLOCK_SIZE;
        // Fix: Use accessor for header
        let blocks = self.fs.header().size() / bsize;
        let bfree = self.fs.allocator().free();
        reply.statfs(blocks, bfree, bfree, 0, 0, bsize as u32, 256, 0);
    }

    fn symlink(
        &mut self,
        _req: &Request,
        parent_id: u64,
        name: &OsStr,
        link: &Path,
        reply: ReplyEntry,
    ) {
        let parent_ptr = TreePtr::<Node>::new(parent_id as u32);
        let ctime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        match self.fs.tx(|tx| {
            let node = tx.create_node(
                parent_ptr,
                name.to_str().unwrap(),
                Node::MODE_SYMLINK | 0o777,
                ctime.as_secs(),
                ctime.subsec_nanos(),
            )?;

            let mtime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
            tx.write_node(
                node.ptr(),
                0,
                link.as_os_str().as_bytes(),
                mtime.as_secs(),
                mtime.subsec_nanos(),
            )?;

            Ok(node)
        }) {
            Ok(node) => {
                reply.entry(&TTL, &node_attr(&node), 0);
            }
            Err(error) => {
                reply.error(fuser::Errno::from_i32(error.errno));
            }
        }
    }

    fn readlink(&mut self, _req: &Request, node_id: u64, reply: ReplyData) {
        let node_ptr = TreePtr::<Node>::new(node_id as u32);
        let atime = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        let mut data = vec![0; 4096];
        match self.fs.tx(|tx| {
            tx.read_node(
                node_ptr,
                0,
                &mut data,
                atime.as_secs(),
                atime.subsec_nanos(),
            )
        }) {
            Ok(count) => {
                reply.data(&data[..count]);
            }
            Err(err) => {
                reply.error(fuser::Errno::from_i32(err.errno));
            }
        }
    }

    fn rename(
        &mut self,
        _req: &Request,
        orig_parent: u64,
        orig_name: &OsStr,
        new_parent: u64,
        new_name: &OsStr,
        _flags: u32,
        reply: ReplyEmpty,
    ) {
        let orig_parent_ptr = TreePtr::<Node>::new(orig_parent as u32);
        let orig_name = orig_name.to_str().expect("name is not utf-8");
        let new_parent_ptr = TreePtr::<Node>::new(new_parent as u32);
        let new_name = new_name.to_str().expect("name is not utf-8");

        match self
            .fs
            .tx(|tx| tx.rename_node(orig_parent_ptr, orig_name, new_parent_ptr, new_name))
        {
            Ok(()) => reply.ok(),
            Err(err) => reply.error(fuser::Errno::from_i32(err.errno)),
        }
    }

    fn setxattr(
        &mut self,
        _req: &Request,
        node_id: u64,
        name: &OsStr,
        value: &[u8],
        _flags: i32,
        _position: u32,
        reply: ReplyEmpty,
    ) {
        if name.to_str() == Some("system.posix_acl_access") {
            if value.len() < 4 {
                reply.error(fuser::Errno::from_i32(syscall::error::EINVAL));
                return;
            }

            let count = (value.len() - 4) / 8;
            if count > crate::node::ACL_ENTRIES_PER_BLOCK {
                reply.error(fuser::Errno::from_i32(syscall::error::ENOSPC));
                return;
            }

            let mut acl = crate::node::AclList::default();
            for i in 0..count {
                let off = 4 + i * 8;
                if off + 8 > value.len() { break; }

                let tag = u16::from_le_bytes([value[off], value[off+1]]);
                let perm = u16::from_le_bytes([value[off+2], value[off+3]]);
                let id = u32::from_le_bytes([value[off+4], value[off+5], value[off+6], value[off+7]]);

                // Basic mapping
                let my_tag = match tag {
                    1 => crate::node::ACL_TAG_USER,
                    2 => crate::node::ACL_TAG_USER,
                    4 => crate::node::ACL_TAG_GROUP,
                    _ => 0,
                };

                if my_tag != 0 {
                    acl.entries[i] = crate::node::AclEntry {
                        tag: my_tag,
                        id: id.into(),
                        perms: perm.into(),
                    };
                }
            }

            let node_ptr = TreePtr::<Node>::new(node_id as u32);
            match self.fs.tx(|tx| tx.set_acl(node_ptr, &acl)) {
                Ok(_) => reply.ok(),
                Err(e) => reply.error(fuser::Errno::from_i32(e.errno)),
            }
        } else {
            reply.error(fuser::Errno::from_i32(syscall::error::EOPNOTSUPP));
        }
    }

    fn getxattr(&mut self, _req: &Request, _inode: u64, _name: &OsStr, _size: u32, reply: ReplyXattr) {
        reply.error(fuser::Errno::from_i32(syscall::error::EOPNOTSUPP));
    }
}
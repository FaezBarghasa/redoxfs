//! # RedoxFS
//!
//! RedoxFS is a file system inspired by ZFS, designed for the Redox operating system.
//! It supports features like Copy-on-Write (CoW), transparent encryption, and data checksumming.
//!
//! ## Architecture
//!
//! - **Block-based**: The filesystem is built on top of a block device abstraction (`Disk` trait).
//! - **Copy-on-Write**: Data is never overwritten. New blocks are allocated for every write, ensuring consistency and enabling snapshots (though snapshots are not fully implemented in this crate).
//! - **H-Tree**: Directories use an H-Tree structure for efficient lookups.
//! - **Encryption**: Optional AES-XTS encryption for data confidentiality.
//!
//! ## Usage
//!
//! To mount a filesystem, use the `mount` function (requires `std` feature).
//! To create a filesystem, use `FileSystem::create`.

#![crate_name = "redoxfs"]
#![crate_type = "lib"]
#![cfg_attr(not(feature = "std"), no_std)]
#![allow(clippy::or_fun_call)]
#![allow(unexpected_cfgs)]

extern crate alloc;

use core::sync::atomic::AtomicUsize;

pub const ALLOC_GC_THRESHOLD: u64 = 1024;
pub const BLOCK_SIZE: u64 = 4096;
pub const RECORD_LEVEL: usize = 5;
pub const RECORD_SIZE: u64 = BLOCK_SIZE << RECORD_LEVEL;
pub const SIGNATURE: &[u8; 8] = b"RedoxFS\0";
pub const VERSION: u64 = 8;
pub const DIR_ENTRY_MAX_LENGTH: usize = 252;

pub static IS_UMT: AtomicUsize = AtomicUsize::new(0);

<<<<<<< HEAD
pub const HEADER_RING: u64 = 256;

pub use self::allocator::{AllocEntry, AllocList, Allocator, ALLOC_LIST_ENTRIES};
=======
pub use self::allocator::{ALLOC_LIST_ENTRIES, AllocEntry, AllocList, Allocator, ReleaseList};
>>>>>>> upstream/master
#[cfg(feature = "std")]
pub use self::archive::{archive, archive_at};
pub use self::block::{
    BlockAddr, BlockData, BlockLevel, BlockList, BlockMeta, BlockPtr, BlockRaw, BlockTrait,
};
#[cfg(feature = "std")]
pub use self::clone::clone;
pub use self::dir::{DirEntry, DirList};
pub use self::disk::*;
pub use self::filesystem::FileSystem;
<<<<<<< HEAD
pub use self::header::Header;
=======
pub use self::header::{HEADER_RING, Header};
>>>>>>> upstream/master
pub use self::key::{Key, KeySlot, Salt};
#[cfg(feature = "std")]
pub use self::mount::mount;
pub use self::node::{Node, NodeFlags, NodeLevel, NodeLevelData};
pub use self::quota::{QuotaEntry, QuotaList, QuotaRoot};
pub use self::record::RecordRaw;
pub use self::transaction::Transaction;
pub use self::tree::{Tree, TreeData, TreeList, TreePtr};
#[cfg(feature = "std")]
pub use self::unmount::unmount_path;

mod allocator;
#[cfg(feature = "std")]
mod archive;
mod block;
#[cfg(feature = "std")]
mod clone;
mod dir;
mod disk;
mod filesystem;
mod header;
mod htree;
mod key;
#[cfg(all(feature = "std", not(fuzzing)))]
mod mount;
#[cfg(all(feature = "std", fuzzing))]
pub mod mount;
mod node;
mod record;
mod transaction;
mod tree;
#[cfg(feature = "std")]
mod unmount;

mod quota;

// New Modules
pub mod blinktree;
#[cfg(feature = "std")]
pub mod journal;
pub mod shard;

#[cfg(all(feature = "std", test))]
mod tests;

//! Zero-dependency read-only `mmap` helper for the untrusted `.olean` reader layer.
//!
//! # Safety / Operational Notes
//! - Read-only `MAP_PRIVATE` mappings avoid copying `.olean` files into heap `Vec<u8>` buffers
//!   and share OS file-cache pages across runs.
//! - If an underlying `.olean` file is truncated by another process while mapped, reading past
//!   the new end can raise `SIGBUS`. Set `LEANBC_NO_MMAP=1` to force heap `std::fs::read` fallback.

use std::ops::Deref;
use std::path::Path;

/// Backing storage for an `.olean` file: either a read-only `mmap` view or an owned heap buffer.
pub enum FileBytes {
    #[allow(dead_code)]
    Mapped { ptr: *const u8, len: usize },
    Owned(Vec<u8>),
}

// SAFETY: `Mapped` points to an immutable `PROT_READ | MAP_PRIVATE` mapping that remains valid
// until `Drop` calls `munmap`. No interior mutability exists.
unsafe impl Send for FileBytes {}
unsafe impl Sync for FileBytes {}

impl Deref for FileBytes {
    type Target = [u8];

    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Mapped { ptr, len } => unsafe { core::slice::from_raw_parts(*ptr, *len) },
            Self::Owned(v) => v.as_slice(),
        }
    }
}

impl Drop for FileBytes {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Self::Mapped { ptr, len } = *self {
            if len > 0 && !ptr.is_null() {
                unsafe {
                    let _ = unix_sys::munmap(ptr as *mut core::ffi::c_void, len);
                }
            }
        }
    }
}

#[cfg(unix)]
mod unix_sys {
    use core::ffi::c_void;

    pub const PROT_READ: i32 = 1;
    pub const MAP_PRIVATE: i32 = 2;
    pub const MAP_FAILED: *mut c_void = !0usize as *mut c_void;

    unsafe extern "C" {
        pub fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            off: i64,
        ) -> *mut c_void;
        pub fn munmap(addr: *mut c_void, len: usize) -> i32;
    }
}

/// Read `path` via read-only `MAP_PRIVATE` `mmap` on Unix (unless `LEANBC_NO_MMAP=1` or empty),
/// falling back cleanly to `std::fs::read` on failure or non-Unix platforms.
pub fn read_file(path: &Path) -> std::io::Result<FileBytes> {
    #[cfg(unix)]
    {
        use std::fs::File;
        use std::os::fd::AsRawFd;

        if std::env::var_os("LEANBC_NO_MMAP").is_some_and(|v| v == "1") {
            return Ok(FileBytes::Owned(std::fs::read(path)?));
        }
        let file = File::open(path)?;
        let len_u64 = file.metadata()?.len();
        if len_u64 == 0 {
            return Ok(FileBytes::Owned(Vec::new()));
        }
        let Ok(len) = usize::try_from(len_u64) else {
            return Ok(FileBytes::Owned(std::fs::read(path)?));
        };
        let ptr = unsafe {
            unix_sys::mmap(
                core::ptr::null_mut(),
                len,
                unix_sys::PROT_READ,
                unix_sys::MAP_PRIVATE,
                file.as_raw_fd(),
                0,
            )
        };
        if ptr == unix_sys::MAP_FAILED || ptr.is_null() {
            return Ok(FileBytes::Owned(std::fs::read(path)?));
        }
        // POSIX guarantees the mapping stays valid after closing `fd`.
        drop(file);
        Ok(FileBytes::Mapped {
            ptr: ptr as *const u8,
            len,
        })
    }

    #[cfg(not(unix))]
    {
        Ok(FileBytes::Owned(std::fs::read(path)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_file_roundtrip_and_empty_owned() {
        let dir = std::env::temp_dir();
        let pid = std::process::id();
        let p_data = dir.join(format!("leanbc_mmap_test_{pid}.bin"));
        let p_empty = dir.join(format!("leanbc_mmap_empty_{pid}.bin"));

        let payload: Vec<u8> = (0..8192u32).map(|i| (i.wrapping_mul(31) & 0xFF) as u8).collect();
        std::fs::write(&p_data, &payload).expect("write test payload");
        std::fs::write(&p_empty, &[]).expect("write empty file");

        let fb = read_file(&p_data).expect("read_file payload");
        assert_eq!(&*fb, payload.as_slice());

        let fb_empty = read_file(&p_empty).expect("read_file empty");
        assert!(matches!(fb_empty, FileBytes::Owned(ref v) if v.is_empty()));
        assert_eq!(fb_empty.len(), 0);

        drop(fb);
        drop(fb_empty);
        let _ = std::fs::remove_file(&p_data);
        let _ = std::fs::remove_file(&p_empty);
    }
}

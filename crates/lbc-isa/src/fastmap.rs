use alloc::vec;
use alloc::vec::Vec;

/// Fast hash trait for `#![no_std]` zero-dependency flat hash maps.
pub trait FastKey: Copy + Eq + Default {
    fn fast_hash(self) -> usize;
}

impl FastKey for u32 {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        // Full-avalanche 32-bit mix so bit-31 (SCRATCH_BIT) spreads cleanly into low buckets.
        let mut x = self ^ (self >> 16);
        x = x.wrapping_mul(0x045d_9f3b);
        (x ^ (x >> 16)) as usize
    }
}

impl FastKey for u64 {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        let mut x = self ^ (self >> 30);
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        ((x ^ (x >> 27)) >> 32) as usize
    }
}

impl FastKey for (u32, u32) {
    #[inline(always)]
    fn fast_hash(self) -> usize {
        let x = ((self.0 as u64) << 32) | (self.1 as u64);
        x.fast_hash()
    }
}

#[derive(Copy, Clone, Debug)]
struct Slot<K, V> {
    gen_id: u32,
    key: K,
    val: V,
}

/// `#![no_std]` flat open-addressed hash table with **O(1) generation-stamped `clear()`**
/// and optional probe-length measurement for adaptive horizon melting.
#[derive(Clone, Debug)]
pub struct GenMap<K: FastKey, V: Copy + Default> {
    slots: Vec<Slot<K, V>>,
    len: usize,
    gen_id: u32,
}

impl<K: FastKey, V: Copy + Default> Default for GenMap<K, V> {
    fn default() -> Self {
        Self::with_capacity(64)
    }
}

impl<K: FastKey, V: Copy + Default> GenMap<K, V> {
    pub fn with_capacity(min_cap: usize) -> Self {
        let cap = min_cap.max(16).next_power_of_two();
        Self {
            slots: vec![
                Slot {
                    gen_id: 0,
                    key: K::default(),
                    val: V::default(),
                };
                cap
            ],
            len: 0,
            gen_id: 1,
        }
    }

    /// Zero-allocation placeholder for temporary `core::mem::replace` swaps (never lookup/insert on it).
    #[inline(always)]
    pub const fn placeholder() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            gen_id: 1,
        }
    }

    /// O(1) logical clear (zero memory writes except on 2^32 wraparound).
    #[inline(always)]
    pub fn clear(&mut self) {
        self.len = 0;
        self.gen_id = self.gen_id.wrapping_add(1);
        if self.gen_id == 0 {
            for s in &mut self.slots {
                s.gen_id = 0;
            }
            self.gen_id = 1;
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn get(&self, key: K) -> Option<V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let cur_gen = self.gen_id;
        let mut idx = key.fast_hash() & mask;
        loop {
            let s = self.slots[idx];
            if s.gen_id != cur_gen {
                return None;
            }
            if s.key == key {
                return Some(s.val);
            }
            idx = (idx + 1) & mask;
        }
    }

    /// Lookup returning `(Option<V>, probes_walked)` for adaptive cache-stress telemetry.
    #[inline(always)]
    pub fn get_instrumented(&self, key: K) -> (Option<V>, u32) {
        if self.slots.is_empty() {
            return (None, 0);
        }
        let mask = self.slots.len() - 1;
        let cur_gen = self.gen_id;
        let mut idx = key.fast_hash() & mask;
        let mut probes = 1u32;
        loop {
            let s = self.slots[idx];
            if s.gen_id != cur_gen {
                return (None, probes);
            }
            if s.key == key {
                return (Some(s.val), probes);
            }
            idx = (idx + 1) & mask;
            probes += 1;
        }
    }

    #[inline]
    pub fn insert(&mut self, key: K, val: V) {
        if self.slots.is_empty() {
            self.init_slots(16);
        } else if (self.len + 1) * 10 >= self.slots.len() * 6 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let cur_gen = self.gen_id;
        let mut idx = key.fast_hash() & mask;
        loop {
            let s = &mut self.slots[idx];
            if s.gen_id != cur_gen {
                s.gen_id = cur_gen;
                s.key = key;
                s.val = val;
                self.len += 1;
                return;
            }
            if s.key == key {
                s.val = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    #[cold]
    fn init_slots(&mut self, cap: usize) {
        self.slots = vec![
            Slot {
                gen_id: 0,
                key: K::default(),
                val: V::default(),
            };
            cap.max(16).next_power_of_two()
        ];
        self.len = 0;
        self.gen_id = 1;
    }

    #[cold]
    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let cur_gen = self.gen_id;
        let mut new_slots = vec![
            Slot {
                gen_id: 0,
                key: K::default(),
                val: V::default(),
            };
            new_cap
        ];
        let mask = new_cap - 1;
        for s in &self.slots {
            if s.gen_id == cur_gen {
                let mut idx = s.key.fast_hash() & mask;
                while new_slots[idx].gen_id == cur_gen {
                    idx = (idx + 1) & mask;
                }
                new_slots[idx] = *s;
            }
        }
        self.slots = new_slots;
    }
}

/// `#![no_std]` generation-stamped hash set with O(1) `clear()`.
#[derive(Clone, Debug)]
pub struct GenSet<K: FastKey> {
    map: GenMap<K, ()>,
}

impl<K: FastKey> Default for GenSet<K> {
    fn default() -> Self {
        Self::with_capacity(64)
    }
}

impl<K: FastKey> GenSet<K> {
    pub fn with_capacity(min_cap: usize) -> Self {
        Self {
            map: GenMap::with_capacity(min_cap),
        }
    }

    #[inline(always)]
    pub fn clear(&mut self) {
        self.map.clear();
    }

    #[inline(always)]
    pub fn contains(&self, key: K) -> bool {
        self.map.get(key).is_some()
    }

    #[inline(always)]
    pub fn insert(&mut self, key: K) -> bool {
        if self.map.get(key).is_some() {
            return false;
        }
        self.map.insert(key, ());
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placeholder_get_and_insert_are_safe() {
        let mut m: GenMap<u32, u32> = GenMap::placeholder();
        assert_eq!(m.get(42), None);
        let (hit, probes) = m.get_instrumented(42);
        assert_eq!(hit, None);
        assert_eq!(probes, 0);
        m.insert(42, 99);
        assert_eq!(m.get(42), Some(99));
        m.clear();
        assert_eq!(m.get(42), None);
    }
}

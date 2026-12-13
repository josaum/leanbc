use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct KernelHook {
    #[allow(dead_code)]
    pub id: u8,
    pub name: &'static str,
    /// Measured incremental WASM TCB footprint in bytes (release + wasm-opt).
    pub wasm_bytes: u32,
    /// Estimated TCB lines of Rust code (audit complexity).
    pub tcb_loc: u32,
}

/// Telemetry collected per declaration during a profiling pass over `.olean` modules.
#[derive(Copy, Clone, Debug)]
pub struct DeclCoverageRecord {
    /// Bitmask of kernel hooks required for this declaration to verify within `H_max`.
    /// `0` means already verified by the bare baseline TCB.
    pub req_hooks_mask: u32,
    /// Importance weight (e.g., 1 + transitive downstream dependents).
    pub weight: u64,
    /// VM steps saved when all hooks in `speedup_mask` are active.
    pub speedup_mask: u32,
    pub steps_saved: u64,
}

#[derive(Clone, Debug)]
pub struct ParetoPoint {
    pub hook_mask: u32,
    pub wasm_bytes: u32,
    pub tcb_loc: u32,
    pub decls_verified: u64,
    pub total_decls: u64,
    pub weighted_coverage: u64,
    #[allow(dead_code)]
    pub total_weight: u64,
    pub steps_saved: u64,
}

#[derive(Copy, Clone)]
struct AggBucket {
    req_mask: u32,
    count: u64,
    weight: u64,
}

#[derive(Copy, Clone)]
struct SpeedBucket {
    mask: u32,
    steps_saved: u64,
}

/// Computes the exact Pareto-optimal frontier of `(wasm_bytes, decls_verified, steps_saved)`
/// subject to `wasm_bytes <= max_wasm_budget`.
pub fn solve_kernel_pareto(
    hooks: &[KernelHook],
    records: &[DeclCoverageRecord],
    max_wasm_budget: u32,
) -> Vec<ParetoPoint> {
    assert!(
        hooks.len() <= 20,
        "exact 2^R solver expects <= 20 hooks; got {}",
        hooks.len()
    );

    let total_decls = records.len() as u64;
    let total_weight: u64 = records.iter().map(|r| r.weight).sum();

    // Compress N declarations (e.g. 50,000+) into O(unique masks) buckets.
    let mut req_map: HashMap<u32, (u64, u64)> = HashMap::new();
    let mut spd_map: HashMap<u32, u64> = HashMap::new();
    for r in records {
        let e = req_map.entry(r.req_hooks_mask).or_insert((0, 0));
        e.0 += 1;
        e.1 += r.weight;
        if r.speedup_mask != 0 && r.steps_saved > 0 {
            *spd_map.entry(r.speedup_mask).or_insert(0) += r.steps_saved;
        }
    }
    let req_buckets: Vec<AggBucket> = req_map
        .into_iter()
        .map(|(req_mask, (count, weight))| AggBucket {
            req_mask,
            count,
            weight,
        })
        .collect();
    let spd_buckets: Vec<SpeedBucket> = spd_map
        .into_iter()
        .map(|(mask, steps_saved)| SpeedBucket { mask, steps_saved })
        .collect();

    let n_subsets = 1u32 << hooks.len();
    let mut candidates = Vec::with_capacity(256);

    for subset in 0..n_subsets {
        let mut wasm_bytes = 0u32;
        let mut tcb_loc = 0u32;
        let mut m = subset;
        while m != 0 {
            let idx = m.trailing_zeros() as usize;
            m &= m - 1;
            wasm_bytes = wasm_bytes.saturating_add(hooks[idx].wasm_bytes);
            tcb_loc = tcb_loc.saturating_add(hooks[idx].tcb_loc);
        }
        if wasm_bytes > max_wasm_budget {
            continue;
        }

        let mut decls_verified = 0u64;
        let mut weighted_coverage = 0u64;
        for b in &req_buckets {
            if (b.req_mask & subset) == b.req_mask {
                decls_verified += b.count;
                weighted_coverage += b.weight;
            }
        }

        let mut steps_saved = 0u64;
        for s in &spd_buckets {
            if (s.mask & subset) == s.mask {
                steps_saved += s.steps_saved;
            }
        }

        candidates.push(ParetoPoint {
            hook_mask: subset,
            wasm_bytes,
            tcb_loc,
            decls_verified,
            total_decls,
            weighted_coverage,
            total_weight,
            steps_saved,
        });
    }

    // Sort by (wasm_bytes ASC, weighted_coverage DESC, steps_saved DESC, tcb_loc ASC)
    candidates.sort_by(|a, b| {
        a.wasm_bytes
            .cmp(&b.wasm_bytes)
            .then_with(|| b.weighted_coverage.cmp(&a.weighted_coverage))
            .then_with(|| b.steps_saved.cmp(&a.steps_saved))
            .then_with(|| a.tcb_loc.cmp(&b.tcb_loc))
    });

    // Keep strictly Pareto-undominated frontier over (wasm_bytes, weighted_coverage, steps_saved).
    let mut frontier: Vec<ParetoPoint> = Vec::new();
    for cand in candidates {
        let dominated = frontier.iter().any(|p| {
            p.wasm_bytes <= cand.wasm_bytes
                && p.weighted_coverage >= cand.weighted_coverage
                && p.steps_saved >= cand.steps_saved
                && (p.wasm_bytes < cand.wasm_bytes
                    || p.weighted_coverage > cand.weighted_coverage
                    || p.steps_saved > cand.steps_saved)
        });
        if !dominated {
            frontier.push(cand);
        }
    }
    frontier
}

pub fn format_hook_set(hooks: &[KernelHook], mask: u32) -> String {
    if mask == 0 {
        return String::from("(baseline TCB)");
    }
    let mut names = Vec::new();
    for (i, h) in hooks.iter().enumerate() {
        if (mask & (1u32 << i)) != 0 {
            names.push(h.name);
        }
    }
    names.join(" + ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_pareto_prunes_dominated_and_respects_budget() {
        let hooks = vec![
            KernelHook { id: 0, name: "FastCheap", wasm_bytes: 1_000, tcb_loc: 40 },
            KernelHook { id: 1, name: "SlowExpensive", wasm_bytes: 3_000, tcb_loc: 120 },
            KernelHook { id: 2, name: "OverBudget", wasm_bytes: 9_000, tcb_loc: 300 },
        ];
        let records = vec![
            DeclCoverageRecord { req_hooks_mask: 0, weight: 10, speedup_mask: 0, steps_saved: 0 },
            DeclCoverageRecord { req_hooks_mask: 1 << 0, weight: 20, speedup_mask: 1 << 0, steps_saved: 5_000 },
            DeclCoverageRecord { req_hooks_mask: 1 << 1, weight: 5, speedup_mask: 1 << 1, steps_saved: 100 },
            DeclCoverageRecord { req_hooks_mask: 1 << 2, weight: 50, speedup_mask: 1 << 2, steps_saved: 9_000 },
        ];
        let frontier = solve_kernel_pareto(&hooks, &records, 5_000);
        // OverBudget (9 KB) must be excluded; SlowExpensive alone (3 KB, +5 weight) is dominated by FastCheap (1 KB, +20 weight)!
        assert!(frontier.iter().all(|p| p.wasm_bytes <= 5_000));
        assert!(!frontier.iter().any(|p| p.hook_mask == (1 << 1)));
        assert!(frontier.iter().any(|p| p.hook_mask == 0));
        assert!(frontier.iter().any(|p| p.hook_mask == (1 << 0)));
        assert!(frontier.iter().any(|p| p.hook_mask == ((1 << 0) | (1 << 1))));
    }
}

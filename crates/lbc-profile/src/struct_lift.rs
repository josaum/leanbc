use lbc_isa::{Arena, ConstId, ConstMetaTable, ConstantInfo, ExprId, ExprKind};
use lbc_kernel::{KernelScratch, TypeChecker, VerifyOptions, finish_decl, level};
use lbc_vm::{WellKnown, instantiate_one};
use std::collections::HashMap;

/// Hardware carrier class discovered purely from `InductiveVal` + `ConstructorVal` CIC metadata
/// — **zero string-name matching** (`"Nat"`, `"Bool"`, `"Fin"`, `"UInt64"`, `"BitVec"`, `"Char"`
/// are NEVER checked by name!).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AlgebraicCarrier {
    /// 2-ctor self-recursive Peano shape (`Z : T`, `S : T -> T`) => hardware `BigNat`/`u64` ALU.
    PeanoU64 {
        zero_ctor: ConstId,
        succ_ctor: ConstId,
    },
    /// 1-ctor proof-carrying wrapper (`mk : (val : A) -> (inv : Prop)* -> T`) =>
    /// unboxed carrier inheriting `A`'s representation with `Prop` fields erased by proof irrelevance.
    UnboxedWrapper {
        carrier_field_idx: u16,
        total_fields: u16,
        prop_fields: u16,
        erased_prop_mask: u64,
        inner_head: Option<ConstId>,
    },
    /// 1-ctor zero-Prop single-field wrapper (`mk : (val : A) -> T`) => transparent newtype.
    NewtypeTransparent {
        inner_head: Option<ConstId>,
    },
    /// Finite nullary enumeration (`2..=256` 0-field constructors) => unboxed `u8` tag.
    EnumTagU8 {
        arity: u16,
    },
    /// 1-ctor zero-computational-field type (0 fields or all `Prop` fields) => zero-sized unit.
    UnitZeroSized {
        total_fields: u16,
        prop_fields: u16,
    },
    /// 0-ctor uninhabited type (`Empty`, `PEmpty`, `False`).
    EmptyUninhabited,
    /// Multi-field computational record (`Prod`, `Sigma`, `Array`, etc.).
    ProductRecord {
        comp_fields: u16,
        prop_fields: u16,
    },
    /// General recursive / indexed / multi-constructor algebraic data type.
    GeneralAdt,
}

#[derive(Clone, Debug)]
pub struct LiftedInductive {
    pub id: ConstId,
    pub name: String,
    pub carrier: AlgebraicCarrier,
    /// Transitive root inductive `ConstId` (e.g. `Nat` for `Int64 -> UInt64 -> BitVec -> Fin -> Nat`).
    pub transitive_root: ConstId,
    /// Transitive hardware target resolved by chasing `UnboxedWrapper`/`NewtypeTransparent` chains
    /// (e.g., `UInt64 -> BitVec -> Fin -> Nat => PeanoU64`).
    pub transitive_target: &'static str,
    pub chain: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct StructLiftReport {
    pub total_inductives: usize,
    pub prop_inductives_skipped: usize,
    pub peano_u64_count: usize,
    pub unboxed_wrapper_count: usize,
    pub newtype_count: usize,
    pub enum_u8_count: usize,
    pub unit_zst_count: usize,
    pub empty_count: usize,
    pub product_record_count: usize,
    pub general_adt_count: usize,
    pub transitive_peano_u64_count: usize,
    pub lifted: Vec<LiftedInductive>,
}

fn head_const_of_expr(arena: &Arena, mut e: ExprId) -> Option<ConstId> {
    while let ExprKind::App { fn_expr, .. } = arena.expr_kind(e) {
        e = fn_expr;
    }
    match arena.expr_kind(e) {
        ExprKind::Const { id, .. } => Some(id),
        _ => None,
    }
}

/// Checks whether an inductive's result sort is `Prop` (`Sort 0`) by walking its `Pi` telescope.
fn is_prop_inductive_ty(arena: &mut Arena, mut ty: ExprId) -> bool {
    while let ExprKind::Pi { body, .. } = arena.expr_kind(ty) {
        ty = body;
    }
    match arena.expr_kind(ty) {
        ExprKind::Sort(u) => level::is_zero(arena, u),
        _ => false,
    }
}

/// Inspects every `InductiveVal` in `decls` structurally (zero constant-name checks) using
/// `TypeChecker::ensure_sort_type` to distinguish erasable `Prop` fields from computational payload.
pub fn discover_structural_liftings(
    arena: &mut Arena,
    decls: &[ConstantInfo],
    meta: &ConstMetaTable,
    code: &[u32],
    wk: &WellKnown,
    scratch: &mut KernelScratch,
) -> StructLiftReport {
    let mut total_inductives = 0usize;
    let mut prop_inductives_skipped = 0usize;
    let mut peano_u64_count = 0usize;
    let mut unboxed_wrapper_count = 0usize;
    let mut newtype_count = 0usize;
    let mut enum_u8_count = 0usize;
    let mut unit_zst_count = 0usize;
    let mut empty_count = 0usize;
    let mut product_record_count = 0usize;
    let mut general_adt_count = 0usize;

    let mut by_id: HashMap<ConstId, AlgebraicCarrier> = HashMap::new();
    let mut ordered: Vec<(ConstId, AlgebraicCarrier)> = Vec::new();

    let opts = VerifyOptions {
        fuel_per_decl: 25_000,
        check_unsafe: false,
    };

    for d in decls {
        let ConstantInfo::Induct(ind) = d else {
            continue;
        };
        total_inductives += 1;
        if is_prop_inductive_ty(arena, ind.header.ty) {
            prop_inductives_skipped += 1;
            continue;
        }

        let cid = ind.header.id;
        let carrier = if ind.ctors.is_empty() {
            empty_count += 1;
            AlgebraicCarrier::EmptyUninhabited
        } else if ind.all.len() == 1
            && ind.num_params == 0
            && ind.num_indices == 0
            && ind.ctors.len() == 2
            && ind.is_rec
        {
            // Check 2-ctor Peano shape: one 0-field zero ctor, one 1-field self-recursive succ ctor.
            let c0 = decls.get(ind.ctors[0].0 as usize);
            let c1 = decls.get(ind.ctors[1].0 as usize);
            let peano = match (c0, c1) {
                (Some(ConstantInfo::Ctor(a)), Some(ConstantInfo::Ctor(b))) => {
                    let check_pair = |z: &lbc_isa::ConstructorVal, s: &lbc_isa::ConstructorVal| {
                        if z.num_fields != 0 || s.num_fields != 1 {
                            return false;
                        }
                        match arena.expr_kind(s.header.ty) {
                            ExprKind::Pi { binder_type, .. } => {
                                head_const_of_expr(arena, binder_type) == Some(cid)
                            }
                            _ => false,
                        }
                    };
                    if check_pair(a, b) {
                        Some((a.header.id, b.header.id))
                    } else if check_pair(b, a) {
                        Some((b.header.id, a.header.id))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((zero_ctor, succ_ctor)) = peano {
                peano_u64_count += 1;
                AlgebraicCarrier::PeanoU64 {
                    zero_ctor,
                    succ_ctor,
                }
            } else {
                general_adt_count += 1;
                AlgebraicCarrier::GeneralAdt
            }
        } else if ind.all.len() == 1
            && ind.num_params == 0
            && ind.num_indices == 0
            && !ind.is_rec
            && (2..=256).contains(&ind.ctors.len())
            && ind.ctors.iter().all(|&c| {
                matches!(
                    decls.get(c.0 as usize),
                    Some(ConstantInfo::Ctor(cv)) if cv.num_fields == 0
                )
            })
        {
            enum_u8_count += 1;
            AlgebraicCarrier::EnumTagU8 {
                arity: ind.ctors.len() as u16,
            }
        } else if ind.all.len() == 1
            && ind.num_indices == 0
            && !ind.is_rec
            && ind.ctors.len() == 1
        {
            // Single-constructor structure: inspect every field's CIC sort inside ScratchArena
            // to separate computational payload fields from erasable `Prop` invariant fields!
            let ctor_id = ind.ctors[0];
            if let Some(ConstantInfo::Ctor(cv)) = decls.get(ctor_id.0 as usize) {
                let prev_scratch = arena.enter_scratch();
                scratch.reset_for_decl();

                let mut comp_fields = 0u16;
                let mut prop_fields = 0u16;
                let mut erased_prop_mask = 0u64;
                let mut first_comp_idx = 0u16;
                let mut first_comp_head: Option<ConstId> = None;

                {
                    let mut cur = cv.header.ty;
                    let mut tc = TypeChecker::new(arena, decls, meta, code, wk, scratch, opts);
                    // Bind parameters first so field types can depend on them.
                    for _ in 0..cv.num_params {
                        if let ExprKind::Pi {
                            binder_type, body, ..
                        } = tc.arena.expr_kind(cur)
                        {
                            let fv = tc.push_local(binder_type, None);
                            cur = instantiate_one(tc.arena, body, fv);
                        } else {
                            break;
                        }
                    }
                    // Classify each constructor field via CIC sort inference.
                    for fidx in 0..cv.num_fields {
                        if let ExprKind::Pi {
                            binder_type, body, ..
                        } = tc.arena.expr_kind(cur)
                        {
                            let is_prop_field = match tc.ensure_sort_type(binder_type) {
                                Ok(u) => level::is_zero(tc.arena, u),
                                Err(_) => false,
                            };
                            if is_prop_field {
                                prop_fields += 1;
                                if fidx < 64 {
                                    erased_prop_mask |= 1u64 << fidx;
                                }
                            } else {
                                if comp_fields == 0 {
                                    first_comp_idx = fidx as u16;
                                    // Unwrap through WHNF if needed to reveal inner head type.
                                    let head = head_const_of_expr(tc.arena, binder_type).or_else(
                                        || {
                                            tc.whnf(binder_type)
                                                .ok()
                                                .and_then(|w| head_const_of_expr(tc.arena, w))
                                        },
                                    );
                                    first_comp_head = head;
                                }
                                comp_fields += 1;
                            }
                            let fv = tc.push_local(binder_type, None);
                            cur = instantiate_one(tc.arena, body, fv);
                        } else {
                            break;
                        }
                    }
                }

                arena.set_scratch_mode(prev_scratch);
                finish_decl(arena, scratch);

                if comp_fields == 0 {
                    unit_zst_count += 1;
                    AlgebraicCarrier::UnitZeroSized {
                        total_fields: cv.num_fields as u16,
                        prop_fields,
                    }
                } else if comp_fields == 1 && prop_fields >= 1 {
                    unboxed_wrapper_count += 1;
                    AlgebraicCarrier::UnboxedWrapper {
                        carrier_field_idx: first_comp_idx,
                        total_fields: cv.num_fields as u16,
                        prop_fields,
                        erased_prop_mask,
                        inner_head: first_comp_head,
                    }
                } else if comp_fields == 1 {
                    newtype_count += 1;
                    AlgebraicCarrier::NewtypeTransparent {
                        inner_head: first_comp_head,
                    }
                } else {
                    product_record_count += 1;
                    AlgebraicCarrier::ProductRecord {
                        comp_fields,
                        prop_fields,
                    }
                }
            } else {
                general_adt_count += 1;
                AlgebraicCarrier::GeneralAdt
            }
        } else {
            general_adt_count += 1;
            AlgebraicCarrier::GeneralAdt
        };

        by_id.insert(cid, carrier);
        ordered.push((cid, carrier));
    }

    // Resolve transitive hardware carriers across `UnboxedWrapper` / `NewtypeTransparent` chains!
    let mut transitive_peano_u64_count = 0usize;
    let mut lifted = Vec::with_capacity(ordered.len());

    for (cid, carrier) in ordered {
        let name = decls
            .get(cid.0 as usize)
            .map(|d| arena.format_name(d.header().name))
            .unwrap_or_else(|| format!("#{}", cid.0));
        let mut chain = vec![name.clone()];
        let mut cur_carrier = carrier;
        let mut cur_root = cid;
        let mut hops = 0usize;
        while hops < 8 {
            let next_opt = match cur_carrier {
                AlgebraicCarrier::UnboxedWrapper { inner_head, .. }
                | AlgebraicCarrier::NewtypeTransparent { inner_head } => inner_head,
                _ => None,
            };
            let Some(next_id) = next_opt else {
                break;
            };
            let next_name = decls
                .get(next_id.0 as usize)
                .map(|d| arena.format_name(d.header().name))
                .unwrap_or_else(|| format!("#{}", next_id.0));
            if chain.contains(&next_name) {
                break;
            }
            chain.push(next_name);
            cur_root = next_id;
            let Some(&next_c) = by_id.get(&next_id) else {
                break;
            };
            cur_carrier = next_c;
            hops += 1;
        }

        let transitive_target = match cur_carrier {
            AlgebraicCarrier::PeanoU64 { .. } => {
                transitive_peano_u64_count += 1;
                "PeanoU64 (unboxed u64/BigNat ALU)"
            }
            AlgebraicCarrier::EnumTagU8 { .. } => "EnumTagU8 (unboxed u8 tag)",
            AlgebraicCarrier::UnitZeroSized { .. } => "UnitZeroSized (0-byte erased)",
            AlgebraicCarrier::EmptyUninhabited => "Empty (uninhabited)",
            AlgebraicCarrier::UnboxedWrapper { .. } => "UnboxedWrapper (erased Prop inv)",
            AlgebraicCarrier::NewtypeTransparent { .. } => "NewtypeTransparent (generic param)",
            AlgebraicCarrier::ProductRecord { .. } => "ProductRecord (unboxed tuple)",
            AlgebraicCarrier::GeneralAdt => "GeneralAdt",
        };

        lifted.push(LiftedInductive {
            id: cid,
            name,
            carrier,
            transitive_root: cur_root,
            transitive_target,
            chain,
        });
    }

    StructLiftReport {
        total_inductives,
        prop_inductives_skipped,
        peano_u64_count,
        unboxed_wrapper_count,
        newtype_count,
        enum_u8_count,
        unit_zst_count,
        empty_count,
        product_record_count,
        general_adt_count,
        transitive_peano_u64_count,
        lifted,
    }
}

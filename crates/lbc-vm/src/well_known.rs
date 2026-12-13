use lbc_isa::{
    Arena, ConstId, ConstMetaTable, ConstantInfo, DefinitionSafety, ExprKind, LevelId, LevelNode,
    NameId, QuotKind, WellKnownTag,
};

/// Pre-resolved & structurally validated IDs of kernel-recognized constants in a `Bundle`
/// or streaming session.
#[derive(Clone, Default, Debug)]
pub struct WellKnown {
    pub nat: Option<ConstId>,
    pub nat_zero: Option<ConstId>,
    pub nat_succ: Option<ConstId>,
    pub nat_add: Option<ConstId>,
    pub nat_sub: Option<ConstId>,
    pub nat_mul: Option<ConstId>,
    pub nat_div: Option<ConstId>,
    pub nat_div_core: Option<ConstId>,
    pub nat_mod: Option<ConstId>,
    pub nat_mod_core: Option<ConstId>,
    pub nat_pow: Option<ConstId>,
    pub nat_beq: Option<ConstId>,
    pub nat_ble: Option<ConstId>,
    pub nat_gcd: Option<ConstId>,
    pub nat_land: Option<ConstId>,
    pub nat_lor: Option<ConstId>,
    pub nat_xor: Option<ConstId>,
    pub nat_shl: Option<ConstId>,
    pub nat_shr: Option<ConstId>,
    pub bool_true: Option<ConstId>,
    pub bool_false: Option<ConstId>,
    pub string: Option<ConstId>,
    pub string_of_list: Option<ConstId>,
    pub string_mk: Option<ConstId>,
    pub char: Option<ConstId>,
    pub char_of_nat: Option<ConstId>,
    pub list: Option<ConstId>,
    pub list_nil: Option<ConstId>,
    pub list_cons: Option<ConstId>,
    pub eq: Option<ConstId>,
    pub quot: Option<ConstId>,
    pub quot_mk: Option<ConstId>,
    pub quot_lift: Option<ConstId>,
    pub quot_ind: Option<ConstId>,
    // Standard logical/triage constants (used by pre-apoptosis corpus analyzer)
    pub false_id: Option<ConstId>,
    pub not_id: Option<ConstId>,
    pub true_id: Option<ConstId>,
    pub empty_id: Option<ConstId>,
    pub propext: Option<ConstId>,
    pub classical_choice: Option<ConstId>,
    pub quot_sound: Option<ConstId>,
    pub sorry_ax: Option<ConstId>,
}

/// Pre-interned target `NameId`s for O(1) zero-allocation streaming well-known matching.
#[derive(Copy, Clone, Debug)]
pub struct WellKnownNames {
    pub nat: NameId,
    pub nat_zero: NameId,
    pub nat_succ: NameId,
    pub nat_add: NameId,
    pub nat_sub: NameId,
    pub nat_mul: NameId,
    pub nat_div: NameId,
    pub nat_div_core: NameId,
    pub nat_mod: NameId,
    pub nat_mod_core: NameId,
    pub nat_pow: NameId,
    pub nat_beq: NameId,
    pub nat_ble: NameId,
    pub nat_gcd: NameId,
    pub nat_land: NameId,
    pub nat_lor: NameId,
    pub nat_xor: NameId,
    pub nat_shl: NameId,
    pub nat_shr: NameId,
    pub bool_true: NameId,
    pub bool_false: NameId,
    pub string: NameId,
    pub string_of_list: NameId,
    pub string_mk: NameId,
    pub char: NameId,
    pub char_of_nat: NameId,
    pub list: NameId,
    pub list_nil: NameId,
    pub list_cons: NameId,
    pub eq: NameId,
    pub quot: NameId,
    pub quot_mk: NameId,
    pub quot_lift: NameId,
    pub quot_ind: NameId,
    pub false_name: NameId,
    pub not_name: NameId,
    pub true_name: NameId,
    pub empty_name: NameId,
    pub propext: NameId,
    pub classical_choice: NameId,
    pub quot_sound: NameId,
    pub sorry_ax: NameId,
}

impl WellKnownNames {
    pub fn intern(arena: &mut Arena) -> Self {
        Self {
            nat: arena.mk_name_path("Nat"),
            nat_zero: arena.mk_name_path("Nat.zero"),
            nat_succ: arena.mk_name_path("Nat.succ"),
            nat_add: arena.mk_name_path("Nat.add"),
            nat_sub: arena.mk_name_path("Nat.sub"),
            nat_mul: arena.mk_name_path("Nat.mul"),
            nat_div: arena.mk_name_path("Nat.div"),
            nat_div_core: arena.mk_name_path("Nat.divCore"),
            nat_mod: arena.mk_name_path("Nat.mod"),
            nat_mod_core: arena.mk_name_path("Nat.modCore"),
            nat_pow: arena.mk_name_path("Nat.pow"),
            nat_beq: arena.mk_name_path("Nat.beq"),
            nat_ble: arena.mk_name_path("Nat.ble"),
            nat_gcd: arena.mk_name_path("Nat.gcd"),
            nat_land: arena.mk_name_path("Nat.land"),
            nat_lor: arena.mk_name_path("Nat.lor"),
            nat_xor: arena.mk_name_path("Nat.xor"),
            nat_shl: arena.mk_name_path("Nat.shiftLeft"),
            nat_shr: arena.mk_name_path("Nat.shiftRight"),
            bool_true: arena.mk_name_path("Bool.true"),
            bool_false: arena.mk_name_path("Bool.false"),
            string: arena.mk_name_path("String"),
            string_of_list: arena.mk_name_path("String.ofList"),
            string_mk: arena.mk_name_path("String.mk"),
            char: arena.mk_name_path("Char"),
            char_of_nat: arena.mk_name_path("Char.ofNat"),
            list: arena.mk_name_path("List"),
            list_nil: arena.mk_name_path("List.nil"),
            list_cons: arena.mk_name_path("List.cons"),
            eq: arena.mk_name_path("Eq"),
            quot: arena.mk_name_path("Quot"),
            quot_mk: arena.mk_name_path("Quot.mk"),
            quot_lift: arena.mk_name_path("Quot.lift"),
            quot_ind: arena.mk_name_path("Quot.ind"),
            false_name: arena.mk_name_path("False"),
            not_name: arena.mk_name_path("Not"),
            true_name: arena.mk_name_path("True"),
            empty_name: arena.mk_name_path("Empty"),
            propext: arena.mk_name_path("propext"),
            classical_choice: arena.mk_name_path("Classical.choice"),
            quot_sound: arena.mk_name_path("Quot.sound"),
            sorry_ax: arena.mk_name_path("sorryAx"),
        }
    }
}

#[inline]
fn is_valid_nat_induct(arena: &Arena, d: &ConstantInfo) -> bool {
    let ConstantInfo::Induct(ind) = d else {
        return false;
    };
    ind.num_params == 0
        && ind.num_indices == 0
        && ind.ctors.len() == 2
        && ind.header.level_params.is_empty()
        && matches!(arena.expr_kind(ind.header.ty), ExprKind::Sort(u) if u != LevelId(0))
}

#[inline]
fn is_valid_string_induct(arena: &Arena, d: &ConstantInfo) -> bool {
    let ConstantInfo::Induct(ind) = d else {
        return false;
    };
    ind.num_params == 0
        && ind.num_indices == 0
        && ind.ctors.len() == 1
        && ind.header.level_params.is_empty()
        && matches!(arena.expr_kind(ind.header.ty), ExprKind::Sort(u) if u != LevelId(0))
}

#[inline]
fn is_sort_type0(arena: &Arena, e: lbc_isa::ExprId) -> bool {
    matches!(
        arena.expr_kind(e),
        ExprKind::Sort(u)
            if matches!(
                arena.levels.get(u.0 as usize),
                Some(LevelNode::Succ(z))
                    if matches!(arena.levels.get(z.0 as usize), Some(LevelNode::Zero))
            )
    )
}

#[inline]
fn is_level_param0(arena: &Arena, l: LevelId) -> bool {
    matches!(arena.levels.get(l.0 as usize), Some(LevelNode::Param(0)))
}

#[inline]
fn is_sort_succ_param0(arena: &Arena, e: lbc_isa::ExprId) -> bool {
    matches!(
        arena.expr_kind(e),
        ExprKind::Sort(u)
            if matches!(
                arena.levels.get(u.0 as usize),
                Some(LevelNode::Succ(p)) if is_level_param0(arena, *p)
            )
    )
}

#[inline]
fn is_list_param0_app_bvar(
    arena: &Arena,
    list_id: ConstId,
    e: lbc_isa::ExprId,
    bvar_idx: u32,
) -> bool {
    let ExprKind::App { fn_expr, arg } = arena.expr_kind(e) else {
        return false;
    };
    matches!(
        arena.expr_kind(fn_expr),
        ExprKind::Const { id, levels }
            if id == list_id && levels.len() == 1 && is_level_param0(arena, levels[0])
    ) && matches!(arena.expr_kind(arg), ExprKind::BVar(idx) if idx == bvar_idx)
}

#[inline]
fn is_valid_list_induct(arena: &Arena, d: &ConstantInfo) -> bool {
    let ConstantInfo::Induct(ind) = d else {
        return false;
    };
    if ind.header.level_params.len() != 1
        || ind.num_params != 1
        || ind.num_indices != 0
        || ind.ctors.len() != 2
    {
        return false;
    }
    matches!(
        arena.expr_kind(ind.header.ty),
        ExprKind::Pi {
            binder_type, body, ..
        } if is_sort_succ_param0(arena, binder_type) && is_sort_succ_param0(arena, body)
    )
}

#[inline]
fn is_valid_list_nil_ctor(arena: &Arena, list_id: Option<ConstId>, d: &ConstantInfo) -> bool {
    let Some(lid) = list_id else {
        return false;
    };
    let ConstantInfo::Ctor(cv) = d else {
        return false;
    };
    if cv.induct != lid
        || cv.cidx != 0
        || cv.num_params != 1
        || cv.num_fields != 0
        || cv.header.level_params.len() != 1
    {
        return false;
    }
    matches!(
        arena.expr_kind(cv.header.ty),
        ExprKind::Pi {
            binder_type, body, ..
        } if is_sort_succ_param0(arena, binder_type)
            && is_list_param0_app_bvar(arena, lid, body, 0)
    )
}

#[inline]
fn is_valid_list_cons_ctor(arena: &Arena, list_id: Option<ConstId>, d: &ConstantInfo) -> bool {
    let Some(lid) = list_id else {
        return false;
    };
    let ConstantInfo::Ctor(cv) = d else {
        return false;
    };
    if cv.induct != lid
        || cv.cidx != 1
        || cv.num_params != 1
        || cv.num_fields != 2
        || cv.header.level_params.len() != 1
    {
        return false;
    }
    // `∀ (α : Sort (u+1)) (head : α) (tail : List.{u} α), List.{u} α`
    let ExprKind::Pi {
        binder_type: d0,
        body: b0,
        ..
    } = arena.expr_kind(cv.header.ty)
    else {
        return false;
    };
    if !is_sort_succ_param0(arena, d0) {
        return false;
    }
    let ExprKind::Pi {
        binder_type: d1,
        body: b1,
        ..
    } = arena.expr_kind(b0)
    else {
        return false;
    };
    if !matches!(arena.expr_kind(d1), ExprKind::BVar(0)) {
        return false;
    }
    let ExprKind::Pi {
        binder_type: d2,
        body: b2,
        ..
    } = arena.expr_kind(b1)
    else {
        return false;
    };
    is_list_param0_app_bvar(arena, lid, d2, 1) && is_list_param0_app_bvar(arena, lid, b2, 2)
}

#[inline]
fn is_valid_char_induct(arena: &Arena, d: &ConstantInfo) -> bool {
    let ConstantInfo::Induct(ind) = d else {
        return false;
    };
    ind.header.level_params.is_empty()
        && ind.num_params == 0
        && ind.num_indices == 0
        && ind.ctors.len() == 1
        && is_sort_type0(arena, ind.header.ty)
}

#[inline]
fn is_valid_char_of_nat(
    arena: &Arena,
    nat_id: Option<ConstId>,
    char_id: Option<ConstId>,
    d: &ConstantInfo,
) -> bool {
    let (Some(nid), Some(cid)) = (nat_id, char_id) else {
        return false;
    };
    let ConstantInfo::Def(v) = d else {
        return false;
    };
    if !v.header.level_params.is_empty() || v.safety == DefinitionSafety::Unsafe {
        return false;
    }
    matches!(
        arena.expr_kind(v.header.ty),
        ExprKind::Pi { binder_type, body, .. }
            if matches!(arena.expr_kind(binder_type), ExprKind::Const { id, levels } if id == nid && levels.is_empty())
                && matches!(arena.expr_kind(body), ExprKind::Const { id, levels } if id == cid && levels.is_empty())
    )
}

#[inline]
fn is_valid_string_of_list(
    arena: &Arena,
    list_id: Option<ConstId>,
    char_id: Option<ConstId>,
    string_id: Option<ConstId>,
    d: &ConstantInfo,
) -> bool {
    let (Some(lid), Some(cid), Some(sid)) = (list_id, char_id, string_id) else {
        return false;
    };
    let ConstantInfo::Def(v) = d else {
        return false;
    };
    if !v.header.level_params.is_empty() || v.safety == DefinitionSafety::Unsafe {
        return false;
    }
    let ExprKind::Pi {
        binder_type, body, ..
    } = arena.expr_kind(v.header.ty)
    else {
        return false;
    };
    let ExprKind::App { fn_expr, arg } = arena.expr_kind(binder_type) else {
        return false;
    };
    let list_zero_ok = matches!(
        arena.expr_kind(fn_expr),
        ExprKind::Const { id, levels }
            if id == lid
                && levels.len() == 1
                && matches!(arena.levels.get(levels[0].0 as usize), Some(LevelNode::Zero))
    );
    let char_arg_ok = matches!(
        arena.expr_kind(arg),
        ExprKind::Const { id, levels } if id == cid && levels.is_empty()
    );
    let ret_ok = matches!(
        arena.expr_kind(body),
        ExprKind::Const { id, levels } if id == sid && levels.is_empty()
    );
    list_zero_ok && char_arg_ok && ret_ok
}

#[inline]
fn is_valid_nat_binop(arena: &Arena, nat_id: Option<ConstId>, d: &ConstantInfo) -> bool {
    let Some(nid) = nat_id else {
        return false;
    };
    let ConstantInfo::Def(v) = d else {
        return false;
    };
    if !v.header.level_params.is_empty() || v.safety == DefinitionSafety::Unsafe {
        return false;
    }
    matches!(
        arena.expr_kind(v.header.ty),
        ExprKind::Pi { binder_type, .. }
            if matches!(arena.expr_kind(binder_type), ExprKind::Const { id, levels } if id == nid && levels.is_empty())
    )
}

impl WellKnown {
    /// O(1) structurally validated streaming registration of a declaration,
    /// returning its `WellKnownTag` for packing into `ConstMetaTable`.
    ///
    /// Prevents forged declarations named `"Nat"`/`"String"` (e.g. empty `Prop` inductives)
    /// from hijacking kernel literal typing or fast arithmetic reductions.
    #[inline]
    pub fn register_decl(
        &mut self,
        arena: &Arena,
        names: &WellKnownNames,
        d: &ConstantInfo,
    ) -> WellKnownTag {
        let h = d.header();
        let cid = h.id;
        let nid = h.name;
        if let ConstantInfo::Quot(q) = d {
            match q.kind {
                QuotKind::Type if self.quot.is_none() => self.quot = Some(cid),
                QuotKind::Ctor if self.quot_mk.is_none() => self.quot_mk = Some(cid),
                QuotKind::Lift if self.quot_lift.is_none() => self.quot_lift = Some(cid),
                QuotKind::Ind if self.quot_ind.is_none() => self.quot_ind = Some(cid),
                _ => {}
            }
            return WellKnownTag::None;
        }
        if nid == names.nat {
            if is_valid_nat_induct(arena, d) {
                self.nat = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.nat_zero {
            if matches!(d, ConstantInfo::Ctor(cv) if Some(cv.induct) == self.nat && cv.cidx == 0 && cv.num_params == 0 && cv.num_fields == 0)
            {
                self.nat_zero = Some(cid);
                return WellKnownTag::NatZero;
            }
            WellKnownTag::None
        } else if nid == names.nat_succ {
            if matches!(d, ConstantInfo::Ctor(cv) if Some(cv.induct) == self.nat && cv.cidx == 1 && cv.num_params == 0 && cv.num_fields == 1)
            {
                self.nat_succ = Some(cid);
                return WellKnownTag::NatSucc;
            }
            WellKnownTag::None
        } else if nid == names.nat_add && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_add = Some(cid);
            WellKnownTag::NatAdd
        } else if nid == names.nat_sub && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_sub = Some(cid);
            WellKnownTag::NatSub
        } else if nid == names.nat_mul && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_mul = Some(cid);
            WellKnownTag::NatMul
        } else if nid == names.nat_div && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_div = Some(cid);
            WellKnownTag::NatDiv
        } else if nid == names.nat_div_core && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_div_core = Some(cid);
            WellKnownTag::NatDiv
        } else if nid == names.nat_mod && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_mod = Some(cid);
            WellKnownTag::NatMod
        } else if nid == names.nat_mod_core && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_mod_core = Some(cid);
            WellKnownTag::NatMod
        } else if nid == names.nat_pow && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_pow = Some(cid);
            WellKnownTag::NatPow
        } else if nid == names.nat_beq && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_beq = Some(cid);
            WellKnownTag::NatBeq
        } else if nid == names.nat_ble && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_ble = Some(cid);
            WellKnownTag::NatBle
        } else if nid == names.nat_gcd && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_gcd = Some(cid);
            WellKnownTag::NatGcd
        } else if nid == names.nat_land && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_land = Some(cid);
            WellKnownTag::NatLand
        } else if nid == names.nat_lor && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_lor = Some(cid);
            WellKnownTag::NatLor
        } else if nid == names.nat_xor && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_xor = Some(cid);
            WellKnownTag::NatXor
        } else if nid == names.nat_shl && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_shl = Some(cid);
            WellKnownTag::NatShl
        } else if nid == names.nat_shr && is_valid_nat_binop(arena, self.nat, d) {
            self.nat_shr = Some(cid);
            WellKnownTag::NatShr
        } else if nid == names.bool_true {
            if matches!(d, ConstantInfo::Ctor(cv) if cv.num_params == 0 && cv.num_fields == 0 && cv.header.level_params.is_empty())
            {
                self.bool_true = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.bool_false {
            if matches!(d, ConstantInfo::Ctor(cv) if cv.num_params == 0 && cv.num_fields == 0 && cv.header.level_params.is_empty())
            {
                self.bool_false = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.string {
            if is_valid_string_induct(arena, d) {
                self.string = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.string_of_list {
            if is_valid_string_of_list(arena, self.list, self.char, self.string, d) {
                self.string_of_list = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.string_mk {
            self.string_mk = Some(cid);
            WellKnownTag::None
        } else if nid == names.char {
            if is_valid_char_induct(arena, d) {
                self.char = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.char_of_nat {
            if is_valid_char_of_nat(arena, self.nat, self.char, d) {
                self.char_of_nat = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.list {
            if is_valid_list_induct(arena, d) {
                self.list = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.list_nil {
            if is_valid_list_nil_ctor(arena, self.list, d) {
                self.list_nil = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.list_cons {
            if is_valid_list_cons_ctor(arena, self.list, d) {
                self.list_cons = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.eq {
            if matches!(d, ConstantInfo::Induct(ind) if ind.num_params == 2 && ind.num_indices == 1 && ind.ctors.len() == 1 && ind.header.level_params.len() == 1)
            {
                self.eq = Some(cid);
            }
            WellKnownTag::None
        } else if nid == names.false_name {
            self.false_id = Some(cid);
            WellKnownTag::None
        } else if nid == names.not_name {
            self.not_id = Some(cid);
            WellKnownTag::None
        } else if nid == names.true_name {
            self.true_id = Some(cid);
            WellKnownTag::None
        } else if nid == names.empty_name {
            self.empty_id = Some(cid);
            WellKnownTag::None
        } else if nid == names.propext {
            self.propext = Some(cid);
            WellKnownTag::None
        } else if nid == names.classical_choice {
            self.classical_choice = Some(cid);
            WellKnownTag::None
        } else if nid == names.quot_sound {
            self.quot_sound = Some(cid);
            WellKnownTag::None
        } else if nid == names.sorry_ax {
            self.sorry_ax = Some(cid);
            WellKnownTag::None
        } else {
            WellKnownTag::None
        }
    }

    /// Build a dense `ConstMetaTable` alongside `WellKnown` in one zero-allocation pass.
    pub fn resolve_with_meta(arena: &Arena, decls: &[ConstantInfo]) -> (Self, ConstMetaTable) {
        let wk = Self::resolve(arena, decls);
        let mut meta = ConstMetaTable::with_capacity(decls.len());
        for d in decls {
            let cid = d.header().id;
            let tag = wk.tag_for(cid);
            meta.set(cid, ConstMetaTable::pack_decl(d, tag));
        }
        (wk, meta)
    }

    #[inline]
    pub fn tag_for(&self, id: ConstId) -> WellKnownTag {
        let o = Some(id);
        if self.nat_zero == o { WellKnownTag::NatZero }
        else if self.nat_succ == o { WellKnownTag::NatSucc }
        else if self.nat_add == o { WellKnownTag::NatAdd }
        else if self.nat_sub == o { WellKnownTag::NatSub }
        else if self.nat_mul == o { WellKnownTag::NatMul }
        else if self.nat_div == o || self.nat_div_core == o { WellKnownTag::NatDiv }
        else if self.nat_mod == o || self.nat_mod_core == o { WellKnownTag::NatMod }
        else if self.nat_pow == o { WellKnownTag::NatPow }
        else if self.nat_gcd == o { WellKnownTag::NatGcd }
        else if self.nat_land == o { WellKnownTag::NatLand }
        else if self.nat_lor == o { WellKnownTag::NatLor }
        else if self.nat_xor == o { WellKnownTag::NatXor }
        else if self.nat_shl == o { WellKnownTag::NatShl }
        else if self.nat_shr == o { WellKnownTag::NatShr }
        else if self.nat_beq == o { WellKnownTag::NatBeq }
        else if self.nat_ble == o { WellKnownTag::NatBle }
        else { WellKnownTag::None }
    }

    /// Zero-allocation batch resolution over `decls` using `Arena::lookup_name_path`
    /// with structural validation on `Nat`, `String`, `Bool`, `Eq`, and `Nat.*` ops.
    pub fn resolve(arena: &Arena, decls: &[ConstantInfo]) -> Self {
        let mut wk = Self::default();
        let n_nat = arena.lookup_name_path("Nat");
        let n_nat_zero = arena.lookup_name_path("Nat.zero");
        let n_nat_succ = arena.lookup_name_path("Nat.succ");
        let n_nat_add = arena.lookup_name_path("Nat.add");
        let n_nat_sub = arena.lookup_name_path("Nat.sub");
        let n_nat_mul = arena.lookup_name_path("Nat.mul");
        let n_nat_div = arena.lookup_name_path("Nat.div");
        let n_nat_div_core = arena.lookup_name_path("Nat.divCore");
        let n_nat_mod = arena.lookup_name_path("Nat.mod");
        let n_nat_mod_core = arena.lookup_name_path("Nat.modCore");
        let n_nat_pow = arena.lookup_name_path("Nat.pow");
        let n_nat_beq = arena.lookup_name_path("Nat.beq");
        let n_nat_ble = arena.lookup_name_path("Nat.ble");
        let n_nat_gcd = arena.lookup_name_path("Nat.gcd");
        let n_nat_land = arena.lookup_name_path("Nat.land");
        let n_nat_lor = arena.lookup_name_path("Nat.lor");
        let n_nat_xor = arena.lookup_name_path("Nat.xor");
        let n_nat_shl = arena.lookup_name_path("Nat.shiftLeft");
        let n_nat_shr = arena.lookup_name_path("Nat.shiftRight");
        let n_bool_true = arena.lookup_name_path("Bool.true");
        let n_bool_false = arena.lookup_name_path("Bool.false");
        let n_string = arena.lookup_name_path("String");
        let n_string_of_list = arena.lookup_name_path("String.ofList");
        let n_string_mk = arena.lookup_name_path("String.mk");
        let n_char = arena.lookup_name_path("Char");
        let n_char_of_nat = arena.lookup_name_path("Char.ofNat");
        let n_list = arena.lookup_name_path("List");
        let n_list_nil = arena.lookup_name_path("List.nil");
        let n_list_cons = arena.lookup_name_path("List.cons");
        let n_eq = arena.lookup_name_path("Eq");
        let n_false = arena.lookup_name_path("False");
        let n_not = arena.lookup_name_path("Not");
        let n_true = arena.lookup_name_path("True");
        let n_empty = arena.lookup_name_path("Empty");
        let n_propext = arena.lookup_name_path("propext");
        let n_choice = arena.lookup_name_path("Classical.choice");
        let n_qsound = arena.lookup_name_path("Quot.sound");
        let n_sorry = arena.lookup_name_path("sorryAx");

        let mut resolve_one = |d: &ConstantInfo| {
            let h = d.header();
            let cid = h.id;
            let nid = Some(h.name);
            if let ConstantInfo::Quot(q) = d {
                match q.kind {
                    QuotKind::Type if wk.quot.is_none() => wk.quot = Some(cid),
                    QuotKind::Ctor if wk.quot_mk.is_none() => wk.quot_mk = Some(cid),
                    QuotKind::Lift if wk.quot_lift.is_none() => wk.quot_lift = Some(cid),
                    QuotKind::Ind if wk.quot_ind.is_none() => wk.quot_ind = Some(cid),
                    _ => {}
                }
                return;
            }
            if nid == n_nat {
                if is_valid_nat_induct(arena, d) {
                    wk.nat = Some(cid);
                }
            } else if nid == n_nat_zero {
                if matches!(d, ConstantInfo::Ctor(cv) if Some(cv.induct) == wk.nat && cv.cidx == 0 && cv.num_params == 0 && cv.num_fields == 0)
                {
                    wk.nat_zero = Some(cid);
                }
            } else if nid == n_nat_succ {
                if matches!(d, ConstantInfo::Ctor(cv) if Some(cv.induct) == wk.nat && cv.cidx == 1 && cv.num_params == 0 && cv.num_fields == 1)
                {
                    wk.nat_succ = Some(cid);
                }
            } else if nid == n_nat_add && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_add = Some(cid);
            } else if nid == n_nat_sub && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_sub = Some(cid);
            } else if nid == n_nat_mul && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_mul = Some(cid);
            } else if nid == n_nat_div && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_div = Some(cid);
            } else if nid == n_nat_div_core && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_div_core = Some(cid);
            } else if nid == n_nat_mod && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_mod = Some(cid);
            } else if nid == n_nat_mod_core && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_mod_core = Some(cid);
            } else if nid == n_nat_pow && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_pow = Some(cid);
            } else if nid == n_nat_beq && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_beq = Some(cid);
            } else if nid == n_nat_ble && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_ble = Some(cid);
            } else if nid == n_nat_gcd && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_gcd = Some(cid);
            } else if nid == n_nat_land && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_land = Some(cid);
            } else if nid == n_nat_lor && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_lor = Some(cid);
            } else if nid == n_nat_xor && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_xor = Some(cid);
            } else if nid == n_nat_shl && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_shl = Some(cid);
            } else if nid == n_nat_shr && is_valid_nat_binop(arena, wk.nat, d) {
                wk.nat_shr = Some(cid);
            } else if nid == n_bool_true {
                if matches!(d, ConstantInfo::Ctor(cv) if cv.num_params == 0 && cv.num_fields == 0 && cv.header.level_params.is_empty())
                {
                    wk.bool_true = Some(cid);
                }
            } else if nid == n_bool_false {
                if matches!(d, ConstantInfo::Ctor(cv) if cv.num_params == 0 && cv.num_fields == 0 && cv.header.level_params.is_empty())
                {
                    wk.bool_false = Some(cid);
                }
            } else if nid == n_string {
                if is_valid_string_induct(arena, d) {
                    wk.string = Some(cid);
                }
            } else if nid == n_string_of_list {
                if is_valid_string_of_list(arena, wk.list, wk.char, wk.string, d) {
                    wk.string_of_list = Some(cid);
                }
            } else if nid == n_string_mk {
                wk.string_mk = Some(cid);
            } else if nid == n_char {
                if is_valid_char_induct(arena, d) {
                    wk.char = Some(cid);
                }
            } else if nid == n_char_of_nat {
                if is_valid_char_of_nat(arena, wk.nat, wk.char, d) {
                    wk.char_of_nat = Some(cid);
                }
            } else if nid == n_list {
                if is_valid_list_induct(arena, d) {
                    wk.list = Some(cid);
                }
            } else if nid == n_list_nil {
                if is_valid_list_nil_ctor(arena, wk.list, d) {
                    wk.list_nil = Some(cid);
                }
            } else if nid == n_list_cons {
                if is_valid_list_cons_ctor(arena, wk.list, d) {
                    wk.list_cons = Some(cid);
                }
            } else if nid == n_eq {
                if matches!(d, ConstantInfo::Induct(ind) if ind.num_params == 2 && ind.num_indices == 1 && ind.ctors.len() == 1 && ind.header.level_params.len() == 1)
                {
                    wk.eq = Some(cid);
                }
            } else if nid == n_false {
                wk.false_id = Some(cid);
            } else if nid == n_not {
                wk.not_id = Some(cid);
            } else if nid == n_true {
                wk.true_id = Some(cid);
            } else if nid == n_empty {
                wk.empty_id = Some(cid);
            } else if nid == n_propext {
                wk.propext = Some(cid);
            } else if nid == n_choice {
                wk.classical_choice = Some(cid);
            } else if nid == n_qsound {
                wk.quot_sound = Some(cid);
            } else if nid == n_sorry {
                wk.sorry_ax = Some(cid);
            }
        };

        // 3-pass registration so HashMap-ordered batches always resolve Induct/Quot before
        // Ctors and Ctors before Defs/Nat.* ops.
        for d in decls {
            if matches!(d, ConstantInfo::Induct(_) | ConstantInfo::Quot(_)) {
                resolve_one(d);
            }
        }
        for d in decls {
            if matches!(d, ConstantInfo::Ctor(_)) {
                resolve_one(d);
            }
        }
        for d in decls {
            if !matches!(
                d,
                ConstantInfo::Induct(_) | ConstantInfo::Quot(_) | ConstantInfo::Ctor(_)
            ) {
                resolve_one(d);
            }
        }
        wk
    }
}

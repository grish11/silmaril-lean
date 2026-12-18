module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqC.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm bdPerm_apply_of tkn)
open _root_.SSA.V6807f849.SC.Pool (FMap.pick FMap.pick_val FMap.smul_val_fixed)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Infinite 𝔸] in
theorem proof_fta2_without_val {β : Type*} (m : FMap 𝔸 β) (P : Finset 𝔸) (a : 𝔸) :
    (m.without P).val a = if a ∈ P then none else m.val a := rfl

omit [Infinite 𝔸] in
theorem proof_fta2_mapOn_val {β : Type*} (m : FMap 𝔸 β) (H : Finset 𝔸) (f : β → β) (a : 𝔸) :
    (m.mapOn H f).val a = if a ∈ H then (m.val a).map f else m.val a := rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_fta2_setHeld_setHeld (c : LCell Fml) (b b' : Bool) :
    (c.setHeld b).setHeld b' = c.setHeld b' := rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_fta2_setHeld_self (c : LCell Fml) {b : Bool} (h : c.held = b) : c.setHeld b = c := by
  cases c; cases h; rfl

theorem proof_fta2_lift {g r S : Part 𝔸 W Fml} {P H : Finset 𝔸} (hr : Disjoint (tkn r) P)
    (hH : ∀ m ∈ H, m ∉ P → ∃ c, g.2.2.1.val m = some c ∧ c.held = false)
    (h : Join (markHeld H (stripTok P g)) r S) :
    ∃ g', Join g r g' ∧ markHeld H (stripTok P g') = S := by
  obtain ⟨j1, j2, j3, j4⟩ := part_join_iff.1 h
  have hr2 : ∀ m ∈ P, r.2.1.val m = none := fun m hm => FMap.val_eq_none fun h' =>
    Finset.disjoint_left.1 hr (Finset.mem_union_left _ (Finset.mem_union_left _ h')) hm
  have hr3 : ∀ m ∈ P, r.2.2.1.val m = none := fun m hm => FMap.val_eq_none fun h' =>
    Finset.disjoint_left.1 hr (Finset.mem_union_left _ (Finset.mem_union_right _ h')) hm
  have hr4 : ∀ m ∈ P, r.2.2.2.val m = none := fun m hm => FMap.val_eq_none fun h' =>
    Finset.disjoint_left.1 hr (Finset.mem_union_right _ h') hm
  have k2 : ∀ m, OJoin (if m ∈ P then none else g.2.1.val m) (r.2.1.val m) (S.2.1.val m) :=
    fun m => FMap.join_iff.1 j2 m
  have k4 : ∀ m, OJoin (if m ∈ P then none else g.2.2.2.val m) (r.2.2.2.val m) (S.2.2.2.val m) :=
    fun m => FMap.join_iff.1 j4 m
  have k3 : ∀ m, OJoin (if m ∈ H then (if m ∈ P then none else g.2.2.1.val m).map
      (fun c => c.setHeld true) else (if m ∈ P then none else g.2.2.1.val m))
      (r.2.2.1.val m) (S.2.2.1.val m) := fun m => FMap.join_iff.1 j3 m

  have hS2 : ∀ m ∈ P, S.2.1.val m = none := fun m hm => by
    have := k2 m; rw [ite_eq_left hm, hr2 m hm] at this; exact OJoin.none_left_iff.1 this
  have hS4 : ∀ m ∈ P, S.2.2.2.val m = none := fun m hm => by
    have := k4 m; rw [ite_eq_left hm, hr4 m hm] at this; exact OJoin.none_left_iff.1 this
  have hS3 : ∀ m ∈ P, S.2.2.1.val m = none := fun m hm => by
    have := k3 m
    rw [ite_eq_left hm, hr3 m hm] at this
    split_ifs at this <;> exact OJoin.none_left_iff.1 this
  have hSH : ∀ m ∈ H, m ∉ P → ∃ c e, g.2.2.1.val m = some c ∧ c.held = false ∧
      S.2.2.1.val m = some e ∧ e.held = true ∧
      OJoin (some (c.setHeld true)) (r.2.2.1.val m) (some e) := by
    intro m hmH hm
    obtain ⟨c, hc, hcf⟩ := hH m hmH hm
    have k := k3 m
    rw [ite_eq_left hmH, ite_eq_right hm, hc, Option.map_some] at k
    cases hrc : r.2.2.1.val m with
    | none =>
      rw [hrc] at k
      have e := OJoin.none_right_iff.1 k
      exact ⟨c, c.setHeld true, hc, hcf, e, rfl, OJoin.none_right _⟩
    | some d =>
      rw [hrc] at k
      obtain ⟨e, he, hSe⟩ := OJoin.some_some_iff.1 k
      obtain ⟨-, -, -, -, h5⟩ := LCell.cjoin_iff.1 he
      exact ⟨c, e, hc, hcf, hSe, by rw [h5]; rfl, OJoin.some_iff.2 he⟩
  refine ⟨(S.1, FMap.pick P g.2.1 S.2.1,
      FMap.pick P g.2.2.1 (S.2.2.1.mapOn H fun c => c.setHeld false), FMap.pick P g.2.2.2 S.2.2.2),
    part_join_iff.2 ⟨j1, FMap.join_iff.2 fun m => ?_, FMap.join_iff.2 fun m => ?_,
      FMap.join_iff.2 fun m => ?_⟩, ?_⟩
  · rw [FMap.pick_val]
    by_cases hm : m ∈ P
    · rw [ite_eq_left hm, hr2 m hm]; exact OJoin.none_right _
    · have := k2 m; rw [ite_eq_right hm] at this; rw [ite_eq_right hm]; exact this
  · rw [FMap.pick_val]
    by_cases hm : m ∈ P
    · rw [ite_eq_left hm, hr3 m hm]; exact OJoin.none_right _
    rw [ite_eq_right hm, proof_fta2_mapOn_val]
    by_cases hmH : m ∈ H
    · obtain ⟨c, e, hc, hcf, hSe, heh, k⟩ := hSH m hmH hm
      rw [ite_eq_left hmH, hc, hSe, Option.map_some]
      cases hrc : r.2.2.1.val m with
      | none =>
        rw [hrc] at k
        have e' := Option.some.inj (OJoin.none_right_iff.1 k)
        rw [e', proof_fta2_setHeld_setHeld, proof_fta2_setHeld_self c hcf]
        exact OJoin.none_right _
      | some d =>
        rw [hrc] at k
        obtain ⟨h1, h2, h3, h4, h5⟩ := LCell.cjoin_iff.1 (OJoin.some_iff.1 k)
        have hd : d.held = false := by
          cases hdh : d.held
          · rfl
          · exact (h4 ⟨rfl, hdh⟩).elim
        refine OJoin.some_iff.2 (LCell.cjoin_iff.2 ⟨h1, h2, h3, ?_, ?_⟩)
        · rw [hcf]; simp
        · rw [hcf, hd]; rfl
    · have := k3 m
      rw [ite_eq_right hmH, ite_eq_right hm] at this
      rw [ite_eq_right hmH]; exact this
  · rw [FMap.pick_val]
    by_cases hm : m ∈ P
    · rw [ite_eq_left hm, hr4 m hm]; exact OJoin.none_right _
    · have := k4 m; rw [ite_eq_right hm] at this; rw [ite_eq_right hm]; exact this
  · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · refine FMap.ext_val (funext fun m => ?_)
      show (if m ∈ P then none else (FMap.pick P g.2.1 S.2.1).val m) = S.2.1.val m
      by_cases hm : m ∈ P
      · rw [ite_eq_left hm, hS2 m hm]
      · rw [ite_eq_right hm, FMap.pick_val, ite_eq_right hm]
    · refine FMap.ext_val (funext fun m => ?_)
      show (if m ∈ H then (if m ∈ P then none else
          (FMap.pick P g.2.2.1 (S.2.2.1.mapOn H fun c => c.setHeld false)).val m).map
          (fun c => c.setHeld true) else (if m ∈ P then none else
          (FMap.pick P g.2.2.1 (S.2.2.1.mapOn H fun c => c.setHeld false)).val m)) = S.2.2.1.val m
      by_cases hm : m ∈ P
      · rw [ite_eq_left hm, hS3 m hm]; split_ifs <;> rfl
      rw [ite_eq_right hm, FMap.pick_val, ite_eq_right hm, proof_fta2_mapOn_val]
      by_cases hmH : m ∈ H
      · obtain ⟨c, e, -, -, hSe, heh, -⟩ := hSH m hmH hm
        rw [ite_eq_left hmH, ite_eq_left hmH, hSe, Option.map_some, Option.map_some, proof_fta2_setHeld_setHeld,
          proof_fta2_setHeld_self e heh]
      · rw [ite_eq_right hmH, ite_eq_right hmH]
    · refine FMap.ext_val (funext fun m => ?_)
      show (if m ∈ P then none else (FMap.pick P g.2.2.2 S.2.2.2).val m) = S.2.2.2.val m
      by_cases hm : m ∈ P
      · rw [ite_eq_left hm, hS4 m hm]
      · rw [ite_eq_right hm, FMap.pick_val, ite_eq_right hm]

theorem proof_fta2_mh_insert {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    {g : Part 𝔸 W Fml} {P H : Finset 𝔸} {n : 𝔸} (c : LCell Fml)
    (hP : n ∉ P) (hH : n ∉ H) :
    markHeld H (stripTok P ((g.1, g.2.1, g.2.2.1.insert n c, g.2.2.2) : Part 𝔸 W Fml)) =
      ((markHeld H (stripTok P g)).1, (markHeld H (stripTok P g)).2.1,
        (markHeld H (stripTok P g)).2.2.1.insert n c, (markHeld H (stripTok P g)).2.2.2) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  refine FMap.ext_val (funext fun m => ?_)
  show (if m ∈ H then (if m ∈ P then none else (g.2.2.1.insert n c).val m).map
      (fun c => c.setHeld true) else (if m ∈ P then none else (g.2.2.1.insert n c).val m)) =
    ((((g.2.2.1.without P).mapOn H fun c => c.setHeld true)).insert n c).val m
  by_cases hm : m = n
  · subst hm
    rw [ite_eq_right hH, ite_eq_right hP, FMap.val_insert_self, FMap.val_insert_self]
  · rw [FMap.val_insert_of_ne _ hm, FMap.val_insert_of_ne _ hm, proof_fta2_mapOn_val, proof_fta2_without_val]

theorem proof_fta2_smul_val_fix {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    (hfix : ∀ b ∈ m.dom, π b = b) (a : 𝔸) :
    (π • m).val a = (m.val a).map fun b => π • b := by
  cases hma : m.val a with
  | some v =>
    rw [FMap.smul_val_fixed (hfix a (FMap.mem_dom_of_eq_some hma)), hma]
  | none =>
    rw [FMap.smul_val]
    cases hmb : m.val (π⁻¹ a) with
    | none => rfl
    | some v =>
      have h1 := hfix _ (FMap.mem_dom_of_eq_some hmb)
      rw [FinPerm.apply_inv_self] at h1
      rw [← h1, hma] at hmb
      cases hmb

omit [Infinite 𝔸] in
theorem proof_fta2_bd_fix_of {pre : List (𝔸 × 𝔸)} {a : 𝔸} {V : Finset 𝔸} (hw : ∀ b ∈ pre, b.1 ∈ V)
    (haV : a ∉ V) (h2 : ∀ b ∈ pre, b.2 ≠ a) : bdPerm pre a = a :=
  bdPerm_apply_of (fun b hb e => haV (e ▸ hw b hb)) h2

end

end SSA.V76b54c82.SC.Pool

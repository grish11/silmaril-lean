module

public import Silmaril.SSA.ContextsComparison.Defs

/-! # The two resource splits in the context counterexample -/

public section

namespace SSA.ContextsComparison.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg (Tok ℤ T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ T.Fml)).toSepAlg
local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg
local instance : SepAlg (LPart ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (LPart ℤ (Heap ℤ) T.Fml)).toSepAlg

theorem typed : CCtxDer (specs ℤ) (eff ℤ) (ax ℤ) (fun _ => True) (L Δ) pre
    (.reg (L Γ) context initial) := by
  apply CCtxDer.inhale
  apply CCtxDer.conseq (CCtxDer.narrowReg (CCtxDer.frameReg .hole .top)
    (SubD.arr (fun _ _ _ => trivial) (Fx.le_refl _)))
  rintro γ q ⟨x, y, ⟨hx | hx, ht, ho⟩, hy, hj⟩
  · exact ⟨x, y, .inl ⟨hx, ht, ho⟩, trivial, hj⟩
  · exact ⟨q, emp, .inr ⟨x, y, ⟨hx, ht, ho⟩, hy, hj⟩, trivial, join_emp _⟩

theorem typed_repeat : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.reg .part (L Δ) repeatForever pre Fx.one) := by
  have h : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.lab .part (L Δ) (.fix .stoup (.snd .stoup)) (L Δ)) :=
    .fix (.stoup .part) (.snd .part (.stoup .part))
  exact .conseq .part (.app .part h .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem den_repeat (γ : (model ℤ).env Δ) : repeatForever.den γ = ⊥ := by
  let c : Unit → T.Tr (Unit ⊕ Unit) := fun x => Tree.ret (.inr x)
  change Tree.bind (Tree.dagger c ()) Tree.ret = ⊥
  rw [Tree.bind_ret, Tree.dagger_silent (next := id) (fun _ => rfl)]

abbrev H (n : ℕ) := Heap.single (1 : ℤ) (.num n)
abbrev part (n : ℕ) : Part ℤ (Heap ℤ) T.Fml := (H n, emp)
abbrev fam := ((cell 0).or (cell 1)).fam arg
abbrev op := inhaleA .unit fam
abbrev act : (thrSigF ℤ T.Fml (model ℤ).sig).Act := ⟨.inl op.kind, op.arg⟩

theorem den (r : CTm T Δ (.arr .unit) .reg) :
    (context.plug r).den arg = Tree.node act (fun u => r.den (arg, u)) := by
  change Tree.bind (Tree.thrF (Tree.op op)) _ = _
  erw [Tree.op, Tree.thrF_node, Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind]
  rfl

private theorem mem_cell (γ : (model ℤ).env Δ) (n : ℕ) (w : Heap ℤ) :
    w ∈ (cell n).sat γ ↔ w = Heap.single γ.1.2 (.num n) := by
  rw [cell, mem_pt, val_var_s, Std.val_var_z, val_numT]

private theorem mem_fam (w : Heap ℤ) : w ∈ fam.sat () ↔ w = H 0 ∨ w = H 1 := by
  exact or_congr (mem_cell (arg, ()) 0 w) (mem_cell (arg, ()) 1 w)

/-- A permutation fixing the family fixes its sole address. -/
private theorem support (n : ℕ) : supp (𝔸 := ℤ) (H n) ⊆ supp fam :=
  supp_subset fun π hπ => by
    have e : π • fam = fam := smul_eq_of_fixes_supp hπ
    have hm : π • H 0 ∈ fam.sat () := by
      rw [← e, Fam.smul_sat]
      exact Set.smul_mem_smul_set (mem_fam _ |>.mpr (.inl rfl))
    have hl : π (1 : ℤ) = 1 := by
      rw [mem_fam, Heap.smul_single] at hm
      rcases hm with h | h <;> exact (single_inj h).1
    rw [Heap.smul_single, hl]
    rfl

theorem step (n : ℕ) (hn : n = 0 ∨ n = 1) :
    (model ℤ).Mt.ActStep op emp ∅ () (H n) := by
  have hs : supp (𝔸 := ℤ) ((), H n) \ supp fam = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_punit, Finset.empty_union]
    exact support n
  have hm := (mem_fam (H n)).mpr (hn.imp (congrArg H) (congrArg H))
  refine ⟨_, Machine.withGhostT_step_inhale _ _, ⟨(), _, _, hm, join_comm (join_emp _), ?_, ?_⟩,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  · rw [hs]; exact Finset.disjoint_empty_left _
  · rw [hs]; rfl

private theorem contents {l : ℤ} {n m : ℕ} {u : Part ℤ (Heap ℤ) T.Fml}
    (hu : u = emp ∨ u = part n) (hv : u.1.val l = some (.num m)) : m = n := by
  rcases hu with rfl | rfl
  · cases hv
  · by_cases e : l = 1
    · subst l
      exact Val.num.inj (Option.some.inj (hv.symm.trans (single_val_self _ _)))
    · change (if l = 1 then some (Val.num n) else none) = some (Val.num m) at hv
      simp [e] at hv

/-- Includes calls at other arguments and on arbitrary subparts. -/
theorem token {n : ℕ} {u x y : Part ℤ (Heap ℤ) T.Fml} {γ : (model ℤ).env Δ} {o : Obs}
    (hu : u = emp ∨ u = part n) (hj : Join x y u) (hm : (x, o) ∈ pre.sat γ) :
    (n = 0 ∧ o = Obs.none) ∨ (n = 1 ∧ o = Obs.obs ⊤ ∅) := by
  rcases hm with ⟨hw, _, ho⟩ | ⟨r, f, ⟨hw, _, ho⟩, hf, hrf⟩
  · have e := (mem_cell γ 0 _).mp hw
    have hv := Heap.join_val hj.1 (e.symm ▸ single_val_self _ _)
    exact .inl ⟨(contents hu hv).symm, ho⟩
  · have e := (mem_cell γ 1 _).mp hw
    have hv := Heap.join_val hj.1 (Heap.join_val hrf.1.1 (e.symm ▸ single_val_self _ _))
    exact .inr ⟨(contents hu hv).symm, (join_func hrf.2 (ho.symm ▸ Obs.join_none_left _)).trans hf.2⟩

end

end SSA.ContextsComparison.Proofs

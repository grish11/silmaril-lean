module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Support

/-!
# Support of standard action postconditions

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

namespace Mask

variable {Δ : Ctx Std.sig} {A B : Std.sig.Ty} (g : Mask 𝔸 Γ Δ)

/-- The original standard allocation postcondition contains just the supplied value. -/
private theorem safe_single (D : Finset 𝔸) {l : 𝔸} {v : Val 𝔸} (hl : Safe D l) (hv : Safe D v) :
    Safe D (Heap.single l v) := by
  unfold Safe at *
  rw [Heap.supp_single, ← Finset.singleton_union, ← supp_name l, Finset.disjoint_union_left]
  exact ⟨hl, hv⟩

private theorem safe_unit (D : Finset 𝔸) (u : (Std.model 𝔸).ty .unit) : Safe D u :=
  (Finset.disjoint_empty_left D).mono_left (supp_subset (fun _ _ => Subsingleton.elim _ _))

private theorem safe_post (D : Finset 𝔸) (f : Std.SEOp)
    (v : (Std.model 𝔸).ty (Std.sig.esrc f)) (e : (Std.model 𝔸).ty ((Std.specs 𝔸).sp f).G)
    (x : (Std.model 𝔸).ty (Std.sig.etrg f)) {p : Heap 𝔸}
    (hv : Safe D v) (he : Safe D e) (hf : f = .alloc → Safe D x)
    (h : p ∈ ((Std.specs 𝔸).sp f).post v e x) : Safe D x ∧ Safe D p := by
  cases f with
  | read =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨he, safe_single D hv he⟩
  | write =>
    obtain rfl := h
    have hs : Safe D v.1 ∧ Safe D v.2 := by
      unfold Safe at *
      rw [← Finset.disjoint_union_left, ← supp_prod]
      exact hv
    exact ⟨safe_unit D x, safe_single D hs.1 hs.2⟩
  | alloc =>
    obtain rfl := h
    exact ⟨hf rfl, safe_single D (hf rfl) hv⟩
  | free =>
    obtain rfl := h
    exact ⟨safe_unit D x, by rw [Safe, NomSepAlg.supp_emp]; exact Finset.disjoint_empty_left _⟩
  | ch =>
    obtain rfl := h
    exact ⟨(Finset.disjoint_empty_left D).mono_left (supp_subset (by intro π _; cases x <;> rfl)),
      by rw [Safe, NomSepAlg.supp_emp]; exact Finset.disjoint_empty_left _⟩

section Action
variable {f : Std.SEOp} (v : Tm Std.sig .pure Γ (Std.sig.esrc f))
  (e : Tm Std.sig .pure Γ ((Std.specs 𝔸).sp f).G) (F : Assn (Std.model 𝔸) Γ)

private theorem pre_action :
    (g.pre ((((Std.specs 𝔸).sp f).preAt v e).star F)).Entails
      ((((Std.specs 𝔸).sp f).preAt (v.subst g.σ) (e.subst g.σ)).star (g.pre F)) := by
  rw [pre_star]
  rintro δ w ⟨p, q, hp, hq, hj⟩
  refine ⟨p, q, ?_, hq, hj⟩
  simp only [Spec.preAt, Model.val_subst]
  exact hp.1

private theorem post_action (δ : (Std.model 𝔸).env Δ) (a : (Std.model 𝔸).ty (Std.sig.etrg f))
    {w : Heap 𝔸} (hf : f = .alloc → Disjoint (supp (𝔸 := 𝔸) a) (supp δ))
    (h : w ∈ ((((Std.specs 𝔸).sp f).postAt (v.subst g.σ) (e.subst g.σ)).star (g.pre F).wk).sat (δ, a)) :
    w ∈ (g.lift.pre ((((Std.specs 𝔸).sp f).postAt v e).star F.wk)).sat (δ, a) := by
  obtain ⟨p, q, hp, ⟨hq, he, ht⟩, hj⟩ := h
  simp only [Spec.postAt, Model.val_subst] at hp
  obtain ⟨ha, hs⟩ := safe_post (g.names δ) f _ _ a (safe_val _ _ v he) (safe_val _ _ e he)
    (fun h => (hf h).mono_right (g.sub δ)) hp
  exact (g.pre_pair _ _ _ _).mpr ⟨⟨p, q, hp, hq, hj⟩, he, ha, (safe_join _ hj).mpr ⟨hs, ht⟩⟩

variable {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {r : RTm (Std.model 𝔸) (Std.sig.etrg f :: Γ) l .reg} {ε : Fx} {m : Mode}

/-- Use the fresh rule for allocation even when the source used the ordinary rule. -/
theorem action
    (hr : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lift.lab L.wk)
      (r.subst g.σ.lift) (g.lift.pre ((((Std.specs 𝔸).sp f).postAt v e).star F.wk)) ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lab L)
      ((RTm.op f v r).subst g.σ) (g.pre ((((Std.specs 𝔸).sp f).preAt v e).star F)) ((Std.actFx f).both ε)) := by
  refine .conseq ?_ (g.pre_action v e F)
  have h := Der.narrowReg hr (g.under L)
  by_cases ha : f = .alloc
  · refine .opFresh (𝓔 := HeapTypicality.effects 𝔸) (ε := ε) (v.subst g.σ) (e.subst g.σ) ha (.conseq h ?_)
    exact fun ⟨δ, a⟩ _ hw => g.post_action v e F δ a (fun _ => hw.2) hw.1
  · refine .op (𝓔 := HeapTypicality.effects 𝔸) (ε := ε) (v.subst g.σ) (e.subst g.σ) (.conseq h ?_)
    exact fun ⟨δ, a⟩ _ hw => g.post_action v e F δ a (fun h => (ha h).elim) hw

theorem fresh_action (hf : (Std.specs 𝔸).fresh f)
    (hr : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lift.lab L.wk)
      (r.subst g.σ.lift) (g.lift.pre (((((Std.specs 𝔸).sp f).postAt v e).star F.wk).and .fresh)) ε)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m (g.lab L)
      ((RTm.op f v r).subst g.σ) (g.pre ((((Std.specs 𝔸).sp f).preAt v e).star F)) ((Std.actFx f).both ε)) := by
  refine .conseq ?_ (g.pre_action v e F)
  refine .opFresh (𝓔 := HeapTypicality.effects 𝔸) (ε := ε) (v.subst g.σ) (e.subst g.σ) hf
    (.conseq (.narrowReg hr (g.under L)) ?_)
  rintro ⟨δ, a⟩ w ⟨hw, ha⟩
  have h := g.post_action v e F δ a (fun _ => ha) hw
  exact ⟨⟨h.1, Assn.fresh_substS g.σ _ ha⟩, h.2⟩

end Action
end Mask
end SSA.BaseStructure.Standard.Proofs

module

public import Silmaril.SSA.AllocationFreshness.Support.Thms
public import Silmaril.SSA.AllocationFreshness.Step.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

variable {L K : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {t u : RTm (model N) Γ l .reg}

private theorem bare_ret {γ : (model N).env Γ} {w : Heap N} {x : (model N).lab l}
    (ht : TypReg L t P) (hw : w ∈ P.sat γ) (he : t.den γ = Tree.ret x) : w ∈ L.at γ x := by
  have h := ht γ
  rw [he] at h
  obtain ⟨q, hj, hq⟩ := h.exits (L.supports_post γ) hw (join_emp w) (.ret _ _)
    (Finset.disjoint_empty_left _)
  rw [join_func hj (join_emp q)]
  exact hq

private theorem alloc_bound (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) l .reg)
    (s : Spec (model N) SEOp.alloc) (hs : s = allocSpec) (e : Tm sig .pure Γ s.G) (F : Assn (model N) Γ)
    (ht : TypReg L.wk r (((s.postAt v e).star F.wk).and Assn.fresh)) :
    Bounded L (.op SEOp.alloc v r) ((s.preAt v e).star F) := by
  subst s
  intro v' r' eq a ha
  cases eq
  obtain ⟨k, hk⟩ := context_bound (N := N) Γ
  refine ⟨k, ?_⟩
  rintro γ w ⟨_, g, rfl, hg, hj⟩
  have hw : w ∈ F.sat γ := by rwa [join_func (join_comm hj) (join_emp g)]
  refine ⟨supp γ, hk γ, fun x hx hx' => ?_⟩
  have hf : Disjoint (supp (𝔸 := N) x) (supp γ) := by
    rw [supp_name, Finset.disjoint_singleton_left]
    exact hx'
  have hh := bare_ret (t := r) (γ := (γ, x)) (w := w.set x ((model N).val v γ)) ht
    ⟨⟨_, w, rfl, hw, join_comm (Heap.join_single hx _)⟩, hf⟩ (ha γ x)
  rwa [LTyR.at_wk] at hh

/-- Even the stronger fresh action premise has the exception bound for
a standard allocation. Other action heads impose no condition. -/
theorem Proofs.action {sg : Specs (model N)} (hs : sg.sp .alloc = allocSpec) {f : SEOp}
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (sg.sp f).G)
    (r : RTm (model N) (sig.etrg f :: Γ) l .reg) (F : Assn (model N) Γ)
    (ht : TypReg L.wk r ((((sg.sp f).postAt v e).star F.wk).and Assn.fresh)) :
    Bounded L (.op f v r) (((sg.sp f).preAt v e).star F) := by
  cases f with
  | alloc => exact alloc_bound v r _ hs e F ht
  | read | write | free | ch => intro a b h; cases h

/-- A read-only invariant rule cannot bypass the bound. A leading
allocation followed by a return would grow every admissible heap. -/
theorem Proofs.read_only {m : Mode} {ε : Fx} (ht : ValidReg m L t P ε) (hr : ε.ro)
    (F' F : Assn (model N) Γ) (δ : Fx) :
    Bounded (((L.and F').star F).seq δ) t ((P.and F').star F) := by
  rintro v r rfl a ha
  refine ⟨0, ?_⟩
  rintro γ w ⟨p, g, ⟨hp, _⟩, _, hj⟩
  have h := ((ht γ).2 .ro hr).1 p hp g w hj
  exact (alloc_not_ro v r γ w (fun x => ⟨_, ha γ x⟩) h).elim

end SSA.AllocationFreshness

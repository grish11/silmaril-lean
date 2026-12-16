module

public import Silmaril.SSA.HeapTypicality.Blocks.Thms

/-!
# Allocation and Neel Krishnaswami’s conjecture C2

New Silmaril definitions over *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA` for the attribution and source pin.
-/

@[expose] public section

namespace SSA.AllocationFreshness

open Nom Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize neg)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- A fresh cell holding zero. Return its address directly. -/
def direct : Reg sig Γ (.arr (.base .loc)) :=
  .op .alloc (.pop (S := sig) (.num 0) .unit) (.app .stoup (.var .z))

/-- Return through the real single-exit dispatcher. -/
def indirect : Reg sig Γ (.arr (.base .loc)) :=
  .slet (.lam (.app .stoup (.var .z))) direct

/-- The returned address cannot occur as a pointer value in any owned cell.
This is the complement of `∃ y, y ↦ ptr(x) * ⊤`. -/
noncomputable def unreferenced : Assn (model N) (.base .loc :: Γ) :=
  neg (((pt (.var .z) (.pop (S := sig) .ptr (.var (.s .z)))).star .top).ex)

/-- Bound the number of unallocated addresses excluded by the exit contract.
The exceptional set may depend on the environment and the entire input heap. -/
def Exceptions (k : ℕ) (L : LTyR (model N) Γ l) (P : Assn (model N) Γ)
    (v : (model N).env Γ → Val N) (a : (model N).env Γ → N → (model N).lab l) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∃ D : Finset N, D.card ≤ k ∧
    ∀ x, x ∉ w.dom → x ∉ D → w.set x (v γ) ∈ L.at γ (a γ x)

/-- The exception bound for any region beginning with allocation and
continuing with an immediate return in the tree semantics. -/
def Bounded (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) : Prop :=
  ∀ (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) l .reg),
    t = .op .alloc v r → ∀ a : (model N).env Γ → N → (model N).lab l,
      (∀ γ x, r.den (γ, x) = Tree.ret (a γ x)) → ∃ k, Exceptions k L P ((model N).val v) a

/-- Syntactic criterion for the allocation of a zero-valued cell. -/
def Uniform (P : Assn (model N) Γ) (U : Assn (model N) (.base .loc :: Γ)) : Prop :=
  ∃ k, Exceptions (N := N) (Γ := Γ) (l := .arr (.base .loc)) k (.arr _ U .one) P (fun _ => .num 0) (fun _ x => x)

/-- Semantic criterion. All addresses outside the support of the heap
and environment must meet the postcondition. -/
def EveryFresh (P : Assn (model N) Γ) (U : Assn (model N) (.base .loc :: Γ)) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ x : N, x ∉ supp w → x ∉ supp γ → w.set x (.num 0) ∈ U.sat (γ, x)

end SSA.AllocationFreshness

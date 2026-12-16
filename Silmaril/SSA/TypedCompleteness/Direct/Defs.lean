module

public import Silmaril.SSA.TypedCompleteness.Permissive.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Direct

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


/-- Typed C2 on direct single-exit blocks with unrestricted inputs
and the universal exit postcondition. -/
def BlockC2 (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ A d n e m} (P : Assn (model N) Γ) (r s : RTm (model N) Γ (.arr A) .reg),
    Block A d n r → Block A e m s →
    Der (specs N) (effects N) (.reg .part (.arr A .top .one) r P Fx.none) →
    Der (specs N) (effects N) (.reg .part (.arr A .top .one) s P Fx.none) →
    (∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) →
    Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P)

end SSA.TypedCompleteness.Direct

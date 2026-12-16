module

public import Silmaril.SSA.VectorTypicality.Selection.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Graph

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- A functional subrelation of the block's graph. Its existential
closure covers every relevant exit and entails the requested post. -/
theorem graph {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {k n d : ℕ}
    (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) (hb : Live k n r P) :
    ∃ Q : Post N Γ A, Q.Functional ∧ LocalPost n r P (Q.hidden k) ∧
      ∀ γ ys a u, u ∈ Q.sat γ ys a → Fresh k ys (supp γ) ∧ u ∈ U.sat (γ, a) ∧
        ∃ w ∈ P.sat γ, (model N).M.ExitsTo (r.den γ) w (Res.mk ys.toFinset (a, u)) :=
  Proofs.graph hr hp ok hb

end SSA.VectorTypicality

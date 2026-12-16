module

public import Silmaril.SSA.VectorTypicality.Normalize.Thms
public import Silmaril.SSA.HeapTypicality.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Complete

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Normalize both blocks to the same vector specification, with the
arity justified by the left-hand program alone. -/
theorem common_form {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' k : ℕ}
    (hr : Block A d n r) (hs : Block A d' n' s) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : Live k n r P)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) (φ : Fx) :
    ∃ Q : Post N Γ A, Q.Functional ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) s (spec k P Q) P) :=
  Proofs.common_form hr hs hp ok hb ha φ

/-- C2 on named, hence uniformly bounded, owned heaps. Only the left
post and equality of unframed outcomes are needed. No constraint on
the number of surviving names on either side. -/
theorem complete {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ} {φ : Fx}
    (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P) (ok : LocalPost n r P U)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.complete hr hs hp ok ha

variable {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ} {φ : Fx}

/-- Relative completeness in the standard model, with arbitrary semantic assertions. -/
theorem equation_iff (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P) :
    EqReg (.arr A U φ) r s P ↔ Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  ⟨fun h => complete hr hs hp ((local_iff_typ hr hp).mpr h.1.typ)
      (fun γ w hw => h.2.2 γ w hw _ _ (join_emp w)), fun h => sound h⟩

/-- On the fragment covered by the one-name theorem, the two calculi
prove precisely the same equations. -/
theorem conservative (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P)
    (hb : OneLive n r P) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) ↔
      Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  (equation_iff hr hs hp).symm.trans (HeapTypicality.equation_iff hr hs hp hb)

open Silmaril.SSA.AssertionCompleteness in
/-- One certificate works in the entire fixed-points-to implementation class. -/
theorem uniform_blocks {t u : Reg sig Γ (.arr A)}
    (ht : Block A d n (realize (model N) t)) (hu : Block A d' n' (realize (model N) u)) (hp : Named P) :
    (∀ J, (language N).Valid J (.arr A U φ) t u P) ↔
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) (realize (model N) t) (realize (model N) u) P) :=
  ⟨fun h => (equation_iff ht hu hp).mp (h (distinguished N)),
    fun h => typical (.arr A U φ) t u P ((equation_iff ht hu hp).mpr h)⟩

end SSA.VectorTypicality

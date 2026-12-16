module

public import Silmaril.SSA.VectorTypicality.Rules.Thms
public import Silmaril.SSA.VectorTypicality.Graph.Thms
import Silmaril.Proofs.SSA.VectorTypicality.Normalize

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Normalize to a client-supplied post using only the original typing
and entailment obligations. -/
theorem normalize_to {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {Q : Post N Γ A} {d n k : ℕ}
    (hr : Block A d n r) (hp : Exact P) (hq : Q.Functional) (hv : LocalPost n r P (Q.hidden k))
    (hu : (Q.hidden k).Entails U) (φ : Fx) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) :=
  Proofs.normalize_to hr hp hq hv hu φ

/-- Exactly k binders, including irrelevant padding if needed. -/
theorem normalize {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {d n k : ℕ}
    (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : Live k n r P) (φ : Fx) :
    ∃ Q : Post N Γ A, Q.Functional ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) :=
  Proofs.normalize hr hp ok hb φ

variable {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)} {d n k : ℕ} {φ : Fx}
  {r : RTm (model N) Γ (.arr A) .reg}

/-- The per-path allocation budget always suffices. -/
theorem live_of_le (h : n ≤ k) : Live k n r P :=
  fun _ _ _ _ _ _ _ _ hc => (Finset.card_le_card Finset.inter_subset_left).trans (hc.trans h)

/-- The live-name bound is sharp for functional vector specifications. -/
theorem normalizable_iff (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) :
    (∃ Q : Post N Γ A, Q.Functional ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P)) ↔ Live k n r P :=
  ⟨fun ⟨_, hq, he⟩ _ _ hw _ _ _ hx _ _ => necessary hp hq (sound he).2.2 hw hx,
    fun hb => normalize hr hp ok hb φ⟩

end SSA.VectorTypicality

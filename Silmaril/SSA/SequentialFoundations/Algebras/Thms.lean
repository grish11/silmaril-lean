module

public import Silmaril.SSA.SequentialFoundations.Enrichment.Thms
public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Thms

/-!
# Free objects in the two components of the Set model

New packaging of Neel Krishnaswami's comparison maps in *ssa-v2*,
notes/proofs.md §§8.10 and 11.3. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory KleisliModel

universe u
variable (T : CategoryTheory.Monad (Type u)) (A Γ : Type u)

local notation "M" => KleisliModel.model T

/-- Coevaluation at the generator of the free algebra realizes the free
algebra on A. The negative component is a power of the terminal algebra. -/
noncomputable def copowerIso :
    (Context.mk ((M).cop A (M).I) : Context M Γ) ≅ ⟨(Alg.free T A, Alg.unit T)⟩ where
  hom := ↾fun _ => (copFree T A, Alg.cur fun _ : A => Alg.Hom.id (Alg.unit T))
  inv := ↾fun _ => (freeCop T A, Alg.bang (Alg.pow A (Alg.unit T)))
  hom_inv_id := TypeModel.hom_ext' fun _ =>
    Prod.ext (copFree_freeCop T A) (Alg.pow_ext fun _ => Alg.unit_ext _ _)
  inv_hom_id := TypeModel.hom_ext' fun _ => Prod.ext (freeCop_copFree T A) (Alg.unit_ext _ _)

/-- The second component is contravariant. The free-algebra maps change places. -/
noncomputable def powerIso :
    (Context.mk ((M).pow A (M).R) : Context M Γ) ≅ ⟨(Alg.unit T, Alg.free T A)⟩ where
  hom := ↾fun _ => (Alg.bang (Alg.pow A (Alg.unit T)), freeCop T A)
  inv := ↾fun _ => (Alg.cur fun _ : A => Alg.Hom.id (Alg.unit T), copFree T A)
  hom_inv_id := TypeModel.hom_ext' fun _ =>
    Prod.ext (Alg.pow_ext fun _ => Alg.unit_ext _ _) (copFree_freeCop T A)
  inv_hom_id := TypeModel.hom_ext' fun _ => Prod.ext (Alg.unit_ext _ _) (freeCop_copFree T A)

end SSA.SequentialFoundations

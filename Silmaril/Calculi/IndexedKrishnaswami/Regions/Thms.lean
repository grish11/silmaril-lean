module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Ambient
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Arrows
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Boundary
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Transport

/-!
# Isolated MLIR and SSA with observable model morphisms

The main comparison with the existing MLIR institution is
`SSA.Indexed.MLIR.Regions.Presentation.institutions`. The additional
comparison below also retains all maps commuting with observable data.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Observable

open Silmaril.MLIR.Institution (Assignment Model)
open CategoryTheory Silmaril.Logic.Institution

variable {S T : Vocabulary} {M N : Model S} (b : Presentation) {n m : Nat}
    {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

theorem encoded_iff (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) (l : Nat) (y : Assignment M.carrier Δ) :
    Silmaril.MLIRSSA.exits (standard M) (data ∘ Γ) (b.native (b.blocks u)) x l (encodeData M y) ↔
      l = 0 ∧ y = run M u x :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.encoded_iff b M u x l y

/-- The arrow condition is intrinsic to each target presentation.
No injectivity or surjectivity of the carrier maps is required. -/
theorem transports_iff (f : Maps M N) : Transports b f ↔ Commutes f :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.transports_iff b f

def nativeRoom (S : Vocabulary) : Room.{0,0,1} where
  Sen := b.Sentence S
  Mod := Cat.of (Packed S)
  Sat M e := (b.room S).Sat ⟨M⟩ e

noncomputable def comparison (S : Vocabulary) : institution.obj S ≅ nativeRoom b S :=
  Silmaril.SSA.IndexedProducts.roomIso (b.sentences S) (Iso.refl _) (b.satisfaction)

noncomputable def nativeInstitution : Vocabulary ⥤ Room.{0,0,1} where
  obj := nativeRoom b
  map {S T} f := (comparison b S).inv ≫ institution.map f ≫ (comparison b T).hom
  map_id _ := by simp
  map_comp _ _ := by simp [Category.assoc]

theorem native_reduct (k : S ⟶ T) : ((nativeInstitution b).map k).mod = reduct k := rfl

noncomputable def iso : institution ≅ nativeInstitution b :=
  NatIso.ofComponents (comparison b) (fun f => by
    change _ ≫ _ = _ ≫ (comparison b _).inv ≫ _ ≫ _
    exact ((comparison b _).hom_inv_id_assoc _).symm)

noncomputable def institutions :
    (show CoIns from ⟨_, institution⟩) ≅ (show CoIns from ⟨_, nativeInstitution b⟩) :=
  Silmaril.SSA.IndexedProducts.coInsIso (iso b)

end SSA.Indexed.MLIR.Regions.Observable

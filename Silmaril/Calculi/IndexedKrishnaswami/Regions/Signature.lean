module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Standard

/-! # Lifting dialect maps to the pure first-order signature -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution CategoryTheory

variable {S T : Vocabulary} {a : OpArity true}

def Wire.map (f : S ⟶ T) (w : Wire S) : Wire T :=
  ⟨w.arity, f.sort ∘ w.param, f.sort w.result⟩

theorem map_slot (f : S ⟶ T) (p : Prof S a) {u : S.Ty → Wire S} {v : T.Ty → Wire T}
    (h : Wire.map f ∘ u = v ∘ f.sort) (k : Key a) :
    Wire.map f (slot p u k) = slot (p.map f.sort) v k := by
  cases k with
  | inl i => exact congrFun h _
  | inr x => rfl

def rename (f : S ⟶ T) : target S ⟶ target T where
  sort := Wire.map f
  symbol
    | .proj Γ i => Prim.proj (f.sort ∘ Γ) i
    | .call (p := p) o h => Prim.call (f.symbol o)
        (funext fun k => (congrArg (Wire.map f) (congrFun h k)).trans (map_slot f p rfl _))
    | .lift Γ (p := p) o h => Prim.lift (f.sort ∘ Γ) (f.symbol o)
        (funext fun k => (congrArg (Wire.map f) (congrFun h k)).trans (map_slot f p rfl _))

/-- All typed sort and symbol maps are admitted, including non-injective ones. -/
def signatures : Vocabulary ⥤ Silmaril.MLIR.Institution.Signature false where
  obj := target
  map := rename
  map_id _ := by
    unfold rename
    congr 1
    funext a p o; cases o <;> rfl
  map_comp _ _ := by
    unfold rename
    congr 1
    funext a p o; cases o <;> rfl

/-- Extending a reduct agrees exactly with restricting the extended
interpretation, including its full function carriers. -/
theorem standard_reduct (f : S ⟶ T) (M : Model T) :
    standard (M.reduct f) = (standard M).reduct (rename f) := by
  unfold standard Model.reduct
  congr 1
  funext a p o; cases o <;> rfl

end SSA.Indexed.MLIR.Regions

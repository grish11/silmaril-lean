module

public import Silmaril.SSA.HeapSlice.Currying
public import Silmaril.SSA.HigherEEC.AlgebraSums

/-! # Small products and coproducts in nominal families over a footprint -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA.Nom
open HeapSlice (Family Hom)

variable {A W J : Type} [Nominal A W] (X : J → Family A W)

/-- A common footprint even for an empty product. -/
structure Tuple where
  fp : W
  get : ∀ i, X i
  agrees (i) : (X i).fp (get i) = fp

namespace Tuple

theorem ext {p q : Tuple X} (h : p.fp = q.fp) (e : ∀ i, p.get i = q.get i) : p = q := by
  cases p; cases q; cases h; cases funext e; rfl

instance : MulAction (FinPerm A) (Tuple X) where
  smul π p := ⟨π • p.fp, fun i => π • p.get i, fun i => by rw [HeapSlice.Family.fp_smul, p.agrees]⟩
  one_smul p := ext X (one_smul _ _) (fun _ => one_smul _ _)
  mul_smul π σ p := ext X (mul_smul _ _ _) (fun _ => mul_smul _ _ _)

end Tuple

/-- Require one support for the whole tuple. Separate finite supports for
each entry would not suffice for an infinite product. -/
def Supported := {p : Tuple X // ∃ s : Finset A, Supports (s : Set A) p}

instance : Nominal A (Supported X) where
  smul π p := ⟨π • p.val, by
    classical
    obtain ⟨s, h⟩ := p.property
    exact ⟨s.image π, by simpa using h.smul π⟩⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  exists_supports p := by
    obtain ⟨s, hs⟩ := p.property
    exact ⟨s, fun π h => Subtype.ext (hs π h)⟩

@[implicit_reducible] def tuples : Family A W where
  carrier := Supported X
  fp p := p.val.fp
  fp_smul _ _ := rfl

def project (i : J) : Hom (tuples X) (X i) :=
  ⟨fun t => t.val.get i, fun _ _ => rfl, fun t => t.val.agrees i⟩

variable {Y : Family A W}

def entries (f : ∀ i, Hom Y (X i)) (y : Y) : Tuple X :=
  ⟨Y.fp y, fun i => f i y, fun i => (f i).map_fp y⟩

theorem entries_smul (f : ∀ i, Hom Y (X i)) (π : FinPerm A) (y : Y) :
    entries X f (π • y) = π • entries X f y :=
  Tuple.ext X (Y.fp_smul π y) (fun i => (f i).map_smul π y)

def tupleMap (f : ∀ i, Hom Y (X i)) : Hom Y (tuples X) where
  toFun y := ⟨entries X f y, by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) y
    exact ⟨s, fun π h => by rw [← entries_smul, hs π h]⟩⟩
  map_smul π y := Subtype.ext (entries_smul X f π y)
  map_fp _ := rfl

def tupleLimit : IsLimit (Fan.mk (tuples X) (project X)) :=
  Fan.IsLimit.mk _ (fun s => tupleMap X s.proj) (fun _ _ => rfl)
    (fun _ m h => Hom.ext fun x => Subtype.ext (Tuple.ext X (Hom.map_fp m x)
      (fun i => congrArg (fun f : Hom _ (X i) => f x) (h i))))

theorem familyProducts : HasProducts.{0} (Family A W) :=
  hasProducts_of_limit_fans (fun X => Fan.mk (tuples X) (project X)) tupleLimit

/-- Labels in the external indexing set are unchanged by renaming. -/
structure Tagged where
  idx : J
  val : X idx

instance : Nominal A (Tagged X) where
  smul π t := ⟨t.idx, π • t.val⟩
  one_smul t := congrArg (Tagged.mk t.idx) (one_smul _ _)
  mul_smul π σ t := congrArg (Tagged.mk t.idx) (mul_smul π σ _)
  exists_supports t := by
    obtain ⟨s, h⟩ := Nominal.exists_supports (𝔸 := A) t.val
    exact ⟨s, fun π e => congrArg (Tagged.mk t.idx) (h π e)⟩

@[implicit_reducible] def tags : Family A W where
  carrier := Tagged X
  fp t := (X t.idx).fp t.val
  fp_smul π t := (X t.idx).fp_smul π t.val

def tag (i : J) : Hom (X i) (tags X) :=
  ⟨Tagged.mk i, fun _ _ => rfl, fun _ => rfl⟩

def select (f : ∀ i, Hom (X i) Y) : Hom (tags X) Y :=
  ⟨fun t => f t.idx t.val, fun π t => (f t.idx).map_smul π t.val, fun t => (f t.idx).map_fp t.val⟩

def tagColimit : IsColimit (Cofan.mk (tags X) (tag X)) :=
  Cofan.IsColimit.mk _ (fun s => select X s.inj) (fun _ _ => rfl)
    (fun _ _ h => Hom.ext fun t => congrArg (fun f : Hom (X t.idx) _ => f t.val) (h t.idx))

theorem familySums : HasCoproducts.{0} (Family A W) :=
  hasCoproducts_of_colimit_cofans (fun X => Cofan.mk (tags X) (tag X)) tagColimit

end Silmaril.SSA.HigherEEC.Structural

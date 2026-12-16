module

public import Silmaril.SSA.NominalResumptions.Nodes
public import Silmaril.Semantics.Calco2019.Maybe.Hyperextensive.Iteration.Thms

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open Calco2019
variable {A : Type} [DecidableEq A]

/-- Nominal binary sums with literal disjoint-union carriers. -/
@[implicit_reducible] def sum (X Y : NomSet A) : NomSet A := nominalSet A (X.carrier ⊕ Y.carrier)

def left {X Y : NomSet A} : X ⟶ sum X Y := ⟨Sum.inl, fun _ _ => rfl, fun _ => rfl⟩
def right {X Y : NomSet A} : Y ⟶ sum X Y := ⟨Sum.inr, fun _ _ => rfl, fun _ => rfl⟩

def split {X Y Z : NomSet A} (f : X ⟶ Z) (g : Y ⟶ Z) : sum X Y ⟶ Z where
  toFun := Sum.elim f g
  map_smul π z := by cases z <;> first | exact Hom.map_smul f π _ | exact Hom.map_smul g π _
  map_fp _ := rfl

@[implicit_reducible] def sums (A : Type) [DecidableEq A] : Coproducts (NomSet A) where
  sum := sum
  inl := left
  inr := right
  isColimit _ _ := BinaryCofan.IsColimit.mk _ split (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ h k => Hom.ext (fun z => match z with
      | .inl a => HeapSlice.congr_apply h a
      | .inr b => HeapSlice.congr_apply k b))

@[implicit_reducible] def one (A : Type) := nominalSet A Unit

def terminalOne (A : Type) : IsTerminal (one A) :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => (), fun _ _ => rfl, fun _ => rfl⟩)
    (fun _ _ => Hom.ext fun _ => rfl)

def initialOfEmpty {X : NomSet A} (h : X → False) : IsInitial X :=
  IsInitial.ofUniqueHom (fun _ => ⟨fun x => (h x).elim, fun _ x => (h x).elim, fun _ => rfl⟩)
    (fun _ _ => Hom.ext fun x => (h x).elim)

def initialEmpty (A : Type) : IsInitial (empty A) := initialOfEmpty Empty.elim

end Silmaril.SSA.NominalResumptions

module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Validation

/-!
# Model morphisms on the observable data sorts

The existing isolated institution is discrete. This extension admits
sortwise functions commuting with every definable block. It does not
require a covariant action on arbitrary function spaces.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Observable

open Silmaril.MLIR.Institution (Model Assignment Equation)
open Silmaril.MLIRSSA (exits)
open CategoryTheory Silmaril.Logic.Institution

variable {S T : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    {M N P : Model S}

abbrev Maps (M N : Model S) := ∀ s, M.carrier s → N.carrier s

def push (f : Maps M N) (x : Assignment M.carrier Γ) : Assignment N.carrier Γ :=
  fun i => f (Γ i) (x i)

def run (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ) (x : Assignment M.carrier Γ) :
    Assignment M.carrier Δ := fun i => (u i).denote M x

def Commutes (f : Maps M N) : Prop :=
  ∀ {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    (u : Silmaril.MLIR.Institution.Block S Γ Δ) (x : Assignment M.carrier Γ),
    push f (run M u x) = run N u (push f x)

/-- Forward transport of every native finite exit on typed data packets. -/
def Transports (b : Presentation) (f : Maps M N) : Prop :=
  ∀ {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} (u : b.Normal S Γ Δ)
    (x : Assignment M.carrier Γ) (l : Nat) (y : Assignment M.carrier Δ),
    exits (standard M) (data ∘ Γ) (b.native u) x l (encodeData M y) →
    exits (standard N) (data ∘ Γ) (b.native u) (push f x) l (encodeData N (push f y))

structure Hom (M N : Model S) where
  map : Maps M N
  natural : Commutes map

def Hom.id (M : Model S) : Hom M M := ⟨fun _ x => x, fun _ _ => rfl⟩

def Hom.comp (f : Hom M N) (g : Hom N P) : Hom M P :=
  ⟨fun s => g.map s ∘ f.map s, fun u x =>
    (congrArg (push g.map) (f.natural u x)).trans (g.natural u (push f.map x))⟩

theorem run_map (k : S ⟶ T) (M : Model T) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment (M.reduct k).carrier Γ) :
    run M (Γ := k.sort ∘ Γ) (Δ := k.sort ∘ Δ) (fun i => (u i).map k) x = run (M.reduct k) u x :=
  funext fun i => (u i).denote_map k M x

def Hom.reduct (k : S ⟶ T) {M N : Model T} (f : Hom M N) : Hom (M.reduct k) (N.reduct k) where
  map s := f.map (k.sort s)
  natural {_ _ Γ Δ} u x :=
    (congrArg (push f.map (Γ := k.sort ∘ Δ)) (run_map k M u x).symm).trans
      ((f.natural (Γ := k.sort ∘ Γ) (Δ := k.sort ∘ Δ) (fun i => (u i).map k) x).trans (run_map k N u _))

/-- Both presentations can use this category since packing and unpacking
are mutually inverse on all interpretations. -/
instance (S : Vocabulary) : Category (Packed S) where
  Hom M N := Hom M.unpack N.unpack
  id M := Hom.id M.unpack
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def reduct (k : S ⟶ T) : Packed T ⥤ Packed S where
  obj := Packed.reduct k
  map := Hom.reduct k
  map_id _ := rfl
  map_comp _ _ := rfl

def room (S : Vocabulary) : Room.{0,0,1} where
  Sen := Equation S
  Mod := Cat.of (Packed S)
  Sat M := Equation.Holds M.unpack

def institution : Vocabulary ⥤ Room.{0,0,1} where
  obj := room
  map k := ⟨Equation.map k, reduct k, fun M => Silmaril.MLIR.Institution.satisfaction k M.unpack⟩
  map_id _ := Room.hom_ext (funext Equation.map_id) rfl
  map_comp _ _ := Room.hom_ext (funext (Equation.map_comp _ _)) rfl

end SSA.Indexed.MLIR.Regions.Observable

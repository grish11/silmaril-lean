module

public import Silmaril.SSA.InstitutionAtlas.Effects

/-!
# Independent primitive interpretations in EEC†

Even over one powerset monad, the equation identifying two primitive
calls can hold on just one side of Neel Krishnaswami's EEC† model.
-/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.InstitutionAtlas.Independent

open _root_.SSA CalculusInstitution
open scoped Silmaril.SSA.LabelSyntax

/-! ## Vary the label interpretation -/

section

universe u
variable {S : Sig} (T : StrongElgotMonad (Type u)) (I : Interp S T.toIndexedElgotFreyd)
    (ops : (f : S.EOp) → T.toIndexedElgotFreyd.Hom (I.ty (S.esrc f)) (I.ty (S.etrg f)))

/-- Keep the direct side of the common expansion, changing just the
interpretation of effectful instructions supplied to the label side. -/
def independent : EEC.Interp S (KleisliModel.elgotModel T) :=
  { Enriched.expand T I with eopL := (Enriched.expand T { I with eop := ops }).eopL }

private theorem keep_direct {M : ElgotModel (Type u)} (J : EEC.Interp S M)
    (l : (f : S.EOp) → M.KL.Hom (J.vt (EEC.ofTy (S.esrc f))) (J.vt (EEC.ofTy (S.etrg f)))) :
    { J with eopL := l }.toD = J.toD := rfl

private theorem keep_label {M : ElgotModel (Type u)} (J : EEC.Interp S M)
    (a : (f : S.EOp) → M.KD.Hom (J.vt (EEC.ofTy (S.esrc f))) (J.vt (EEC.ofTy (S.etrg f)))) :
    { J with eopD := a }.toL = J.toL := rfl

private theorem toD : (independent T I ops).toD = (Enriched.expand T I).toD :=
  keep_direct (Enriched.expand T I) (Enriched.expand T { I with eop := ops }).eopL

private theorem toL : (independent T I ops).toL = (Enriched.expand T { I with eop := ops }).toL :=
  keep_label (Enriched.expand T { I with eop := ops }) (Enriched.expand T I).eopD

def split : (Enriched.monadicCmp.{u}.room S).Mod := ⟨⟨⟨T⟩, independent T I ops⟩⟩

theorem direct_view (ε : Eff) :
    ((Enriched.setDirect ε).ρ.app S).mod.obj (split T I ops) = ⟨⟨⟨T⟩, I⟩⟩ := by
  refine congrArg (fun J => CategoryTheory.Discrete.mk (Sigma.mk (ULift.up T) J)) ?_
  exact (congrArg (fun J => J.map (KleisliModel.kdEquivElgot T)) (toD T I ops)).trans
    (Enriched.expand_direct T I)

theorem label_view (ε : Eff) :
    ((Effects.viaLabels ε).ρ.app S).mod.obj (split T I ops) = ⟨⟨⟨T⟩, { I with eop := ops }⟩⟩ := by
  refine congrArg (fun J => CategoryTheory.Discrete.mk (Sigma.mk (ULift.up T) J)) ?_
  exact (congrArg (fun J => J.map (KleisliModel.klEquivElgot T)) (toL T I ops)).trans
    (Enriched.expand_label T _)

end

/-! ## A separating equation -/

/-- Add a pair of effectful Boolean constants to the two pure ones. -/
abbrev sig : Sig :=
  { Examples.bits with EOp := Bool, esrc := fun _ => .unit, etrg := fun _ => .base () }

def call (b : Bool) : Tm sig .imp [] (.base ()) := iter% [] { eop(b, ()) }

def identify : Equation (direct .imp) sig :=
  ⟨([], .base ()), call true, call false⟩

/-- Keep the same base and pure primitives. Either honor the opcode
or return false for both calls. -/
def read (distinguish : Bool) : Interp sig TypeModel.rel.{0} where
  base _ := Bool
  pop := Examples.bitInterp.pop
  eop b := fun _ => ({distinguish && b} : Set Bool)

private theorem result (b op : Bool) :
    (read b).interp (call op) = (fun _ : PUnit => ({b && op} : Set Bool)) := by
  change (fun _ : PUnit => {x : Bool | ∃ y : PUnit, y ∈ ({.unit} : Set PUnit) ∧ x ∈ ({b && op} : Set Bool)}) = _
  simp

theorem identifies_iff (b : Bool) :
    (read b).interp identify.lhs = (read b).interp identify.rhs ↔ b = false := by
  change (read b).interp (call true) = (read b).interp (call false) ↔ _
  rw [result, result, Bool.and_true, Bool.and_false]
  exact ⟨fun h => Set.singleton_injective (congrFun h .unit), fun h => by subst b; rfl⟩

def model (d l : Bool) : (Enriched.monadicCmp.{0}.room sig).Mod :=
  split TypeModel.powerset ((read d).map TypeModel.relEquiv) ((read l).map TypeModel.relEquiv).eop

theorem direct_test (d l : Bool) :
    (Enriched.monadicCmp.room sig).Sat (model d l)
      (((Enriched.setDirect .imp).ρ.app sig).sen identify.native) ↔ d = false := by
  erw [(Enriched.setDirect .imp).satisfaction, model, direct_view]
  exact (Examples.powerset_iff (read d) _ _).trans (identifies_iff d)

theorem label_test (d l : Bool) :
    (Enriched.monadicCmp.room sig).Sat (model d l)
      (((Effects.viaLabels .imp).ρ.app sig).sen identify.native) ↔ l = false := by
  erw [(Effects.viaLabels .imp).satisfaction, model, label_view]
  exact (Examples.powerset_iff (read l) _ _).trans (identifies_iff l)

/-- Over this family even one equation detects whether the two
interpretations of effectful instructions agree. -/
theorem agree_iff (d l : Bool) :
    ((Enriched.monadicCmp.room sig).Sat (model d l)
        (((Enriched.setDirect .imp).ρ.app sig).sen identify.native) ↔
      (Enriched.monadicCmp.room sig).Sat (model d l)
        (((Effects.viaLabels .imp).ρ.app sig).sen identify.native)) ↔ d = l := by
  rw [direct_test, label_test]
  cases d <;> cases l <;> simp

end Silmaril.SSA.InstitutionAtlas.Independent

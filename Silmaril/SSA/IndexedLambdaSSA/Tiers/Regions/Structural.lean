module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Tree
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Tree

/-! # Equations of control trees with algebraically interpreted operands -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

open CategoryTheory Silmaril.Isotope Silmaril.Logic.Institution
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {i : Native.NativeIndex τ}

theorem observe_reduct (g : P ⟶ Q) (M : Model Q) (a : Binary P β L) :
    observe M (a.map g) = observe ((reduct g).obj M) a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Structural.observe_reduct g M a

theorem observe_hom {M N : Model P} (f : M ⟶ N) (a : Binary P β L) :
    (observe M a).map f.map = observe N a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Structural.observe_hom f a

theorem read_observe (a : Binary P β L) : read (observe (initial P) a) = a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Structural.read_observe a

def classic : ClassicInstitution (InstrSig τ ε) where
  Sen := sentences
  Mod := modelFunctor (Isotope.Institution.LetCase.inst (Ctx.nil : Ctx Empty τ))
  Sat _ M e := observe M e.2.1 = observe M e.2.2
  satisfaction g M e :=
    iff_of_eq (congrArg₂ Eq (observe_reduct g M e.2.1) (observe_reduct g M e.2.2))

def binary : InstrSig τ ε ⥤ Room := classic.toRoomFunctor

variable (p : Profile)

def indexed : InstrSig τ ε ⥤ Room := Institution.present binary (equations p)

def iso : indexed (τ := τ) (ε := ε) p ≅ binary := Institution.toBinary binary (equations p)

theorem map_equate (g : P ⟶ Q) (a b : Side p P i) :
    ((indexed p).map g).sen (equate a b) = equate (map g a) (map g b) :=
  (equations p Q).injective (Institution.map_expand binary (equations p) g _)

theorem model_reduct (g : P ⟶ Q) : ((indexed p).map g).mod = reduct g := rfl

theorem sat (M : Model P) (a b : Side p P i) :
    ((indexed p).obj P).Sat M (equate a b) ↔ observe M a.native = observe M b.native := Iff.rfl

/-- Structural validity is preserved by arbitrary operation-algebra homomorphisms. -/
theorem sat_hom {M N : Model P} (f : M ⟶ N) (a b : Side p P i)
    (h : ((indexed p).obj P).Sat M (equate a b)) :
    ((indexed p).obj P).Sat N (equate a b) :=
  (observe_hom f a.native).symm.trans
    ((congrArg (Tree.map f.map) ((sat p M a b).mp h)).trans (observe_hom f b.native))

/-- The syntax algebra separates the entire selected endpoints. -/
theorem sat_initial (a b : Side p P i) :
    ((indexed p).obj P).Sat (initial P) (equate a b) ↔ a.native = b.native :=
  (sat p _ a b).trans (Function.LeftInverse.injective read_observe).eq_iff

/-- This test concerns the written control tree. It does not execute a CFG. -/
theorem valid_iff (a b : Side p P i) :
    (∀ M, ((indexed p).obj P).Sat M (equate a b)) ↔
      (split p P i).classOf a = (split p P i).classOf b :=
  ⟨fun h => (Selected.class_eq_iff a b).mpr ((sat_initial p a b).mp (h _)),
    fun h M => (sat p M a b).mpr (congrArg (observe M) ((Selected.class_eq_iff a b).mp h))⟩

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

module

public import Silmaril.Logic.WhileInstitution.Defs
public import Silmaril.Semantics.While.Syntax.Thms

/-! # Signature-indexed WHILE programs

The two alphabet functors say how a signature map acts on command leaves and
guards. They can use different parts of the signature and need not send maps
to injections. Neither alphabet fixes an execution model.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution

open CategoryTheory Silmaril.Semantics.While.Syntax

universe u v a g o

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)

/-- Translate both alphabets throughout a sequential program. -/
def seqPrograms : Sign ⥤ Type (max a g) where
  obj S := Cmd (A.obj S) (G.obj S)
  map f := ↾(Cmd.map (A.map f) (G.map f))
  map_id S := by
    rw [A.map_id, G.map_id]
    exact ConcreteCategory.hom_ext _ _ Cmd.map_id
  map_comp f h := by
    rw [A.map_comp, G.map_comp]
    exact ConcreteCategory.hom_ext _ _ fun p =>
      (Cmd.map_comp (A.map f) (G.map f) (A.map h) (G.map h) p).symm

/-- Translate both alphabets, including under parallel composition. -/
def parPrograms : Sign ⥤ Type (max a g) where
  obj S := PCmd (A.obj S) (G.obj S)
  map f := ↾(PCmd.map (A.map f) (G.map f))
  map_id S := by
    rw [A.map_id, G.map_id]
    exact ConcreteCategory.hom_ext _ _ PCmd.map_id
  map_comp f h := by
    rw [A.map_comp, G.map_comp]
    exact ConcreteCategory.hom_ext _ _ fun p =>
      (PCmd.map_comp (A.map f) (G.map f) (A.map h) (G.map h) p).symm

/-- Include sequential trees without changing signatures or inserting a fork. -/
def includeSeq : seqPrograms A G ⟶ parPrograms A G where
  app _ := ↾Cmd.toPar
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (Cmd.toPar_map (A.map f) (G.map f))

/-- Equations and refinements between sequential programs with observations in `O`. -/
abbrev seqInst (O : Type o) := inst (seqPrograms A G) O

/-- Equations and refinements between parallel programs with observations in `O`. -/
abbrev parInst (O : Type o) := inst (parPrograms A G) O

/-- Include both sides of a comparison and restrict parallel models to sequential trees. -/
def includeSeqComorphism (O : Type o) :
    Silmaril.Inst.Comorphism (seqInst A G O) (parInst A G O) :=
  comorphism O (𝟭 Sign) (includeSeq A G ≫ (Functor.leftUnitor (parPrograms A G)).inv)

end Silmaril.Logic.WhileInstitution

module

public import Silmaril.Logic.WhileInstitution.Signatures.Defs
public import Silmaril.Semantics.While.SparcTso.Syntax.Thms
public import Silmaril.Semantics.SparcTso.Laws.Defs

/-! # WHILE comparison institutions for unfenced SPARC TSO

The signature functor supplies location names. Program translation preserves
the entire syntax tree. Each target model chooses its own observation sets.
The buffered instance below retains input and output queues and closes the
intervening pomset under labelled order isomorphism.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.SparcTso

open CategoryTheory Semantics.While.SparcTso
open Semantics.SparcTso (Cmd Buf TPomset)

universe u v i w o
variable {Sign : Type u} [Category.{v} Sign]

abbrev parallel (I : Sign ⥤ Type i) (V : Type w) :=
  Signatures.parallelPrograms I V (Signatures.fixed Sign Empty)

abbrev sequential (I : Sign ⥤ Type i) (V : Type w) :=
  Signatures.programs I V (Signatures.fixed Sign Empty)

/-- Unfenced backend trees under location renaming, including many-to-one maps. -/
def commands (V : Type w) : Type i ⥤ Type (max i w) where
  obj ι := Cmd ι V
  map f := ↾(Cmd.rename f)
  map_id ι := ConcreteCategory.hom_ext _ _ fun (c : Cmd ι V) => by
    change c.rename id = c
    exact cmdEquiv.symm.injective
      ((fromCmd_rename id c).trans ((parallel (𝟭 (Type i)) V).map_id_apply ι (fromCmd c)))
  map_comp {ι κ ν} f g := ConcreteCategory.hom_ext _ _ fun (c : Cmd ι V) => by
    apply (cmdEquiv (ι := ν) (V := V)).symm.injective
    change fromCmd (c.rename (g ∘ f)) = fromCmd ((c.rename f).rename g)
    simp only [fromCmd_rename]
    exact (parallel (𝟭 (Type i)) V).map_comp_apply f g (fromCmd c)

variable (I : Sign ⥤ Type i) (V : Type w)

/-- Convert a shared tree at the location signature selected by `I`. -/
def encode : parallel I V ⟶ I ⋙ commands V where
  app _ := ↾toCmd
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (toCmd_map (I.map f))

def encodeSeq : sequential I V ⟶ I ⋙ commands V :=
  includeSeq _ _ ≫ encode I V

/-- Translate comparisons and restrict backend observation assignments. -/
def parComorphism (O : Type o) :
    Silmaril.Inst.Comorphism (inst (parallel I V) O) (inst (commands V) O) :=
  comorphism O I (encode I V)

def seqComorphism (O : Type o) :
    Silmaril.Inst.Comorphism (inst (sequential I V) O) (inst (commands V) O) :=
  comorphism O I (encodeSeq I V)

/-- Over location types the inverse tree conversion is natural in every map. -/
def decode : commands V ⟶ 𝟭 (Type i) ⋙ parallel (𝟭 (Type i)) V where
  app _ := ↾fromCmd
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (fromCmd_rename f)

/-- Send SPARC comparisons to parallel WHILE over the same locations. -/
def fromSparcComorphism (O : Type o) :
    Silmaril.Inst.Comorphism (inst (commands V) O) (inst (parallel (𝟭 (Type i)) V) O) :=
  comorphism O (𝟭 (Type i)) (decode V)

/-- Both buffers are observable. The pomset may have infinitely many events. -/
abbrev Observation (Loc : Type i) (V : Type w) :=
  Buf Loc V × TPomset Loc V × Buf Loc V

variable {V} {Loc : Type i} [DecidableEq Loc]

/-- Kavanagh–Brookes §3.3, with no deletion of skip events. -/
def buffered (c : Cmd Loc V) : Set (Observation Loc V) :=
  {o | ∃ P, (P, o.2.2) ∈ c.pt o.1 ∧ Nonempty (Semantics.Pomset.Iso P o.2.1)}

/-- Bind source locations into a fixed physical world *before* evaluating. -/
def bound {ι : Type i} (b : ι → Loc) : Model (commands V) (Observation Loc V) ι :=
  fun c => buffered (c.rename b)

end Silmaril.Logic.WhileInstitution.SparcTso

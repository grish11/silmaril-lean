module

public import Silmaril.Logic.WhileInstitution.Programs.Defs
public import Silmaril.Logic.WhileInstitution.Thms

/-! # Sequential inclusion and comparison

Every sequential observation model extends to some parallel model. For a
specified pair of models, use `holds_map_of_agreement Cmd.toPar` with an
observation agreement proof. Shared fold handlers give one such proof below.
-/

public section

namespace Silmaril.Logic.WhileInstitution

open CategoryTheory Silmaril.Semantics.While.Syntax
open Institution.Observational (Sentence)

universe u v a g o

variable {Sign : Type u} [Category.{v} Sign] (A : Sign ⥤ Type a) (G : Sign ⥤ Type g)

@[simp] theorem seqPrograms_map {S T : Sign} (f : S ⟶ T) (p : Cmd (A.obj S) (G.obj S)) :
    (seqPrograms A G).map f p = Cmd.map (A.map f) (G.map f) p := rfl

@[simp] theorem parPrograms_map {S T : Sign} (f : S ⟶ T) (p : PCmd (A.obj S) (G.obj S)) :
    (parPrograms A G).map f p = PCmd.map (A.map f) (G.map f) p := rfl

@[simp] theorem includeSeq_app (S : Sign) (p : Cmd (A.obj S) (G.obj S)) :
    (includeSeq A G).app S p = p.toPar := rfl

theorem includeSeq_injective (S : Sign) : Function.Injective ((includeSeq A G).app S) :=
  Cmd.toPar_injective

variable (O : Type o)

@[simp] theorem includeSeqComorphism_sen (S : Sign) (φ : Sentence (Cmd (A.obj S) (G.obj S))) :
    (includeSeqComorphism A G O).sen S φ = φ.map Cmd.toPar := rfl

@[simp] theorem includeSeqComorphism_mod (S : Sign) (N : Model (parPrograms A G) O S) :
    (includeSeqComorphism A G O).mod S N = N ∘ Cmd.toPar := rfl

/-- Every sequential assignment of observations is the reduct of a parallel assignment. -/
theorem includeSeq_modelExpansive : (includeSeqComorphism A G O).ModelExpansive :=
  modelExpansive_of_injective O (𝟭 Sign) _ (includeSeq_injective A G)

theorem includeSeq_faithful : (includeSeqComorphism A G O).Faithful :=
  (includeSeq_modelExpansive A G O).elemExpansive.faithful

/-- Consequence over all models is preserved and reflected, for arbitrary premise sets. -/
theorem includeSeq_entails_iff (S : Sign)
    (Γ : Set (Sentence (Cmd (A.obj S) (G.obj S)))) (φ : Sentence (Cmd (A.obj S) (G.obj S))) :
    (seqInst A G O).Entails (S := S) Γ φ ↔
      (parInst A G O).Entails (S := S) (Sentence.map Cmd.toPar '' Γ) (φ.map Cmd.toPar) :=
  (includeSeqComorphism A G O).entails_iff (includeSeq_modelExpansive A G O) S Γ φ

/-- At one signature, matching sequential handlers and the same observation of the
fold result suffice for both equations and refinements. The fork handler is arbitrary. -/
theorem holds_fold_toPar {X Y R : Type*} {O : Type o} (observe : R → Set O)
    (s : R) (atom : X → R) (seq : R → R → R) (ite : Y → R → R → R)
    (loop : Y → R → R) (par : R → R → R) (φ : Sentence (Cmd X Y)) :
    Sentence.Holds (observe ∘ PCmd.fold s atom seq ite loop par) (φ.map Cmd.toPar) ↔
      Sentence.Holds (observe ∘ Cmd.fold s atom seq ite loop) φ :=
  holds_map_of_agreement Cmd.toPar _ _
    (fun p => congrArg observe (Cmd.fold_toPar s atom seq ite loop par p)) φ

end Silmaril.Logic.WhileInstitution

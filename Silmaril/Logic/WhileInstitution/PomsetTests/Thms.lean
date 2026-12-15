module

public import Silmaril.Logic.WhileInstitution.PomsetTests.Defs

/-!
# Faithful translation of pomset tests

Pull after expansion recovers the whole behaviour. This is surjectivity on
objects. It does not lift strict behaviour inclusions to arrows between
discrete assignments. Faithfulness here means reflection of semantic
consequence, with arbitrary sets of premises.

The entailment laws below use the original WHILE institutions directly.
In either language, a translated test follows exactly when it is isomorphic
to a premise (see `Silmaril.Logic.Pomset.entails_iff`). These atoms enlarge
the logical vocabulary. They do not encode executions or establish adequacy
for a particular WHILE semantics, termination, divergence, or agreement
between backends.
-/

public section

namespace Silmaril.Logic.WhileInstitution.PomsetTests

open CategoryTheory Semantics Semantics.While.Syntax
open Institution.Observational (Sentence)

universe u v w

variable {L K : Type v}

/-- The two model categories differ only in the universe of their arrows. -/
def modelEquivalence (R : Institution.Room.{w, 0, w}) :
    R.Mod ≌ (liftHoms.obj R).Mod := ULiftHom.equiv

@[simp] theorem probes_map (f : L ⟶ K) (P : Pomset.{u} L) :
    probes.map f (probe P) = probe (Pomset.relabel f P) := rfl

theorem probe_eq_iff (P Q : Pomset.{u} L) :
    probe P = probe Q ↔ Nonempty (Pomset.Iso P Q) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable (G : Type v ⥤ Type v)

theorem seqTest_eq_iff (P Q : Pomset.{u} L) :
    seqTest G P = seqTest G Q ↔ Nonempty (Pomset.Iso P Q) :=
  ⟨fun h => (probe_eq_iff P Q).mp (Cmd.atom.inj (Sentence.le.inj h).2),
    fun h => congrArg (fun a => Sentence.le Cmd.skip (Cmd.atom a)) ((probe_eq_iff P Q).mpr h)⟩

theorem parTest_eq_iff (P Q : Pomset.{u} L) :
    parTest G P = parTest G Q ↔ Nonempty (Pomset.Iso P Q) :=
  ⟨fun h => (probe_eq_iff P Q).mp (PCmd.atom.inj (Sentence.le.inj h).2),
    fun h => congrArg (fun a => Sentence.le PCmd.skip (PCmd.atom a)) ((probe_eq_iff P Q).mpr h)⟩

@[simp] theorem seqComorphism_sen (P : Pomset.{u} L) :
    (seqComorphism G).sen L P = seqTest G P := rfl

@[simp] theorem parComorphism_sen (P : Pomset.{u} L) :
    (parComorphism G).sen L P = parTest G P := rfl

@[simp] theorem seqComorphism_mod (M : Model (seqPrograms probes.{u, v} G) Unit L) :
    (seqComorphism G).mod L M = pull G M := rfl

@[simp] theorem parComorphism_mod (N : Model (parPrograms probes.{u, v} G) Unit L) :
    (parComorphism G).mod L N = pull G (N ∘ Cmd.toPar) := rfl

/-- Naturality uses all label maps, including those that merge classes. -/
theorem pull_reduct (f : L ⟶ K) (M : Model (seqPrograms probes.{u, v} G) Unit K) :
    pull G ((seqInst probes G Unit).reduct f M) = Pomset.reduct f (pull G M) := rfl

/-- The reduct square also commutes on arrows in the original model categories. -/
theorem pullFunctor_natural (f : L ⟶ K) :
    pullFunctor.{u, v} G K ⋙ (Pomset.institution.corridor f).mod =
      ((seqInst probes G Unit).I.map f).mod ⋙ pullFunctor G L := rfl

theorem holds_expand (B : Pomset.Behaviour.{u} L) (P : Pomset.{u} L) :
    Sentence.Holds (expand G B) (seqTest G P) ↔ P ∈ B.val :=
  ⟨fun h => @h () trivial, fun h _ _ => h⟩

@[simp] theorem pull_expand (B : Pomset.Behaviour.{u} L) : pull G (expand G B) = B :=
  Subtype.ext (Set.ext (holds_expand G B))

theorem seq_modelExpansive : (seqComorphism.{u, v} G).ModelExpansive :=
  fun _ B => ⟨expand G B, pull_expand G B⟩

theorem par_modelExpansive : (parComorphism.{u, v} G).ModelExpansive :=
  fun L => (seq_modelExpansive G L).comp
    (show ((inclusion G).ρ.app L).ModelExpansive from includeSeq_modelExpansive probes G Unit L)

theorem seq_faithful : (seqComorphism.{u, v} G).Faithful :=
  (seq_modelExpansive G).elemExpansive.faithful

theorem par_faithful : (parComorphism.{u, v} G).Faithful :=
  (par_modelExpansive G).elemExpansive.faithful

theorem seq_entails_iff (Γ : Set (Pomset.{u} L)) (P : Pomset.{u} L) :
    (Pomset.institution.{u, v}.room L).Entails Γ P ↔
      (seqInst probes G Unit).Entails (S := L) (seqTest G '' Γ) (seqTest G P) :=
  (seqComorphism G).entails_iff (seq_modelExpansive G) L Γ P

theorem par_entails_iff (Γ : Set (Pomset.{u} L)) (P : Pomset.{u} L) :
    (Pomset.institution.{u, v}.room L).Entails Γ P ↔
      (parInst probes G Unit).Entails (S := L) (parTest G '' Γ) (parTest G P) :=
  (parComorphism G).entails_iff (par_modelExpansive G) L Γ P

end Silmaril.Logic.WhileInstitution.PomsetTests

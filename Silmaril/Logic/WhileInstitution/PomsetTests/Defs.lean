module

public import Mathlib.CategoryTheory.Category.ULift
public import Silmaril.Logic.Pomset.Thms
public import Silmaril.Logic.WhileInstitution.Programs.Thms
public import Silmaril.Semantics.Pomset.Core.Defs

/-!
# Pomset membership as a WHILE comparison

Signatures are label types. One logical command atom is available for each
isomorphism class of labelled partial orders, including those with infinite
event carriers. The command tree stays finite. A membership test becomes
the refinement `skip ⊑ atom [P]`. Every label map acts on these classes,
even when it identifies labels. The guard alphabet can vary with the labels
and is unused by the translated tests.

The source is the ordered behaviour institution. The target uses arbitrary
assignments of subsets of `Unit` to WHILE trees. The model functor goes from
the discrete comparison fibre to the ordered behaviour fibre. An equality
of assignments gives an inclusion of the corresponding languages.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.PomsetTests

open CategoryTheory Semantics Semantics.While.Syntax
open Institution (Room)
open Institution.Observational (Sentence)

universe u v w

variable {L : Type v}

/-- Identify occurrence renamings that preserve and reflect order and preserve labels. -/
def isoSetoid (L : Type v) : Setoid (Pomset.{u} L) where
  r P Q := Nonempty (Pomset.Iso P Q)
  iseqv := ⟨fun P => ⟨Pomset.Iso.refl P⟩, fun ⟨i⟩ => ⟨i.symm⟩,
    fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- The atom naming the isomorphism class of a raw test. -/
def probe (P : Pomset.{u} L) : Quotient (isoSetoid L) := Quotient.mk _ P

/-- Relabel the entire test inside a single logical atom. -/
def probes : Type v ⥤ Type (max (u + 1) v) where
  obj L := Quotient (isoSetoid.{u} L)
  map f := ↾(Quotient.lift (fun P => probe (Pomset.relabel f P))
    (fun _ _ ⟨i⟩ => Quotient.sound ⟨i.relabel f⟩))
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn
    rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn
    rfl

/-- The common room universe requires larger WHILE model homs. Only the
arrows are wrapped in `ULift`. On models the two functors are the identity. -/
def liftHoms : Room.{w, 0, w} ⥤ Room.{w, w, w} where
  obj R := ⟨R.Sen, Cat.of (ULiftHom.{w} R.Mod), R.Sat⟩
  map {R S} c := ⟨c.sen, ULiftHom.down (C := S.Mod) ⋙ c.mod ⋙ ULiftHom.up (C := R.Mod), c.sat⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original pomset institution, with inclusion arrows between behaviours. -/
abbrev source := Silmaril.Inst.Institution.ofClassic Pomset.institution.{u, v}

variable (G : Type v ⥤ Type v)

/-- Sequential WHILE with the probe alphabet and the supplied guard functor. -/
abbrev sequential := Silmaril.Inst.Institution.ofFunctor
  ((seqInst probes.{u, v} G Unit).I ⋙ liftHoms)

/-- Parallel WHILE over the same alphabet. -/
abbrev parallel := Silmaril.Inst.Institution.ofFunctor
  ((parInst probes.{u, v} G Unit).I ⋙ liftHoms)

/-- Membership requires every observation of skip to be allowed by the probe. -/
def seqTest (P : Pomset.{u} L) : Sentence ((seqPrograms probes.{u, v} G).obj L) :=
  .le .skip (.atom (probe P))

/-- Include the same refinement in the parallel language. -/
def parTest (P : Pomset.{u} L) : Sentence ((parPrograms probes.{u, v} G).obj L) :=
  (seqTest G P).map Cmd.toPar

/-- Decode any assignment, including one with no observations at skip. -/
def pull (M : Model (seqPrograms probes.{u, v} G) Unit L) : Pomset.Behaviour.{u} L :=
  ⟨{P | Sentence.Holds M (seqTest G P)}, fun {P Q} i h => by
    change M .skip ⊆ M (.atom (probe Q))
    rw [← show probe P = probe Q from Quotient.sound ⟨i⟩]
    exact h⟩

/-- Equal comparison models induce an inclusion in the ordered source fibre. -/
def pullFunctor (L : Type v) :
    Silmaril.Inst.Disc (Model (seqPrograms probes.{u, v} G) Unit L) ⥤ Pomset.Behaviour.{u} L where
  obj := pull G
  map h := eqToHom (congrArg (pull G) h.down)

/-- Relabelling commutes with the translation and with pullback of models. -/
def seqComorphism : Silmaril.Inst.Comorphism source.{u, v} (sequential.{u, v} G) :=
  Silmaril.Inst.Comorphism.ofTranslationId
    (fun _ => seqTest G)
    (fun L => ULiftHom.down (C := ((seqInst probes.{u, v} G Unit).room L).Mod) ⋙ pullFunctor G L)
    (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- Apply the same change of hom universe to the existing sequential inclusion. -/
def inclusion : Silmaril.Inst.Comorphism (sequential.{u, v} G) (parallel.{u, v} G) :=
  ⟨𝟭 (Type v), Functor.whiskerRight (includeSeqComorphism probes.{u, v} G Unit).ρ liftHoms⟩

/-- The parallel translation factors through sequential WHILE. -/
def parComorphism : Silmaril.Inst.Comorphism source.{u, v} (parallel.{u, v} G) :=
  (seqComorphism G).comp (inclusion G)

/-- Expand a behaviour on objects. Skip observes the unique point, a probe
observes it exactly for admitted tests, and all compound trees observe nothing. -/
def expand (B : Pomset.Behaviour.{u} L) : Model (seqPrograms probes.{u, v} G) Unit L
  | .skip => Set.univ
  | .atom a => {_x | Quotient.lift (s := isoSetoid L) (fun P => P ∈ B.val)
      (fun _ _ ⟨i⟩ => propext (Pomset.sat_iso B i)) a}
  | _ => ∅

end Silmaril.Logic.WhileInstitution.PomsetTests

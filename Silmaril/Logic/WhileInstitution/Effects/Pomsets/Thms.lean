module

public import Silmaril.Logic.WhileInstitution.Effects.Pomsets.Defs
public import Silmaril.Logic.WhileInstitution.Effects.Thms
public import Silmaril.Logic.WhileInstitution.Pomsets.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Effects.Pomsets.Transport

/-! # Effects under pomset isomorphism and WHILE language refinement -/

public section

namespace Silmaril.Logic.WhileInstitution.Effects.Pomsets

open Silmaril.Semantics
open Silmaril.Logic.WhileInstitution.Pomsets (observe)
open Institution.Observational (Sentence)

variable {L : Type*} {T R : Type} {decode : L → Option (Access T R)}
variable {P Q : Pomset.{0} L} {x : R} {k : Kind}

theorem event_injective : Function.Injective (Occurrence.event (decode := decode) (P := P)) :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.event_injective

/-- The intermediate occurrence need not decode. -/
theorem before_via (e d : Occurrence decode P) (m : P.E)
    (he : P.lt e.event m) (hd : P.lt m d.event) : (execution decode P).before e d :=
  P.lt_trans he hd

theorem concurrent_iff (e d : Occurrence decode P) :
    (execution decode P).Concurrent e d ↔
      e.access.thread ≠ d.access.thread ∧ P.Incomparable e.event d.event :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.concurrent_iff e d

theorem no_race_of_linear (h : P.IsLinear) : ¬ (execution decode P).Race x := by
  rintro ⟨e, d, _, hc⟩
  obtain ⟨_, he, hd⟩ := (concurrent_iff e d).mp hc
  exact (h e.event d.event).elim he (fun h' => hd (.inr h'))

theorem accesses_iso (i : P.Iso Q) :
    (execution decode P).Accesses k x ↔ (execution decode Q).Accesses k x :=
  ⟨Proofs.Logic.WhileInstitution.Effects.Pomsets.accesses_forward i,
   Proofs.Logic.WhileInstitution.Effects.Pomsets.accesses_forward i.symm⟩

theorem race_iso (i : P.Iso Q) :
    (execution decode P).Race x ↔ (execution decode Q).Race x :=
  ⟨Proofs.Logic.WhileInstitution.Effects.Pomsets.race_forward i,
   Proofs.Logic.WhileInstitution.Effects.Pomsets.race_forward i.symm⟩

/-! ## Closing a language under isomorphism -/

variable {C : Type*} (D : C → Set (Pomset.{0} L)) (p : C)

theorem may_observe_iff :
    May (execution decode) (· ∈ observe D p) k x ↔ May (execution decode) (· ∈ D p) k x :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.exists_observe D p accesses_iso

theorem must_observe_iff :
    Must (execution decode) (· ∈ observe D p) k x ↔ Must (execution decode) (· ∈ D p) k x :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.forall_observe D p accesses_iso

theorem mayRace_observe_iff :
    MayRace (execution decode) (· ∈ observe D p) x ↔ MayRace (execution decode) (· ∈ D p) x :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.exists_observe D p race_iso

theorem raceFree_observe_iff :
    RaceFree (execution decode) (· ∈ observe D p) x ↔ RaceFree (execution decode) (· ∈ D p) x :=
  not_congr (mayRace_observe_iff D p)

/-- Even the thread-indexed union, hence its static warnings, is unchanged. -/
theorem footprint_observe :
    footprint (execution decode) (· ∈ observe D p) = footprint (execution decode) (· ∈ D p) :=
  Proofs.Logic.WhileInstitution.Effects.Pomsets.footprint_observe D p

/-! ## Observed inclusion suffices for claims on the raw outcomes -/

variable {D p} {q : C}

theorem footprint_of_le (h : Sentence.Holds (observe D) (.le p q)) :
    (footprint (execution decode) (· ∈ D p)).Included (footprint (execution decode) (· ∈ D q)) := by
  rw [← footprint_observe D p, ← footprint_observe D q]
  exact footprint_mono h

theorem may_of_le (h : Sentence.Holds (observe D) (.le p q)) :
    May (execution decode) (· ∈ D p) k x → May (execution decode) (· ∈ D q) k x := by
  rw [← may_observe_iff D p, ← may_observe_iff D q]
  exact may_mono h

theorem must_of_le (h : Sentence.Holds (observe D) (.le p q)) :
    Must (execution decode) (· ∈ D q) k x → Must (execution decode) (· ∈ D p) k x := by
  rw [← must_observe_iff D p, ← must_observe_iff D q]
  exact must_anti h

theorem mayRace_of_le (h : Sentence.Holds (observe D) (.le p q)) :
    MayRace (execution decode) (· ∈ D p) x → MayRace (execution decode) (· ∈ D q) x := by
  rw [← mayRace_observe_iff D p, ← mayRace_observe_iff D q]
  exact mayRace_mono h

theorem raceFree_of_le (h : Sentence.Holds (observe D) (.le p q)) :
    RaceFree (execution decode) (· ∈ D q) x → RaceFree (execution decode) (· ∈ D p) x :=
  fun safe r => safe (mayRace_of_le h r)

end Silmaril.Logic.WhileInstitution.Effects.Pomsets

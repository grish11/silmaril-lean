module

public import Silmaril.Machine.PomsetRun.While.Infinite.Defs
public import Silmaril.Machine.PomsetRun.While.Thms
import Silmaril.Proofs.Machine.PomsetRun.While.Infinite.Assembly

/-! # Assembling an infinite schedule from compatible finite runs -/

public section

namespace Silmaril.Machine.PomsetRun.While.Infinite

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}

/-- Sufficient condition with variable-length blocks. The constructed path visits
every given boundary and uses exactly the given action words in order. -/
theorem omegaRun_of_runs {P : ℕ → Pomset.{y} L} {ws : ℕ → List A} {s : ℕ → S}
    (h : ∀ n, Runs M (P n) (s n) (ws n) (s (n + 1))) (hp : ∀ n, 0 < (ws n).length) :
    ∃ (e : ℕ ≃ (Pomset.omegaSeq P).E) (a : ℕ → A) (path : ℕ → S),
      OmegaRun M (Pomset.omegaSeq P) e a path ∧
      (∀ n, path (offset (fun k => (ws k).length) n) = s n) ∧
      ∀ n (i : Fin (ws n).length), a (offset (fun k => (ws k).length) n + i.val) = (ws n).get i :=
  Proofs.omegaRun_of_runs h hp

/-- Each round chooses a true test and body. Endpoints must agree across
rounds, and progress counts actions, regardless of their emitted output. -/
theorem runsForever_loop {g : Bool → Language.{y} L} {C : Language.{y} L}
    {ws : ℕ → List A} {s : ℕ → S}
    (h : ∀ n, ∃ P ∈ seq (g true) C, Runs M P (s n) (ws n) (s (n + 1)))
    (hp : ∀ n, 0 < (ws n).length) :
    ∃ (a : ℕ → A) (path : ℕ → S), RunsForever M (loop g C) a path ∧
      (∀ n, path (offset (fun k => (ws k).length) n) = s n) ∧
      ∀ n (i : Fin (ws n).length), a (offset (fun k => (ws k).length) n + i.val) = (ws n).get i :=
  Proofs.runsForever_loop h hp

/-- An infinite left schedule survives sequencing with any inhabited language.
No right occurrence is scheduled. -/
theorem runsForever_seq_left {C D : Language.{y} L} {a : ℕ → A} {path : ℕ → S}
    (h : RunsForever M C a path) (hd : D.Nonempty) :
    RunsForever M (seq C D) a path :=
  Proofs.runsForever_seq_left h hd

/-- Partition the time indices between the two occurrence sets. Either side
can be finite. Enablement is tested on the shared path. -/
theorem runsForever_par_iff {C D : Language.{y} L} {a : ℕ → A} {path : ℕ → S} :
    RunsForever M (par C D) a path ↔
      (∃ P ∈ C, ∃ Q ∈ D, ∃ f : P.E ⊕ Q.E ≃ ℕ,
        (∀ i j, P.lt i j → f (.inl i) < f (.inl j)) ∧
        (∀ i j, Q.lt i j → f (.inr i) < f (.inr j)) ∧
        (∀ i, P.label i = M.label (a (f (.inl i)))) ∧
        (∀ i, Q.label i = M.label (a (f (.inr i))))) ∧
      ∀ k, M.lts.Tr (path k) (a k) (path (k + 1)) :=
  Proofs.runsForever_par_iff

/-- Only when bounded unrollings have finite carriers can we exclude them
by cardinality. Finiteness of every test and body choice suffices. -/
theorem runsForever_loop_iff {g : Bool → Language.{y} L} {C : Language.{y} L}
    {a : ℕ → A} {path : ℕ → S} (hg : ∀ t P, P ∈ g t → Finite P.E)
    (hc : ∀ P ∈ C, Finite P.E) :
    RunsForever M (loop g C) a path ↔ RunsForever M (unrollOmega g C) a path :=
  Proofs.runsForever_loop_iff hg hc

end Silmaril.Machine.PomsetRun.While.Infinite

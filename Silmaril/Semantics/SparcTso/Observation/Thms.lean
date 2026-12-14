module

public import Silmaril.Semantics.SparcTso.Observation.Defs
public import Silmaril.Semantics.SparcTso.PhasedTso.Thms
import Silmaril.Semantics.SparcTso.Fence.Thms
import Silmaril.Proofs.Semantics.SparcTso.Observation.Basic
import Silmaril.Proofs.Semantics.SparcTso.Observation.Parallel

/-!
# Finite and phased observations of the while language

Kavanagh–Brookes v4 §§3.3–3.6. A finite pomset of a loop must come from
some finite unrolling. For an infinite run the stream rule gives a
sufficient condition: each guard/body pair must admit a finite execution
with the given endpoints. No claim is made that arbitrary phase boundaries
align with iterations.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset Phased
universe v w
variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem Phased.chainsFrom_subset (D : Set (TPomset Loc Val)) (σ : BState Loc Val) :
    chainsFrom D σ ⊆ executionsFrom D σ :=
  fun _ h => ⟨phasedFrom_of_phasedSeq Exec BState.upd h.1, h.2⟩

/-- Finite executions are exactly the endpoints of single-phase observations. -/
theorem Cmd.exec_iff_single (p : Cmd Loc Val) (σ τ : BState Loc Val) :
    (σ, τ) ∈ p.exec ↔ ∃ Q, single (σ, Q, τ) ∈ chainsFrom p.ptso σ :=
  Proofs.Semantics.SparcTso.Observation.single_iff p.ptso σ τ

theorem FCmd.exec_iff_single (p : FCmd Loc Val) (σ τ : BState Loc Val) :
    (σ, τ) ∈ p.exec ↔ ∃ Q, single (σ, Q, τ) ∈ chainsFrom p.ptso σ :=
  Proofs.Semantics.SparcTso.Observation.single_iff p.ptso σ τ

/-- The fence embedding preserves the denotation used by both phase predicates. -/
theorem FCmd.ofCmd_ptso (c : Cmd Loc Val) : (FCmd.ofCmd c).ptso = c.ptso := by
  unfold FCmd.ptso Cmd.ptso
  rw [FCmd.ofCmd_pt]

theorem FCmd.ofCmd_exec (c : Cmd Loc Val) : (FCmd.ofCmd c).exec = c.exec := by
  unfold FCmd.exec Cmd.exec
  rw [FCmd.ofCmd_ptso]

/-- Keep the outer prefix flushes and both buffer endpoints. -/
theorem Cmd.finite_pt_while_iff (b : BExp Loc Val) (c : Cmd Loc Val)
    {P : TPomset Loc Val} {L L' : Buf Loc Val} (hf : Finite P.E) :
    (P, L') ∈ (Cmd.whileDo b c).pt L ↔
      ∃ n, (P, L') ∈ flushAroundCmd (unrollTso b c.pt n) L :=
  Proofs.Semantics.SparcTso.Observation.finite_unroll b c.pt hf

theorem FCmd.finite_pt_while_iff (b : BExp Loc Val) (c : FCmd Loc Val)
    {P : TPomset Loc Val} {L L' : Buf Loc Val} (hf : Finite P.E) :
    (P, L') ∈ (FCmd.whileDo b c).pt L ↔
      ∃ n, (P, L') ∈ flushAroundCmd (unrollTso b c.pt n) L :=
  Proofs.Semantics.SparcTso.Observation.finite_unroll b c.pt hf

/-- Chain finite executions of iterations, threading the §3.3 buffer choices. -/
theorem Cmd.while_stream {b : BExp Loc Val} {c : Cmd Loc Val}
    {B K : ℕ → TPomset Loc Val} {Ls Ms : ℕ → Buf Loc Val} {s : ℕ → BState Loc Val}
    (h₀ : Ls 0 = []) (hb : ∀ n, (B n, Ms n) ∈ b.ptAt true (Ls n))
    (hc : ∀ n, (K n, Ls (n + 1)) ∈ c.pt (Ms n))
    (he : ∀ n, (s n, s (n + 1)) ∈ Exec (Pomset.seq (B n) (K n))) :
    ofStream (fun n => (s n, Pomset.seq (B n) (K n), s (n + 1))) ∈
      chainsFrom (Cmd.whileDo b c).ptso (s 0) :=
  Proofs.Semantics.SparcTso.Observation.while_stream h₀ hb hc he

theorem FCmd.while_stream {b : BExp Loc Val} {c : FCmd Loc Val}
    {B K : ℕ → TPomset Loc Val} {Ls Ms : ℕ → Buf Loc Val} {s : ℕ → BState Loc Val}
    (h₀ : Ls 0 = []) (hb : ∀ n, (B n, Ms n) ∈ b.ptAt true (Ls n))
    (hc : ∀ n, (K n, Ls (n + 1)) ∈ c.pt (Ms n))
    (he : ∀ n, (s n, s (n + 1)) ∈ Exec (Pomset.seq (B n) (K n))) :
    ofStream (fun n => (s n, Pomset.seq (B n) (K n), s (n + 1))) ∈
      chainsFrom (FCmd.whileDo b c).ptso (s 0) :=
  Proofs.Semantics.SparcTso.Observation.while_stream h₀ hb hc he

theorem Cmd.while_true_exec (c : Cmd Loc Val) : (Cmd.whileDo (.lit true) c).exec = ∅ :=
  Proofs.Semantics.SparcTso.Observation.while_true c.pt

theorem FCmd.while_true_exec (c : FCmd Loc Val) : (FCmd.whileDo (.lit true) c).exec = ∅ :=
  Proofs.Semantics.SparcTso.Observation.while_true c.pt

theorem Cmd.while_false_exec (c : Cmd Loc Val) (σ : BState Loc Val) (hf : σ.Finite) :
    (σ, σ) ∈ (Cmd.whileDo (.lit false) c).exec :=
  Proofs.Semantics.SparcTso.Observation.while_false c σ hf

/-- The same loop with no finite endpoint has a genuinely infinite phase chain. -/
theorem Cmd.while_true_skip_infinite (σ : BState Loc Val) (hf : σ.Finite) :
    ∃ E ∈ chainsFrom (Cmd.whileDo (.lit true) .skip).ptso σ, Infinite E.E :=
  Proofs.Semantics.SparcTso.Observation.while_skip σ hf

/-- Distinct phases are ordered. A top-level fork with nonempty sides therefore
fits in a single phase under the sequence reading (§3.6). -/
theorem Cmd.par_chainsFrom_subsingleton (c d : Cmd Loc Val) {σ : BState Loc Val}
    {E : EPomset Loc Val (BState Loc Val)} (h : E ∈ chainsFrom (Cmd.par c d).ptso σ) :
    Subsingleton E.E :=
  Proofs.Semantics.SparcTso.Observation.par_subsingleton c d h

/-- Before execution filtering, a repeatable true guard can still yield an
infinite TSO pomset inside a parallel program. -/
theorem Cmd.par_while_infinite (c : Cmd Loc Val) (b : BExp Loc Val) (d : Cmd Loc Val)
    (hc : c.ppo.Nonempty) (hb : (b.ppoAt true).Nonempty) (hd : d.ppo.Nonempty) :
    ∃ P ∈ (Cmd.par c (.whileDo b d)).ptso, ¬ Finite P.E :=
  Proofs.Semantics.SparcTso.Observation.par_while_infinite c b d hc hb hd

end Silmaril.Semantics.SparcTso

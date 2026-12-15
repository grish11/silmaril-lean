module

public import Silmaril.SSA.Isotope.LetParIter.While.Atomic.Defs
public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Thms
public import Silmaril.Semantics.While.Atomic.Trace.Thms
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Atomic.Agreement

/-! # Partial-state returns and closed trace completions

Both interpretations select finite successful runs. Agreement at the leaves
suffices for sequence, branching and least iteration. Agreement of closed
endpoints alone does not compare open traces under interference. -/

public section

namespace Silmaril.Isotope.LetParIter.While.Atomic

open Silmaril.Semantics.Brookes (Command Behavior)

variable {σ : Type}

/-- Primitives may be partial and guards may update the store on either edge. -/
theorem eval_agrees {A G : Type*}
    {pa : A → PartialState σ Unit} {pg : G → PartialState σ Test}
    {qa : A → Command σ} {qg : G → Behavior σ Bool}
    (ha : ∀ a, Agrees (pa a) (qa a)) (hg : ∀ b, GuardAgrees (pg b) (qg b))
    (c : Semantics.While.Syntax.Cmd A G) :
    Agrees (LetParIter.While.eval pa pg c) (Semantics.While.Brookes.denote qa qg c) :=
  Proofs.eval_agrees ha hg c

open Semantics.While (Program)
open Semantics.While.Atomic (Store)

variable {ι V : Type} {X : Type*} [DecidableEq ι] (extra : X → Store ι V → Store ι V)

theorem returns_iff_completes (c : Program ι V X) (s t : Store ι V) :
    ((), t) ∈ (denote extra c).run s ↔
      (Semantics.While.Atomic.Trace.denote extra c).completes s t () :=
  Proofs.returns_iff_completes extra c s t

/-- Absence of a closed finite return carries no infinite trace or fairness witness. -/
theorem none_iff_no_completion (c : Program ι V X) (s : Store ι V) :
    (denote extra c).run s = Part.none ↔
      ∀ t, ¬ (Semantics.While.Atomic.Trace.denote extra c).completes s t () := by
  rw [Part.eq_none_iff]
  simp only [← returns_iff_completes]
  exact ⟨fun h t => h ((), t), fun h p => h p.2⟩

theorem while_true_none (c : Program ι V X) (s : Store ι V) :
    (denote extra (.whileDo (.lit true) c)).run s = Part.none :=
  true_diverges (denote extra c) s

/-- Execute the exact LetIter derivation in the empty context and environment. -/
theorem lower_returns_iff_completes (c : Program ι V X) (s t : Store ι V) :
    ((), t) ∈ ((lower c .nil).2.denote Value (model (act extra) observe)
      (fun x => x.elim) (fun i => Fin.elim0 i)).run s ↔
      (Semantics.While.Atomic.Trace.denote extra c).completes s t () := by
  rw [lower_correct]
  exact returns_iff_completes extra c s t

/-- For every initial byte the loop terminates and changes only the target. -/
theorem countdown_run (x : ι) (s : Store ι UInt8) :
    (denote Empty.elim (countdown x)).run s = Part.some ((), Function.update s x 0) :=
  Proofs.countdown_run x s

theorem countdown_completes_iff (x : ι) (s t : Store ι UInt8) :
    (Semantics.While.Atomic.Trace.denote Empty.elim (countdown x)).completes s t () ↔
      t = Function.update s x 0 := by
  rw [← returns_iff_completes, countdown_run]
  simp

end Silmaril.Isotope.LetParIter.While.Atomic

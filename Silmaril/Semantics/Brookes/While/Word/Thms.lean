module

public import Silmaril.Semantics.Brookes.While.Defs
public import Silmaril.Semantics.Brookes.Word.Thms
public import Mathlib.Data.List.Forall2
import Silmaril.Proofs.Semantics.Brookes.While.Word.Atomic

/-!
# Fixed finite words of atomic effects

Only the raw trace matches the letters position by position. Stuttering can
lengthen the trace and mumbling can shorten it. Neither rule can turn a
genuine store gap into a contiguous observation. No independence,
determinism or totality hypothesis is needed.
-/

public section

namespace Silmaril.Semantics.Brookes.While

universe u v

variable {Letter : Type u} {Store : Type v} (step : Letter → Store → Store → Prop)

/-- For a nonempty schedule, open observations are exactly the directed
closure of the letterwise traces, which may have gaps. -/
theorem eval_effect_accepts_iff {word : List Letter} (hne : word ≠ []) {tr : Trace Store} :
    (Word.eval (fun a => effect (step a)) word).accepts tr () ↔
      ∃ raw, List.Forall₂ (fun a (e : Transition Store) => step a e.1 e.2) word raw ∧
        Reduces raw tr :=
  Proofs.Semantics.Brookes.While.eval_effect_accepts_iff step hne

/-- Singleton observations correspond to contiguous raw runs for *every*
schedule. The empty word runs on the empty trace and denotes skip, whose
completion is an identity singleton. -/
theorem eval_effect_completes_iff {word : List Letter} {s t : Store} :
    (Word.eval (fun a => effect (step a)) word).completes s t () ↔
      ∃ raw, Runs s raw t ∧
        List.Forall₂ (fun a (e : Transition Store) => step a e.1 e.2) word raw :=
  Proofs.Semantics.Brookes.While.eval_effect_completes_iff step

end Silmaril.Semantics.Brookes.While

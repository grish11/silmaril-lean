module

public import Silmaril.Wasm.Execution.ForthFunctions.Views.Defs
import Silmaril.Calculi.Forth.Institution.Open.Thms
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views.Composition

/-! # Projection, exact satisfaction and composition over live Wasm stores -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Views

open Silmaril.Calculi Forth.Institution Models CategoryTheory

variable {N H : Type} {X : Forth.Alphabet} (m : Model X (@alphabet N H))
  {ws p q p' q' : List X.Word} {φ : Sentence X} {s t : State H} {r : Answer H}

theorem mem_onInputs (allowed : Linked N H → State H → Prop) :
    (s, r) ∈ m.behavior (onInputs allowed) ws ↔
      allowed m.target s ∧ (s, r) ∈ (asSystem m).behavior finite ws :=
  Proofs.Wasm.Execution.ForthFunctions.Views.mem_onInputs m allowed

theorem embed_injective (l : Linked N H) : Function.Injective (embed l) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.embed_injective l

/-- Keeping the full startup world adds no information to the input stack and terminal reply. -/
theorem startup_image (ws : List X.Word) :
    m.behavior startup ws = embed m.target '' m.behavior (observe computed) ws :=
  Proofs.Wasm.Execution.ForthFunctions.Views.startup_image m ws

/-- Exact image under an injective encoding preserves and reflects equations and refinements. -/
theorem startup_sat_iff (φ : Sentence X) :
    m.Sat startup φ ↔ m.Sat (observe computed) φ :=
  Proofs.Wasm.Execution.ForthFunctions.Views.startup_sat_iff m φ

theorem live_implies_startup (h : m.Sat live φ) : m.Sat startup φ :=
  Proofs.Wasm.Execution.ForthFunctions.Views.live_implies_startup m h

/-- Executable characterization for every valid current store extending the linked store. -/
theorem live_iff_run :
    (s, r) ∈ m.behavior live ws ↔ Live m.target s ∧ ∃ n fuel,
      Forth.Effects.runM m.target.rules (handler m.target.oracle m.target.ready.instance_ fuel)
        n (.start (Forth.Alphabet.mapCode m.names ws) s.stack s.world) = some (.inl r) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.live_iff_run m

theorem live_preserved (h : (s, .ok t) ∈ m.behavior live ws) : Live m.target t :=
  Proofs.Wasm.Execution.ForthFunctions.Views.live_preserved m h

/-- Sequential composition passes the returned store to the suffix and short-circuits faults. -/
theorem live_append (p q : List X.Word) (s : State H) (r : Answer H) :
    (s, r) ∈ m.behavior live (p ++ q) ↔
      (∃ t, (s, .ok t) ∈ m.behavior live p ∧ (t, r) ∈ m.behavior live q) ∨
      (∃ e t, (s, .error e t) ∈ m.behavior live p ∧ Forth.Effects.Reply.error e t = r) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.live_append m p q s r

theorem live_le_append (hp : m.Sat live (.le p p')) (hq : m.Sat live (.le q q')) :
    m.Sat live (.le (p ++ q) (p' ++ q')) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.live_le_append m hp hq

theorem full_implies_live (h : (asSystem m).Sat finite φ) : m.Sat live φ :=
  m.sat_project (B := full) _ h

theorem startup_implies_stacks (h : m.Sat startup φ) : m.Sat startupStacks φ :=
  m.sat_project _ ((startup_sat_iff m φ).mp h)

theorem live_eq_append (hp : m.Sat live (.eq p p')) (hq : m.Sat live (.eq q q')) :
    m.Sat live (.eq (p ++ q) (p' ++ q')) :=
  Set.Subset.antisymm (live_le_append m hp.subset hq.subset) (live_le_append m hp.superset hq.superset)

/-- The categorical quotient needs exactly the equations entailed by the specification. -/
theorem live_congruence (P : Specification (@live N H)) : Congruence P.equations :=
  P.congruence (fun M _ _ _ _ _ hp hq => live_eq_append M hp hq)

/-- The relational program functor gives exactly the observed relation on live inputs. -/
theorem live_iff_rel :
    (s, r) ∈ m.behavior live ws ↔
      Live m.target s ∧ (.ok s, r) ∈ ((asSystem m).finiteFunctor.map (arrow ws)).rel :=
  (mem_onInputs m Live).trans (and_congr_right fun _ => (asSystem m).finite_iff_rel ws s r)

/-- Inline any public call with a matching body, even in a recursive dictionary. -/
theorem live_inline (n : X.Name)
    (entry : m.target.rules.dict (m.names.name n) = some (Forth.Alphabet.mapCode m.names ws)) :
    m.Sat live (.eq [.call n] ws) :=
  full_implies_live m ((asSystem m).finite_of_open ((asSystem m).open_inline n ws entry))

end Silmaril.Wasm.Execution.ForthFunctions.Views

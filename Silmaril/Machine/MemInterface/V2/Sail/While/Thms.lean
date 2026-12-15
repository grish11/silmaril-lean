module

public import Silmaril.Machine.MemInterface.V2.Sail.While.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.While.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.While

open Silmaril.Semantics.While.Syntax (PCmd)
open Free (FreeI)
open Cslib

variable {I J : Interface.{0, 0}} {A B G E S : Type}

theorem adapt_bind (f : Interface.Hom I J) (a : FreeI I A) (k : A → FreeI I B) :
    adapt f (a >>= k) = (adapt f a >>= fun v => adapt f (k v)) :=
  Proofs.adapt_bind f a k

/-- Changing the handlers at leaves commutes with lowering a whole tree. -/
theorem translate_lower (f : Interface.Hom I J)
    (atom : A → FreeI I (Option Unit)) (guard : G → FreeI I (Option Bool)) (p : PCmd A G) :
    translate f (lower atom guard p) = lower (adapt f ∘ atom) (adapt f ∘ guard) p :=
  Proofs.translate_lower f atom guard p

theorem done_translate (f : Interface.Hom I J) (p : Code I) :
    done (translate f p) = done p :=
  Proofs.done_translate f p

/-- The scheduler selects exactly the translated move, including the
continuation for every target reply, at every residual control state. -/
theorem next_translate (f : Interface.Hom I J) (p : Code I) (t : Thread) :
    next (translate f p) t = (next p t).map f (translate f) :=
  Proofs.next_translate f p t

/-- Exact successor image, even for adapters that identify commands. -/
theorem step_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (z : Control.Tick Thread E) (q : Code J) (s' : S) :
    ((program J).run H env).Tr (translate f p, s) z (q, s') ↔
      ∃ p', ((program I).run (Control.restrict f H) env).Tr (p, s) z (p', s') ∧
        translate f p' = q :=
  Proofs.step_translate f H env p s z q s'

/-- Translate a run or lift it back with exactly the same observations and memory. -/
theorem finite_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (zs : List (Control.Tick Thread E))
    (q : Code J) (s' : S) :
    ((program J).run H env).MTr (translate f p, s) zs (q, s') ↔
      ∃ p', ((program I).run (Control.restrict f H) env).MTr (p, s) zs (p', s') ∧
        translate f p' = q :=
  Proofs.finite_translate f H env p s zs q s'

/-- A single coherent lift of the entire target execution. The same memory
stream is used on both sides, including all independently scheduled flushes. -/
theorem infinite_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (qs : ℕ → Code J) (ss : ℕ → S)
    (zs : ωSequence (Control.Tick Thread E)) (init : translate f p = qs 0) :
    ((program J).run H env).OmegaExecution ⟨fun i => (qs i, ss i)⟩ zs ↔
      ∃ ps : ℕ → Code I, ps 0 = p ∧ (∀ i, translate f (ps i) = qs i) ∧
        ((program I).run (Control.restrict f H) env).OmegaExecution
          ⟨fun i => (ps i, ss i)⟩ zs :=
  Proofs.infinite_translate f H env p qs ss zs init

/-- Completion means reaching skip. Buffer drainage remains a separate
predicate on the final state and can be imposed on either side. -/
theorem complete_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (zs : List (Control.Tick Thread E)) (s' : S) :
    ((program J).run H env).MTr (translate f p, s) zs (.skip, s') ↔
      ((program I).run (Control.restrict f H) env).MTr (p, s) zs (.skip, s') :=
  Proofs.complete_translate f H env p s zs s'

end Silmaril.Machine.MemInterface.V2.Sail.While

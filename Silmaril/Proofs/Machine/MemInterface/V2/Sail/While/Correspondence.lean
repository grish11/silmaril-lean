module

public import Silmaril.Machine.MemInterface.V2.Sail.While.Defs
import Silmaril.Semantics.While.Syntax.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.While.Proofs

open Silmaril.Semantics.While.Syntax (PCmd)
open Free (FreeI)
open Cslib

variable {I J : Interface.{0, 0}} {A B G E S : Type}

theorem adapt_bind (f : Interface.Hom I J) (a : FreeI I A) (k : A → FreeI I B) :
    adapt f (a >>= k) = (adapt f a >>= fun v => adapt f (k v)) := by
  let _ := MonadInterface.restrict (M := FreeI J) f
  exact FreeI.interp_bind a k

/-- Changing the handlers at leaves commutes with lowering a whole tree. -/
theorem translate_lower (f : Interface.Hom I J)
    (atom : A → FreeI I (Option Unit)) (guard : G → FreeI I (Option Bool)) (p : PCmd A G) :
    translate f (lower atom guard p) = lower (adapt f ∘ atom) (adapt f ∘ guard) p := by
  exact PCmd.map_comp atom guard (adapt f) (adapt f) p

theorem done_translate (f : Interface.Hom I J) (p : Code I) :
    done (translate f p) = done p := by
  cases p <;> rfl

/-- The scheduler selects exactly the translated move, including the
continuation for every target reply, at every residual control state. -/
theorem next_translate (f : Interface.Hom I J) (p : Code I) (t : Thread) :
    next (translate f p) t = (next p t).map f (translate f) := by
  induction p generalizing t with
  | skip => rfl
  | atom a =>
    cases a with
    | ret v => cases v <;> cases t <;> rfl
    | request c k => cases t <;> rfl
  | ite b p q _ _ =>
    cases b with
    | ret v =>
      cases v with
      | none => rfl
      | some b => cases b <;> cases t <;> rfl
    | request c k => cases t <;> rfl
  | whileDo b p _ => cases t <;> rfl
  | seq p q ih _ =>
    change next (.seq (translate f p) (translate f q)) t = _
    simp only [next, done_translate, ih]
    cases done p <;> cases next p t <;> cases t <;> rfl
  | par p q ih ih' =>
    change next (.par (translate f p) (translate f q)) t = _
    cases t with
    | nil =>
      simp only [next, done_translate]
      cases done p <;> cases done q <;> rfl
    | cons side ts =>
      cases side
      · simp only [next, ih]
        cases next p ts <;> rfl
      · simp only [next, ih']
        cases next q ts <;> rfl

/-- Exact successor image, even for adapters that identify commands. -/
theorem step_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (z : Control.Tick Thread E) (q : Code J) (s' : S) :
    ((program J).run H env).Tr (translate f p, s) z (q, s') ↔
      ∃ p', ((program I).run (Control.restrict f H) env).Tr (p, s) z (p', s') ∧
        translate f p' = q := by
  cases z with
  | env =>
    exact ⟨fun ⟨eq, hs⟩ => ⟨p, ⟨rfl, hs⟩, eq⟩, fun ⟨_, ⟨rfl, hs⟩, eq⟩ => ⟨eq, hs⟩⟩
  | silent t =>
    simp only [Control.Program.run, program, next_translate]
    cases next p t <;> simp [Move.map, and_comm]
  | effect t e =>
    simp only [Control.Program.run, program, next_translate]
    cases next p t with
    | blocked => simp [Move.map]
    | silent _ => simp [Move.map]
    | request c k =>
      constructor
      · rintro ⟨d, v, ⟨l, eq, hv⟩, hh⟩
        cases eq
        exact ⟨k (f.replyMap c v), ⟨c, _, ⟨k, rfl, rfl⟩, v, rfl, hh⟩, hv⟩
      · rintro ⟨a, ⟨d, v, ⟨l, eq, rfl⟩, w, rfl, hh⟩, hv⟩
        cases eq
        exact ⟨_, w, ⟨_, rfl, hv⟩, hh⟩

/-- Translate a run or lift it back with exactly the same observations and memory. -/
theorem finite_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (zs : List (Control.Tick Thread E))
    (q : Code J) (s' : S) :
    ((program J).run H env).MTr (translate f p, s) zs (q, s') ↔
      ∃ p', ((program I).run (Control.restrict f H) env).MTr (p, s) zs (p', s') ∧
        translate f p' = q := by
  induction zs generalizing p s with
  | nil => simp [and_comm]
  | cons z zs ih =>
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, ha, hb⟩ := LTS.MTr.cons_iff.mp h
      obtain ⟨v, hs, rfl⟩ := (step_translate ..).mp ha
      obtain ⟨w, ht, eq⟩ := (ih ..).mp hb
      exact ⟨w, .stepL hs ht, eq⟩
    · rintro ⟨w, h, eq⟩
      obtain ⟨⟨a, b⟩, ha, hb⟩ := LTS.MTr.cons_iff.mp h
      exact .stepL ((step_translate ..).mpr ⟨a, ha, rfl⟩) ((ih ..).mpr ⟨w, hb, eq⟩)

/-- A single coherent lift of the entire target execution. The same memory
stream is used on both sides, including all independently scheduled flushes. -/
theorem infinite_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (qs : ℕ → Code J) (ss : ℕ → S)
    (zs : ωSequence (Control.Tick Thread E)) (init : translate f p = qs 0) :
    ((program J).run H env).OmegaExecution ⟨fun i => (qs i, ss i)⟩ zs ↔
      ∃ ps : ℕ → Code I, ps 0 = p ∧ (∀ i, translate f (ps i) = qs i) ∧
        ((program I).run (Control.restrict f H) env).OmegaExecution
          ⟨fun i => (ps i, ss i)⟩ zs := by
  constructor
  · intro run
    let R (i : ℕ) := {a : Code I // translate f a = qs i}
    have advance (i : ℕ) (a : R i) :
        ∃ b : R (i + 1), ((program I).run (Control.restrict f H) env).Tr
          (a.val, ss i) (zs i) (b.val, ss (i + 1)) := by
      have h : ((program J).run H env).Tr (translate f a.val, ss i) (zs i)
          (qs (i + 1), ss (i + 1)) := by rw [a.property]; exact run i
      obtain ⟨b, hb, eq⟩ := (step_translate ..).mp h
      exact ⟨⟨b, eq⟩, hb⟩
    let path : (i : ℕ) → R i := Nat.rec ⟨p, init⟩ (fun i a => (advance i a).choose)
    exact ⟨fun i => (path i).val, rfl, fun i => (path i).property,
      fun i => (advance i (path i)).choose_spec⟩
  · rintro ⟨ps, _, eq, run⟩ i
    change ((program J).run H env).Tr (qs i, ss i) (zs i) (qs (i + 1), ss (i + 1))
    rw [← eq i]
    exact (step_translate ..).mpr ⟨ps (i + 1), run i, eq _⟩

/-- Completion means reaching skip. Buffer drainage remains a separate
predicate on the final state and can be imposed on either side. -/
theorem complete_translate (f : Interface.Hom I J) (H : Control.Handler J Thread E S)
    (env : S → S → Prop) (p : Code I) (s : S) (zs : List (Control.Tick Thread E)) (s' : S) :
    ((program J).run H env).MTr (translate f p, s) zs (.skip, s') ↔
      ((program I).run (Control.restrict f H) env).MTr (p, s) zs (.skip, s') := by
  rw [finite_translate]
  constructor
  · rintro ⟨q, h, eq⟩
    cases q <;> cases eq
    exact h
  · exact fun h => ⟨.skip, h, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.While.Proofs

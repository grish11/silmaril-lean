module

public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Defs
import Silmaril.X86.MemoryModel.Tso.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Visible.Proofs

open Control
open V2.X86 Silmaril.X86.MemoryModel.Tso
open Cslib (LTS)
open Relation (ReflTransGen)

variable {T Q S : Type} {P : Program x86Interface T Q}

section Projection

variable {step : S → XEvent T → S → Prop} {env : S → S → Prop}
variable {L : LTS (Q × S) (Tick T (XEvent T))}

-- Leave final propagation separate. This handles traces with no instructions.
private theorem project (pre : ∀ s a e b, env s a → step a e b → step s e b)
    {s u : S} {zs : List (Tick T (XEvent T))} (run : (memory step env).MTr s zs u) :
    ∃ a, Execution step s (events zs) a ∧ ReflTransGen env a u := by
  induction run with
  | refl => exact ⟨_, .nil _, .refl⟩
  | @stepL s z v zs u hz _ ih =>
    obtain ⟨a, h, hu⟩ := ih
    cases z with
    | silent _ => exact ⟨a, hz ▸ h, hu⟩
    | effect _ _ => exact ⟨a, .cons hz.2 h, hu⟩
    | env =>
      change ∃ a, Execution step s (events zs) a ∧ ReflTransGen env a u
      generalize events zs = es at h ⊢
      cases h with
      | nil => exact ⟨s, .nil _, hu.head hz⟩
      | cons hh ht => exact ⟨a, .cons (pre _ _ _ _ hz hh) ht, hu⟩

private theorem propagation (h : Factors L P.schedule (memory step env))
    (q : Q) {s u : S} (hu : ReflTransGen env s u) : Runs L (q, s) [] (q, u) := by
  induction hu using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl, rfl⟩
  | @head a c hs _ ih =>
    obtain ⟨zs, run, eq⟩ := ih
    exact ⟨.env :: zs, .stepL ((h (q, a) .env (q, c)).mpr ⟨rfl, hs⟩) run, eq⟩

-- Discard control-side propagation placeholders. Insert actual propagation
-- after the last control step. Private control cannot inspect memory.
private theorem synchronize (h : Factors L P.schedule (memory step env))
    {q q' : Q} {zs : List (Tick T (XEvent T))} (hc : P.schedule.MTr q zs q')
    {s a u : S} (hm : Execution step s (events zs) a) (hu : ReflTransGen env a u) :
    Runs L (q, s) (events zs) (q', u) := by
  induction hc generalizing s with
  | refl =>
    cases hm
    exact propagation h _ hu
  | @stepL q z p zs q' hz _ ih =>
    cases z with
    | env =>
      change q = p at hz
      subst q
      exact ih hm
    | silent t =>
      obtain ⟨ws, run, eq⟩ := ih hm
      exact ⟨.silent t :: ws, .stepL ((h _ _ (p, s)).mpr ⟨hz, rfl⟩) run, eq⟩
    | effect t e =>
      have ht : e.thread = t := by
        obtain ⟨_, _, _, obs⟩ := hz
        cases obs <;> rfl
      cases hm with
      | cons hs tail =>
        obtain ⟨ws, run, eq⟩ := ih tail
        exact ⟨.effect t e :: ws, .stepL ((h ..).mpr ⟨hz, ht, hs⟩) run,
          congrArg (List.cons e) eq⟩

private theorem visible_iff (h : Factors L P.schedule (memory step env))
    (pre : ∀ s a e b, env s a → step a e b → step s e b)
    (q q' : Q) (s u : S) (es : List (XEvent T)) :
    Runs L (q, s) es (q', u) ↔ Runs P.schedule q es q' ∧
      ∃ a, Execution step s es a ∧ ReflTransGen env a u := by
  constructor
  · rintro ⟨zs, run, rfl⟩
    obtain ⟨hc, hm⟩ := (h.finite ..).mp run
    exact ⟨⟨zs, hc, rfl⟩, project pre hm⟩
  · rintro ⟨⟨zs, hc, rfl⟩, a, hm, hu⟩
    exact synchronize h hc hm hu

end Projection

/-- At instruction granularity SC is exactly the intersection of the
control language with the byte machine's executions. -/
theorem sc_iff (P : Program x86Interface T Q) (q q' : Q) (s u : Mem) (es : List (XEvent T)) :
    Runs (P.run sc noEnv) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ Execution SCStep s es u := by
  rw [visible_iff (sc_factors P) (fun _ _ _ _ h => h.elim)]
  constructor
  · rintro ⟨hc, a, hm, hu⟩
    cases hu with
    | refl => exact ⟨hc, hm⟩
    | tail _ bad => exact bad.elim
  · exact fun ⟨hc, hm⟩ => ⟨hc, u, hm, .refl⟩

/-- TSO can propagate independently, even when the instruction word is empty. -/
theorem tso_iff [DecidableEq T] (P : Program x86Interface T Q) (q q' : Q)
    (s u : XState T) (es : List (XEvent T)) :
    Runs (P.run tso XFlush) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ ∃ a, Execution XWeakStep s es a ∧ XFlushes a u := by
  apply visible_iff (tso_factors P)
  rintro s a e b ha ⟨x, y, pre, instr, post⟩
  exact ⟨x, y, pre.head ha, instr, post⟩

/-- SC embeds into TSO with empty buffers at both endpoints. -/
theorem of_sc [DecidableEq T] {q q' : Q} {s u : Mem} {es : List (XEvent T)}
    (h : Runs (P.run sc noEnv) (q, s) es (q', u)) :
    Runs (P.run tso XFlush) (q, xembed s) es (q', xembed u) := by
  obtain ⟨hc, hm⟩ := (sc_iff ..).mp h
  exact (tso_iff ..).mpr ⟨hc, xembed u, of_sc_x hm, .refl⟩

private theorem absorb_post [DecidableEq T] {s a u : XState T} {es : List (XEvent T)}
    (hm : Execution XWeakStep s es a) (hu : XFlushes a u) (ne : es ≠ []) :
    Execution XWeakStep s es u := by
  induction hm with
  | nil => exact (ne rfl).elim
  | @cons s t a e es h tail ih =>
    cases es with
    | nil =>
      cases tail
      obtain ⟨x, y, pre, instr, post⟩ := h
      exact .cons ⟨x, y, pre, instr, post.trans hu⟩ (.nil _)
    | cons e' es' => exact .cons h (ih hu (by simp))

private theorem no_propagation [DecidableEq T] {s u : XState T}
    (hu : XFlushes s u) (empty : ∀ t, s.buffer t = []) : s = u := by
  induction hu using ReflTransGen.head_induction_on with
  | refl => rfl
  | head h _ _ =>
    cases h with
    | head _ _ _ _ first => simp [empty] at first

/-- The usual machine execution needs no trailing propagation witness for
nonempty instruction traces, or when all initial buffers are empty. -/
theorem tso_execution_iff [DecidableEq T] (P : Program x86Interface T Q) (q q' : Q)
    (s u : XState T) (es : List (XEvent T)) (h : es ≠ [] ∨ ∀ t, s.buffer t = []) :
    Runs (P.run tso XFlush) (q, s) es (q', u) ↔
      Runs P.schedule q es q' ∧ Execution XWeakStep s es u := by
  rw [tso_iff]
  constructor
  · rintro ⟨hc, a, hm, hu⟩
    refine ⟨hc, ?_⟩
    cases es with
    | cons _ _ => exact absorb_post hm hu (by simp)
    | nil =>
      cases hm
      have eq := no_propagation hu (h.resolve_left (by simp))
      exact eq ▸ .nil _
  · exact fun ⟨hc, hm⟩ => ⟨hc, u, hm, .refl⟩

private theorem single {step : S → XEvent T → S → Prop} {s u : S} {e : XEvent T} :
    Execution step s [e] u ↔ step s e u := by
  constructor
  · intro h
    cases h with
    | cons hs tail => cases tail; exact hs
  · exact fun h => .cons h (.nil _)

/-- Use `Factors.infinite` for the SC instruction stream. -/
theorem sc_instructions (P : Program x86Interface T Q) :
    Factors (instructions (P.run sc noEnv)) (instructions P.schedule) ⟨SCStep⟩ := by
  rintro ⟨q, s⟩ e ⟨p, u⟩
  exact (sc_iff P q p s u [e]).trans (and_congr_right fun _ => single)

/-- Use `Factors.infinite` for the TSO instruction stream. Each block has
an instruction, so no initial buffer restriction is needed. -/
theorem tso_instructions [DecidableEq T] (P : Program x86Interface T Q) :
    Factors (instructions (P.run tso XFlush)) (instructions P.schedule) ⟨XWeakStep⟩ := by
  rintro ⟨q, s⟩ e ⟨p, u⟩
  exact (tso_execution_iff P q p s u [e] (.inl (by simp))).trans
    (and_congr_right fun _ => single)

/-- Splitting and concatenating blocks gives both directions on one infinite
execution. A run with a silent infinite suffix has no such partition. -/
theorem productive_iff {E : Type} (L : LTS Q (Tick T E))
    (qs : Cslib.ωSequence Q) (es : Cslib.ωSequence E) :
    Productive L qs es ↔ (instructions L).OmegaExecution qs es := by
  constructor
  · rintro ⟨xs, zs, run, cut, _, mono, states, labels⟩ i
    have part := run.extract_mTr (mono.monotone (Nat.le_succ i))
    rw [states, states] at part
    exact ⟨_, part, labels i⟩
  · intro run
    have blocks (i : ℕ) : ∃ zs, L.MTr (qs i) zs (qs (i + 1)) ∧ events zs = [es i] := run i
    choose words paths labels using blocks
    let ws : Cslib.ωSequence (List (Tick T E)) := ⟨words⟩
    have pos (i : ℕ) : 0 < (ws i).length := by
      apply List.length_pos_iff.mpr
      intro eq
      have h : events (ws i) = [es i] := labels i
      rw [eq] at h
      cases h
    let _ : Inhabited (Tick T E) := ⟨.env⟩
    obtain ⟨xs, hx, states⟩ := LTS.OmegaExecution.flatten_mTr (μls := ws) paths pos
    refine ⟨xs, ws.flatten, hx, ws.cumLen, Cslib.ωSequence.cumLen_zero,
      Cslib.ωSequence.cumLen_strictMono pos, states, ?_⟩
    intro i
    rw [Cslib.ωSequence.extract_flatten pos]
    exact labels i

end Silmaril.Machine.MemInterface.V2.Sail.Visible.Proofs

module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Proofs

open Silmaril.Isotope.LambdaSSA.Semantics
open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T S : Type}

theorem call_iff (step : MemStep x86Config S) (op : MemOp x86Config)
    (arg : Val) (s : S) (v : Val) (s' : S) :
    instrMem x86Config x86_addrSize_pos step op arg s v s' ↔
      ∃ c r, Call op arg c r v ∧ step c s = (r, s') := by
  constructor
  · cases op with
    | load k sp =>
      rintro ⟨a, r, ha, hs, rfl⟩
      exact ⟨_, _, .load _ _ _ _ ha, hs⟩
    | store k sp =>
      rintro ⟨rfl, x, y, a, b, rfl, ha, hb, hs⟩
      exact ⟨_, _, .store _ _ _ _ _ ha hb, hs⟩
    | fence k =>
      rintro ⟨rfl, rfl, hs⟩
      exact ⟨_, _, .fence k, Prod.ext rfl hs⟩
  · rintro ⟨c, r, call, hs⟩
    cases call with
    | load k x a r ha => exact ⟨a, r, ha, hs, rfl⟩
    | store k x y a b ha hb => exact ⟨rfl, x, y, a, b, rfl, ha, hb, hs⟩
    | fence k => exact ⟨rfl, rfl, congrArg Prod.snd hs⟩

-- Invert LambdaSSA on the pure operand of each kind of binding.
private theorem decompose (q : Cursor) (t : T) (es : List (XEvent T)) (v : Val) :
    replay q t es v ↔ (q.result = some v ∧ es = []) ∨
      ∃ op arg rest w tail, q.next = some (op, arg, rest) ∧ instr t op arg es w tail ∧
        replay ⟨rest, extend q.env w⟩ t tail v := by
  obtain ⟨block, env⟩ := q
  cases block <;>
    simp [Cursor.next, Cursor.result, replay, MemBlock.toLambdaSSA]
  case yield =>
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact .var
  all_goals
    constructor
    · intro h
      cases h with
      | let₁ h tail =>
        cases h with
        | op operand hi =>
          cases operand
          first
          | exact ⟨_, _, hi, tail⟩
          | rename_i l r
            cases l; cases r
            exact ⟨_, _, hi, tail⟩
    · rintro ⟨_, _, hi, tail⟩
      first
      | exact .let₁ (.op .var hi) tail
      | exact .let₁ (.op (.pair .var .var) hi) tail
      | exact .let₁ (.op .unit hi) tail

private theorem replay_nil (q : Cursor) (t : T) (v : Val) :
    replay q t [] v ↔ q.result = some v := by
  rw [decompose]
  simp [instr]

private theorem replay_cons (q : Cursor) (t : T) (e : XEvent T) (es : List (XEvent T)) (v : Val) :
    replay q t (e :: es) v ↔
      ∃ q' c r, thread.issue q t c r q' ∧ Control.Observes t c r e ∧ replay q' t es v := by
  rw [decompose]
  constructor
  · rintro (⟨_, h⟩ | ⟨op, arg, rest, w, tail, hn, ⟨c, r, ev, hc, ho, he⟩, h⟩)
    · cases h
    · cases he
      exact ⟨_, c, r, ⟨op, arg, rest, w, hn, hc, rfl⟩, ho, h⟩
  · rintro ⟨q', c, r, ⟨op, arg, rest, w, hn, hc, rfl⟩, ho, h⟩
    exact .inr ⟨op, arg, rest, w, es, hn, ⟨c, r, e, hc, ho, rfl⟩, h⟩

variable [DecidableEq T]

private theorem project {q q' : T → Cursor} {v : T → Val}
    {zs : List (Control.Tick T (XEvent T))}
    (run : program.schedule.MTr q zs q') (done : finished q' v) :
    evaluates q (Visible.events zs) v := by
  induction run with
  | refl => exact fun t => (replay_nil ..).mpr (done t)
  | @stepL x z y zs q' hz _ ih =>
    cases z with
    | silent _ => exact hz.1.elim
    | env =>
      change x = y at hz
      subst x
      exact ih done
    | effect t e =>
      obtain ⟨c, r, ⟨issue, frame⟩, obs⟩ := hz
      have ht : e.thread = t := by cases obs <;> rfl
      intro u
      by_cases hu : u = t
      · subst u
        simp only [Visible.events, List.filter_cons, ht, decide_true, ↓reduceIte]
        exact (replay_cons ..).mpr ⟨_, c, r, issue, obs, ih done t⟩
      · simpa [Visible.events, ht, Ne.symm hu, frame u hu] using ih done u

private theorem assemble (q : T → Cursor) (es : List (XEvent T)) (v : T → Val)
    (h : evaluates q es v) :
    ∃ q', Visible.Runs program.schedule q es q' ∧ finished q' v := by
  induction es generalizing q with
  | nil => exact ⟨q, ⟨[], .refl, rfl⟩, fun t => (replay_nil ..).mp (h t)⟩
  | cons e es ih =>
    have he := h e.thread
    simp only [List.filter_cons, decide_true, ↓reduceIte] at he
    obtain ⟨a, c, r, issue, obs, rest⟩ := (replay_cons ..).mp he
    let y := Function.update q e.thread a
    have hz : program.schedule.Tr q (.effect e.thread e) y :=
      ⟨c, r, ⟨by simpa [y] using issue, fun u hu => Function.update_of_ne hu ..⟩, obs⟩
    have hr : evaluates y es v := by
      intro t
      by_cases ht : t = e.thread
      · subst t; simpa [y] using rest
      · simpa [y, ht, Ne.symm ht] using h t
    obtain ⟨q', ⟨zs, run, eq⟩, done⟩ := ih y hr
    exact ⟨q', ⟨.effect e.thread e :: zs, .stepL hz run, congrArg (List.cons e) eq⟩, done⟩

theorem schedule_iff (q : T → Cursor) (es : List (XEvent T)) (v : T → Val) :
    (∃ q', Visible.Runs program.schedule q es q' ∧ finished q' v) ↔ evaluates q es v := by
  constructor
  · rintro ⟨q', ⟨zs, run, rfl⟩, done⟩
    exact project run done
  · exact assemble q es v

end Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Proofs

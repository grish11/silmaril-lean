module

import Silmaril.Semantics.PwT.Thms

/-! Client checks for the public PwT API. The valuation examples concern R4
alone. They make no assertion of label consistency or program membership. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def r : Reg := ⟨2, by decide⟩
private def store : Action := ⟨.store .plain .release x 1, initThread⟩
private def load : Action := ⟨.load false .acquire x 2, initThread⟩

example : Event.fresh [] = 1 ∧ Event.fresh [0, 7, 7, 2] = 8 := by decide
example : store.blocks load ∧ ¬ store.matchesRead load ∧ store.cohDelays load := by decide
example : ¬ store.isRelease ∧ ¬ Mode.acquire.le .release := by decide
example : (Action.defaultAction.overlaps ⟨.fence .sc, initThread⟩) := by decide

private def w : World := ⟨fun _ => 2, fun _ => 1, fun _ => 2, fun _ => true⟩
private def post := Formula.eqEE (.reg r) (.val 1)

-- Enabled read labelled 1. The old location value 2 can satisfy only
-- the independent antecedent. The substituted postcondition is false.
private def read (D : EventSet) [DecidablePred D] : Formula :=
  readPT [0] r x (fun _ => 1) (fun _ => .tt) D r post

example : (read (· = 0)).eval w = true := by decide
example : (read (· = 1)).eval w = false := by decide
example : (read (· = 0)).eval (w.setQ x false) = false := by decide
example : (readPT [0] r x (fun _ => 1) (fun _ => .ff) (· = 0) r post).eval w = true :=
  by decide

-- W4 must not substitute the stored value into the inserted Q formula.
example : (writePT x (.val 1) (.eqLE x (.val 2)) (.q x)).eval w = true := by decide

-- The rightmost pair is substituted first.
example : (Formula.eqEE (.ereg 0) (.val 2)).substERegValList [(0, 1), (0, 2)] =
    .eqEE (.val 2) (.val 2) := by decide

variable (S : Family) (dep : Event → Event → Prop) (a b : Event → Formula)

example : seqPre [0] [1] (fun _ => load) dep a b S 1 =
    Formula.ff.disj (S (· ∈ [0]) (b 1)) := rfl

example : seqPre [0] [0] (fun _ => store) dep a b S 0 =
    (a 0).disj (S (fun d => dep d 0) (b 0)) := rfl

example : seqPre [0] [1] (fun _ => store) dep a b S 2 = Formula.tt := rfl

example : IsPT (readPT [0, 0] r x (fun _ => 1) (fun _ => .tt) (· = 0) r) :=
  pt_read _ _ _ _ _ _ _ (by simp [Exclusive])

end Silmaril.Semantics.PwT

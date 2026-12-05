module

public import Silmaril.Proofs.Computability.Pds.Store.Cands

/-!
# The counted rule list, driven on the machine

A system is a counted list of rules. This module runs every one of them against the **same frozen
edge store**, on the same `FinTM2`: one turn a rule, the candidate records each rule's serializer
writes prepended to an accumulator the frame carries, and the list's own unary count saying when
to stop.

Three things make the turn work without Lean's help. The rule's **own** target count says where
the rule's bytes end — no separator is inserted between rules, and the boundary is found by the
machine that ran the rule. The driver's own **mark** stands between the rules still to run and the
accumulator, so the accumulator is reachable without knowing how long the rules are. And the
identity accumulator each rule's fold starts from is **written on the machine**, one clear bit per
declaration record, as those records go back on the frame.

What the run halts with is the system's candidate store: exactly `Saturation.satCandidates`'
edges, member for member.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## The steps the driver's own turn takes -/

theorem step_dv3 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv3 w s)
      = some (wcfg .dv4 { w with sym := (s .cand).head? }
          (Function.update s .cand (s .cand).tail)) := by
  show some (TM2.stepAux (wProgram .dv3) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_dv4_u (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.u :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .dv5 { w with sym := some (WSym.tok Tok.u) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The list is spent**: the count's terminator goes back, so the record store keeps its shape,
and the driver finishes without reading a rule. -/
theorem step_dv4_s (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .df0 { w with sym := some (WSym.tok Tok.s) } s) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some (WSym.tok Tok.u)) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_dv13 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv13 w s)
      = some (wcfg .dv14 w (Function.update (Function.update s .cand (WSym.ssep :: s .cand))
          .str (WSym.sep :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv13) w s) = _
  simp only [wProgram, TM2.stepAux,
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_nil (w : WSt) (s : WStk → List WSym) (h : s .sbk = []) :
    TM2.step wProgram (wcfg .dv14 w s) = some (wcfg .lp0 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- A record's separator: that declaration's own clear bit of the identity accumulator. -/
theorem step_dv14_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .sbk = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some WSym.sep }
          (Function.update (Function.update (Function.update s .sbk xs) .cand
            (WSym.sep :: s .cand)) .str (WSym.tok Tok.u :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_tok (w : WSt) (s : WStk → List WSym) (t : Tok) (xs : List WSym)
    (h : s .sbk = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some (WSym.tok t) }
          (Function.update (Function.update s .sbk xs) .cand (WSym.tok t :: s .cand))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  have hb : ((some (WSym.tok t) == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact fun hc => by simp at hc
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk)]
  rfl

end Silmaril.Proofs.Computability.Pds.Store

end

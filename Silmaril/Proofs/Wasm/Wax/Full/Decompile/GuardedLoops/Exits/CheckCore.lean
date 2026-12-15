module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.CoreLocals
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.CoreCheck

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Silmaril.Wasm.Validation
open GuardedLoops.Slots (idx start)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (lt32 locals)

attribute [local cbv_opaque] locals
set_option maxRecDepth 8192

private theorem blockOK {r ls ts us ws}
    (h : checkSeq atomC tyOkC (ctx r ([] :: ls)) [] false (some []) ts = some ([], [], 0))
    (g : checkSeq atomC tyOkC (ctx r ls) [] false (some []) us = some ([], ws, 0)) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (.block .empty ts :: us) = some ([], ws, 0) := by
  conv at h => lhs; cbv
  conv at g => lhs; cbv
  cbv
  erw [h]
  cbv
  erw [g]
  cbv

private theorem checkCore {r c n ls t} (p : Tree) (g : Scoped n p) (h : Within r c p.layout)
    (hf : 2 + r ≤ 2 ^ 32) (hd : largestAt t p < 2 ^ 32) (e : Targets t n ls) (b : ls[1]? = some []) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (instructionsAt t c p) =
      some ([], writes c p.layout, 0) := by
  induction p generalizing c n ls t with
  | exit i => exact base ls _ _ _ hd (e i g) b h.active hf
  | op a p ih => exact pairOK ls _ _ _ h.pair.1 h.pair.2 hf (ih g h.op hd e b)
  | nest q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    have inner := iq g.1 h.inner hd.1 (wrappedTargets e) rfl
    exact blockOK (child ([] :: ls) _ _ h.active hf inner (allowed h.inner _) (by rfl))
      (ip g.2 h.rest hd.2 e b)
  | bare q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    have inner := iq g.1 h.inner hd.1 (bareTargets e) rfl
    exact child ls _ _ h.active hf inner (allowed h.inner _) (ip g.2 h.rest hd.2 e b)

attribute [local cbv_opaque] instructionsAt Tree.layout count writes localsCheck?
attribute [local cbv_eval] Std.Legacy.Range.forIn_eq_forIn_range'
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem expressionOK (xs : Tree) (g : Scoped 1 xs) (hf : Limits xs) :
    exprC { Slots.ctx (count xs.layout) with labels := [[]] }
      [(Silmaril.Wasm.Instr.block .empty [.loop .empty [.localGet (idx 0), .if_ .empty (instructions start xs) []]]),
        .localGet (idx 0), .localSet (idx 1)] [] = true := by
  unfold Slots.ctx
  rw [two]
  have h := checkCore xs g (whole xs.layout) hf.1 hf.2 initialVoid rfl
  unfold ctx Slots.ctx at h
  rw [two] at h
  conv at h => lhs; cbv
  cbv
  erw [h]
  simp only
  have ok := allowed (whole xs.layout) [[],[],[]]
  change localsOk { Slots.ctx (count xs.layout) with labels := [[], [], []] } _ = true at ok
  unfold Slots.ctx at ok
  rw [two] at ok
  conv at ok => lhs; arg 1; cbv
  erw [ok]
  cbv

theorem validated (xs : Tree) (g : Scoped 1 xs) (hf : Limits xs) :
    (Silmaril.Wasm.Validation.validate? (core xs)).isSome := by
  have d := declared (count xs.layout)
  conv at d => intro c; lhs; cbv
  cbv
  erw [d]
  simp only
  have he := expressionOK xs g hf
  unfold Slots.ctx at he
  rw [two] at he
  erw [he]
  cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

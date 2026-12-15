module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.CoreLocals

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

section

open Silmaril.Wasm.Validation
open GuardedLoops.Slots (Cursor edge advance leave start)

/-- The Core checker keeps the direct writes of this arm; nested frames check their own. -/
def writes (c : Cursor) : Plan → List Nat
  | .exit => [c.active]
  | .op a p => (edge c a).2 :: writes (advance c a) p
  | .child q p => writes (leave c (finish c q)) p

theorem allowed {r c p} (h : Within r c p) (ls : List (List CValType)) :
    localsOk (ctx r ls) (writes c p) = true := by
  induction p generalizing c with
  | exit => simp [writes, localsOk, ctx, Slots.ctx, Slots.loc h.active]
  | op a p ih =>
    have more := ih h.op
    unfold localsOk at *
    rw [writes, List.all_cons, more]
    simp [ctx, Slots.ctx, Slots.loc h.pair.2]
  | child q p _ ip => exact ip h.rest

theorem seq {r c p} (h : Within r c p) (hf : 2 + r ≤ 2 ^ 32) (ls : List (List CValType))
    (d : Nat) (hd : d + 2 * depth p < 2 ^ 32) (e : ls[d]? = some []) (b : ls[1]? = some []) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (coreArm c d p) = some ([], writes c p, 0) := by
  induction p generalizing c d ls with
  | exit => exact base ls _ _ d (by omega) e b h.active hf
  | op a p ih => exact pairOK ls _ _ _ h.pair.1 h.pair.2 hf (ih h.op ls d hd e b)
  | child q p iq ip =>
    simp only [depth] at hd
    exact child ls _ _ h.active hf
      (iq h.inner ([] :: [] :: ls) (d + 2) (by omega) (by simpa using e) rfl)
      (allowed h.inner _) (ip h.rest ls d (by omega) e b)

end

section

open Silmaril.Wasm.Validation
open GuardedLoops.Slots (idx start)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (lt32 locals)

private theorem declared (r : Nat) (c : Context) :
    localsCheck? tyOkC c (List.replicate r RoundTrip.i32) = some (List.replicate r lt32) := by
  have h : localCheck? tyOkC c RoundTrip.i32 = some lt32 := by cbv
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, localsCheck?, h, ih]

private theorem two (r : Nat) : locals r = lt32 :: lt32 :: List.replicate r lt32 := by
  rw [locals, Nat.add_comm]; rfl

attribute [local cbv_opaque] coreArm count writes localsCheck?
attribute [local cbv_eval] Std.Legacy.Range.forIn_eq_forIn_range'
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem expressionOK (xs : Plan) (hf : Fits xs) :
    exprC { Slots.ctx (count xs) with labels := [[]] }
      [(Silmaril.Wasm.Instr.block .empty [.loop .empty [.localGet (idx 0), .if_ .empty (coreArm start 2 xs) []]]),
        .localGet (idx 0), .localSet (idx 1)] [] = true := by
  unfold Slots.ctx
  rw [two]
  have h := seq (whole xs) hf.1 [[],[],[],[]] 2 hf.2 rfl rfl
  unfold ctx Slots.ctx at h
  rw [two] at h
  conv at h => lhs; cbv
  cbv
  erw [h]
  simp only
  have ok := allowed (whole xs) [[],[],[]]
  change localsOk { Slots.ctx (count xs) with labels := [[], [], []] } _ = true at ok
  unfold Slots.ctx at ok
  rw [two] at ok
  conv at ok => lhs; arg 1; cbv
  erw [ok]
  cbv

theorem validated (xs : Plan) (hf : Fits xs) :
    (Silmaril.Wasm.Validation.validate? (moduleCore xs)).isSome := by
  have d := declared (count xs)
  conv at d => intro c; lhs; cbv
  cbv
  erw [d]
  simp only
  have he := expressionOK xs hf
  unfold Slots.ctx at he
  rw [two] at he
  erw [he]
  cbv

end

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

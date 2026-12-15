module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Slots

open GuardedLoops.Slots
open Silmaril.Wasm.Validation

def lt32 : LocalType := ⟨.set, .i32⟩
def locals (r : Nat) : List LocalType := List.replicate (2 + r) lt32

def ctx (r : Nat) : Context :=
  let sig := Ty.defn (.group (.cons (.sub true .nil (.func (.cons .i32 (.cons .i32 .nil)) .nil)) .nil)) 0
  { types := [sig], funcs := [sig], locals := locals r,
    labels := [[], [], [], []], return_ := some [] }

theorem loc {r i : Nat} (h : i < 2 + r) : (locals r)[i]? = some lt32 := by simp [locals, h]

theorem same (r i : Nat) : (locals r).set i lt32 = locals r := List.set_replicate_self

theorem pack {i : Nat} (h : i < 2 ^ 32) : idx i = ⟨⟨i, h⟩⟩ := by
  unfold idx; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt h

end Slots

section

open Silmaril.Wasm.Validation

open GuardedLoops.Slots (idx corePair)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (locals pack loc same)

def ctx (r : Nat) (ls : List (List CValType)) : Context := { Slots.ctx r with labels := ls }

attribute [local cbv_opaque] locals checkSeq idx
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem pairOK (ls : List (List CValType)) (r a b : Nat) (ha : a < 2 + r) (hb : b < 2 + r) (hf : 2 + r ≤ 2 ^ 32)
    {ts : List Silmaril.Wasm.Instr} {zs : List Nat}
    (ih : checkSeq atomC tyOkC (ctx r ls) [] false (some []) ts = some ([], zs, 0)) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (corePair (a, b) ++ ts) =
      some ([], b :: zs, 0) := by
  have ia := pack (Nat.lt_of_lt_of_le ha hf)
  have ib := pack (Nat.lt_of_lt_of_le hb hf)
  have ga := loc ha
  have gb := loc hb
  have sb := same r b
  conv at ga => lhs; cbv
  conv at gb => lhs; cbv
  conv at sb => lhs; cbv
  simp only [corePair, List.cons_append, List.nil_append]
  rw [ia, ib]
  rw [checkSeq]
  cbv
  erw [ga]
  cbv
  rw [checkSeq]
  repeat' (cbv; first | erw [gb] | erw [sb])
  cbv
  erw [ih]
  rfl

end

section

open Silmaril.Wasm.Validation

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (locals pack loc)
attribute [local cbv_opaque] locals
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem base (ls : List (List CValType)) (r a d : Nat) (hd : d < 2 ^ 32)
    (e : ls[d]? = some []) (b : ls[1]? = some []) (ha : a < 2 + r) (hf : 2 + r ≤ 2 ^ 32) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (tailCode a d) = some ([], [a], 0) := by
  have j : labelIdx d = ⟨⟨d, hd⟩⟩ := by
    unfold labelIdx; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hd
  unfold tailCode
  rw [j]
  rw [pack (Nat.lt_of_lt_of_le ha hf)]
  have ga := loc ha
  have gk := loc (r := r) (i := 1) (by omega)
  conv at ga => lhs; cbv
  conv at gk => lhs; cbv
  conv at e => lhs; cbv
  conv at b => lhs; cbv
  repeat' (cbv; first | erw [ga] | erw [gk] | erw [e] | erw [b])
  cbv

theorem child (ls : List (List CValType)) (r a : Nat) (ha : a < 2 + r) (hf : 2 + r ≤ 2 ^ 32)
    {ts us : List Silmaril.Wasm.Instr} {zs ws : List Nat}
    (h : checkSeq atomC tyOkC (ctx r ([] :: [] :: ls)) [] false (some []) ts = some ([], zs, 0))
    (ok : localsOk (ctx r ([] :: ls)) zs = true)
    (next : checkSeq atomC tyOkC (ctx r ls) [] false (some []) us = some ([], ws, 0)) :
    checkSeq atomC tyOkC (ctx r ls) [] false (some []) (GuardedLoops.frame a ts :: us) = some ([], ws, 0) := by
  unfold GuardedLoops.frame
  rw [pack (Nat.lt_of_lt_of_le ha hf)]
  have ga := loc ha
  conv at ga => lhs; cbv
  conv at h => lhs; cbv
  conv at next => lhs; cbv
  conv at ok => lhs; arg 1; cbv
  cbv
  erw [ga]
  cbv
  erw [h]
  simp only
  erw [ok]
  cbv
  erw [next]
  cbv

end

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

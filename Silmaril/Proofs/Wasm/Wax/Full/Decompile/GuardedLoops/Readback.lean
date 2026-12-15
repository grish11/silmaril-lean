module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Labels
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Maps
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Silmaril.Wasm.Wax.Full.Binary.Decode
open GuardedLoops.Slots (pair)

private theorem armFit {r c d} (p : Plan) (h : Within r c p) (hf : 2 + r ≤ 2 ^ 32)
    (hd : d + 2 * depth p < 2 ^ 32) : Fits.instrs (arm c d p) := by
  have active := Nat.lt_of_lt_of_le h.active hf
  induction p generalizing c d with
  | exit => simp [arm, terminal, Fits.instrs, Fits.instr]; omega
  | op a p ih =>
    simp only [arm, pair, id_eq, List.cons_append, List.nil_append, Fits.instrs, Fits.instr]
    exact ⟨Nat.lt_of_lt_of_le h.pair.1 hf, Nat.lt_of_lt_of_le h.pair.2 hf,
      ih h.op hd (Nat.lt_of_lt_of_le h.op.active hf)⟩
  | child q p iq ip =>
    simp only [depth] at hd
    have inner := iq (d := d + 2) h.inner (by omega) active
    have rest := ip (d := d) h.rest (by omega) active
    simp [arm, wrap, Fits.instrs, Fits.instr, Fits.blockType, inner, rest]
    omega

private theorem readerFits (p : Plan) (hf : GuardedLoops.Fits p) (lim : count p ≤ 50000) : Fits.module (target p) := by
  constructor <;> simp [target, Fits.recType, Fits.subType,
    Fits.compType, Fits.funcType, Fits.valType]
  simp [GuardedLoops.code, wrap, Fits.instrs, Fits.instr, Fits.blockType,
    armFit p (whole p) hf.1 hf.2, maxLocals, lim]

private theorem normalized {p o} (h : Produced p o) : Norm.metadata o = o.metadata := by
  obtain ⟨x, ts, _, ht, rfl⟩ := h
  have ord := (ordered ht).1
  simp [GuardedLoops.output, Norm.metadata, Norm.names, Norm.code, sortByIdx]
  constructor <;> apply List.mergeSort_of_pairwise
  · exact (sorted _).imp (fun hh => by simpa using Nat.le_of_lt hh)
  · exact ord.imp (fun hh => by simpa using Nat.le_of_lt hh)

theorem readWax {p o} (shape : o = plainOutput p ∨ Produced p o)
    (hf : GuardedLoops.Fits p) (lim : count p ≤ 50000) {b : ByteArray}
    (h : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧ d.output = o ∧ d.extras = [] ∧ d.outside = [] ∧ d.normalized = [] := by
  have fields : o.payload = target p ∧ o.metadata.code = [] ∧ o.encoding = {} := by
    rcases shape with rfl | ⟨_, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨t, code, enc⟩ := fields
  have norm : Norm.metadata o = o.metadata := by
    rcases shape with rfl | ht
    · simp [plainOutput, Norm.metadata, Norm.names, Norm.code, sortByIdx]
    · exact normalized ht
  obtain ⟨d, hd, hp, hm, he, ho, hn, hx⟩ := decodeModule_outputBytes_meta o
    (t ▸ readerFits p hf lim) code (by simp [enc]) (by simp [enc]) h
  have types : o.payload.types.map Norm.recType = o.payload.types := by rw [t]; cbv
  have encoding : Norm.encoding o.payload.imports.length o.encoding = o.encoding := by rw [t, enc]; cbv
  rw [types] at hp
  rw [norm] at hm
  rw [encoding] at he
  exact ⟨d, hd, by rw [show d.output = ⟨_, _, _⟩ from rfl, hp, hm, he], hx, ho, hn⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

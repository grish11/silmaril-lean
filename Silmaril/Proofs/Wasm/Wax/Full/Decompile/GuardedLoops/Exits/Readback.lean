module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Metadata
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Range
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Maps
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
import Silmaril.Wasm.Binary.Core.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full.Binary.Decode
open GuardedLoops.Slots (pair)

private theorem bodyFit {r c t} (p : Tree) (h : Within r c p.layout) (hf : 2 + r ≤ 2 ^ 32)
    (hd : largestAt t p < 2 ^ 32) : Fits.instrs (numericAt t c p) := by
  induction p generalizing t c with
  | step =>
    have := h.active
    simp [numericAt, updateOnly, Fits.instrs, Fits.instr]; omega
  | exit i =>
    have := h.active
    simp only [largestAt] at hd
    simp [numericAt, terminal, Fits.instrs, Fits.instr]; omega
  | before i p ih =>
    simp only [largestAt, max_lt_iff] at hd
    exact ⟨by change 1 < 2 ^ 32; decide, hd.1, ih h hd.2⟩
  | op a p ih =>
    simp only [numericAt, pair, id_eq, List.cons_append, List.nil_append, Fits.instrs, Fits.instr]
    exact ⟨Nat.lt_of_lt_of_le h.pair.1 hf, Nat.lt_of_lt_of_le h.pair.2 hf, ih h.op hd⟩
  | nest q p iq ip | bare q p iq ip =>
    simp only [largestAt, max_lt_iff] at hd
    have := h.active
    simp [numericAt, enclose, wrap, Fits.instrs, Fits.instr, Fits.blockType, iq h.inner hd.1, ip h.rest hd.2]
    omega

private theorem readerFits (w : Root) (p : Tree) (hf : Limits p) (lim : count p.layout ≤ 50000) :
    Fits.module (payload p w) := by
  constructor <;> simp [payload, target, Fits.recType, Fits.subType, Fits.compType, Fits.funcType, Fits.valType]
  cases w <;> simp [codeOf, enclose, wrap, Fits.instrs, Fits.instr, Fits.blockType, bodyFit p (whole p.layout) hf.1 hf.2, maxLocals, lim]

private theorem normal {w : Root} {nm p c x ts} (ht : Printed (w.names nm) c x p ts) :
    Norm.metadata (resolved p nm x ts w) = (resolved p nm x ts w).metadata := by
  simp [resolved, Norm.metadata, Norm.names, Norm.code, sortByIdx]
  constructor <;> apply List.mergeSort_of_pairwise
  · exact (Wire.sorted _).imp (fun hh => by simpa using Nat.le_of_lt hh)
  · exact (ordered ht).1.imp (fun hh => by simpa using Nat.le_of_lt hh)

theorem certify {w : Root} {p b} (hf : Limits p) {o : Target.Output}
    (form : o = { payload := payload p w } ∨ ∃ nm x ts,
      Printed (w.names nm) GuardedLoops.Slots.start x p ts ∧ o = resolved p nm x ts w)
    (write : Binary.outputBytes o = .ok b) (enc : Silmaril.Wasm.Binary.Core.Encodes b.data.toList (core p w)) :
    GuardedLoops.Exits.Encoded p o b w := by
  have limit := (Silmaril.Wasm.Binary.Core.decode?_of_encodes enc).1
  refine ⟨write, enc, by simpa [Silmaril.Wasm.Binary.Core.WithinLocalsLimit, core,
    Silmaril.Wasm.Binary.Core.Decode.maxLocals] using limit, ?_⟩
  intro lim
  have fields : o.payload = payload p w ∧ o.metadata.code = [] ∧ o.encoding = {} ∧ Norm.metadata o = o.metadata := by
    rcases form with rfl | ⟨_, _, _, ht, rfl⟩
    · simp [Norm.metadata, Norm.names, Norm.code, sortByIdx]
    · exact ⟨rfl, rfl, rfl, normal ht⟩
  obtain ⟨t, code, flags, norm⟩ := fields
  obtain ⟨d, hd, hp, hm, he, ho, hn, hx⟩ := decodeModule_outputBytes_meta o
    (t ▸ readerFits w p hf lim) code (by simp [flags]) (by simp [flags]) write
  have types : o.payload.types.map Norm.recType = o.payload.types := by rw [t]; cbv
  have encoding : Norm.encoding o.payload.imports.length o.encoding = o.encoding := by rw [t, flags]; cbv
  rw [types] at hp
  rw [norm] at hm
  rw [encoding] at he
  exact ⟨d, hd, by rw [show d.output = ⟨_, _, _⟩ from rfl, hp, hm, he], hx, ho, hn⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

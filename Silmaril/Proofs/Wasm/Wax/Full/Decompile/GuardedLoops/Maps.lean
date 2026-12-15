module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Bytes
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Labels

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Wire
open Binary MultiFnFrame
open GuardedLoops.Slots (localNames)

theorem byteLength (b : ByteArray) : b.toList.length = b.size := by
  have aux (i : Nat) (acc : List UInt8) :
      (ByteArray.toList.loop b i acc).length = b.size - i + acc.length := by
    fun_induction ByteArray.toList.loop b i acc <;> simp_all; omega
  simpa only [ByteArray.toList, Nat.sub_zero, List.length_nil, Nat.add_zero] using aux 0 []

private def entry (p : Nat × String) := uleb p.1 ++ uleb p.2.toUTF8.size ++ p.2.toUTF8.toList

private theorem dominates (l : List (Nat × String)) :
    2 * l.length ≤ (l.flatMap entry).length ∧ ∀ p ∈ l, p.2.toUTF8.size ≤ (l.flatMap entry).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have pos : 0 < (uleb p.1).length := by rw [uleb]; split <;> simp
    have prefixLen : 0 < (uleb p.2.toUTF8.size).length := by rw [uleb]; split <;> simp
    have size : (entry p).length = (uleb p.1).length + (uleb p.2.toUTF8.size).length + p.2.toUTF8.size := by
      simp only [entry, List.length_append, byteLength]
    simp only [List.length_cons, List.flatMap_cons, List.length_append, List.mem_cons, size]
    constructor
    · have := ih.1; omega
    · intro q h
      rcases h with rfl | hm
      · omega
      · have := ih.2 q hm; omega

theorem indirect (l : List (Nat × String)) (hs : l.Pairwise fun a b => a.1 < b.1)
    (hi : ∀ p ∈ l, p.1 < 2 * l.length) (h : (indirectMapBytes [(0, l)]).length < 2 ^ 32) :
    IndirectMapOk [(0, l)] := by
  have size : (nameMapBytes l).length < 2 ^ 32 := by
    simp [indirectMapBytes, vecBytes] at h
    omega
  have small : (l.flatMap entry).length < 2 ^ 32 := by
    change (uleb l.length ++ l.flatMap entry).length < 2 ^ 32 at size
    rw [List.length_append] at size
    omega
  have len := Nat.lt_of_le_of_lt (dominates l).1 small
  refine ⟨by simp, by simp, ?_, h⟩
  simp
  exact ⟨hs, by omega, fun p hp => ⟨Nat.lt_trans (hi p hp) len, Nat.lt_of_le_of_lt ((dominates l).2 p hp) small⟩, size⟩

theorem sorted (r : Nat) : (localNames r).Pairwise fun a b => a.1 < b.1 := by
  rw [localNames, List.pairwise_map]
  exact List.pairwise_lt_range

theorem namesOk {p c x ts} (ht : TextArm c x p ts) (hn : NamesFit (GuardedLoops.output p x ts)) :
    NamesOk (GuardedLoops.output p x ts).metadata.names := by
  have ord := ordered ht
  simp [NamesFit, names, GuardedLoops.output, nameContentBytes, indirectSubBytes] at hn
  constructor
  · simp [GuardedLoops.output]
    constructor <;> constructor <;> simp <;> cbv
  · simp [GuardedLoops.output]
    refine ⟨indirect _ (sorted _) ?_ (by omega), indirect _ ord.1 ord.2 (by omega), ?_⟩
    · simp [localNames]; omega
    · constructor <;> simp; cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

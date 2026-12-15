module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

open Silmaril.Wasm.Wax.Full Binary.MultiFnFrame

private theorem nonempty (n) : 1 ≤ (Binary.uleb n).length := by
  rw [Binary.uleb]; split <;> simp

/-- Each encoded index occupies at least one byte, even for empty names. -/
private theorem count (xs : List (Nat × String)) : xs.length ≤ (nameMapBytes xs).length := by
  let entry := fun p : Nat × String => Binary.uleb p.1 ++ Binary.uleb p.2.toUTF8.size ++ p.2.toUTF8.toList
  have h : xs.length ≤ (xs.flatMap entry).length := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have e : 1 ≤ (entry a).length := by
        have := nonempty a.1
        simp only [entry, List.length_append]; omega
      simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega
  change xs.length ≤ (Binary.uleb xs.length ++ xs.flatMap entry).length
  rw [List.length_append]; omega

private theorem of_size (g : Nat → String) (n : Nat)
    (h : (nameMapBytes ((List.range n).map fun k => (k, g k))).length < 2 ^ 32) :
    NameMapOk ((List.range n).map fun k => (k, g k)) := by
  have := count ((List.range n).map fun k => (k, g k))
  simp only [List.length_map, List.length_range] at this
  exact nameMapOk_range (by omega) h

theorem direct (g : Nat → String) (n : Nat) (tag : UInt8)
    (h : (nameSubBytes tag ((List.range n).map fun k => (k, g k))).length < 2 ^ 32) :
    NameMapOk ((List.range n).map fun k => (k, g k)) := by
  by_cases e : (List.range n).map (fun k => (k, g k)) = []
  · rw [e]; exact nameMapOk_nil
  · exact of_size g n (Nat.lt_of_le_of_lt (nameMap_le_sub e) h)

theorem indirect (g : Nat → String) (n : Nat) (tag : UInt8)
    (h : (indirectSubBytes tag [(0, (List.range n).map fun k => (k, g k))]).length < 2 ^ 32) :
    IndirectMapOk [(0, (List.range n).map fun k => (k, g k))] := by
  let l := (List.range n).map fun k => (k, g k)
  have size : (indirectMapBytes [(0, l)]).length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (indirectMap_le_sub (by simp)) h
  have ok := of_size g n (Nat.lt_of_le_of_lt (inner_le_map (p := (0, l)) (by simp)) size)
  exact ⟨by simp, by simp, by simpa using ok, size⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

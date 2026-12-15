module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteLocals
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.ExportThms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody
open Frame.Wire Binary.MultiFnFrame

private theorem digits (cs : List Char) (h : ∀ c ∈ cs, c.isDigit) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := (Char.isDigit_iff_toNat.mp (h c (by simp))).2
    have he : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (UInt32.le_iff_toNat_le.mpr (by
      change c.toNat ≤ 127
      exact Nat.le_trans hc (by decide)))
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, he,
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp [Nat.add_comm]

private theorem decimal (k : Nat) : (toString k).utf8ByteSize = (Nat.toDigits 10 k).length := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]
  exact digits _ (fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)

private theorem ulen {n} (h : n < 2 ^ 32) : (Binary.uleb n).length ≤ 5 := by
  rw [Bridge.uleb_eq_encU]
  exact encU_length_le_five h

private theorem short {n} (h : n < 128) : (Binary.uleb n).length = 1 := by
  rw [Bridge.uleb_eq_encU, small h]; rfl

private theorem slot {k} (h : k < 2 ^ 32) :
    (Binary.uleb k ++ Binary.uleb (Convert.localName k).toUTF8.size ++
      (Convert.localName k).toUTF8.toList).length ≤ 18 := by
  have dec : (Nat.toDigits 10 k).length ≤ 10 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr (by omega)
  have sz : (Convert.localName k).utf8ByteSize ≤ 12 := by
    rw [Convert.localName, String.utf8ByteSize_append, decimal]
    change 2 + _ ≤ 12
    omega
  have idx := ulen h
  rw [List.length_append, List.length_append, byteArray_toList, Array.length_toList]
  change (Binary.uleb k).length + (Binary.uleb (Convert.localName k).utf8ByteSize).length +
    (Convert.localName k).utf8ByteSize ≤ _
  rw [short (by omega : (Convert.localName k).utf8ByteSize < 128)]
  omega

private theorem mapSize (n : Nat) (hn : n < 2 ^ 32) :
    (nameMapBytes ((List.range n).map fun k => (k, Convert.localName k))).length ≤ 5 + 18 * n := by
  let bytes := fun k : Nat => Binary.uleb k ++ Binary.uleb (Convert.localName k).toUTF8.size ++
    (Convert.localName k).toUTF8.toList
  have aux (ks : List Nat) (h : ∀ k ∈ ks, k < 2 ^ 32) :
      (ks.flatMap bytes).length ≤ 18 * ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have a : (bytes k).length ≤ 18 := slot (h k (by simp))
      have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have items := aux (List.range n) (fun k hk => Nat.lt_trans (List.mem_range.mp hk) hn)
  simp only [List.length_range] at items
  simp only [nameMapBytes, vecBytes, List.length_map, List.length_range, List.flatMap_map,
    List.length_append]
  exact Nat.add_le_add (ulen hn) items

private theorem localSize (F : Frame) (h : 39 + 18 * F.slots.length < 2 ^ 32) :
    (indirectSubBytes 2 F.generatedNames.locals).length ≤ 13 + 18 * F.slots.length := by
  let l := (List.range F.slots.length).map fun k => (k, Convert.localName k)
  have hm : (nameMapBytes l).length ≤ 5 + 18 * F.slots.length := mapSize _ (by omega)
  have size : (indirectMapBytes [(0, l)]).length ≤ 7 + 18 * F.slots.length := by
    simp [indirectMapBytes, vecBytes, short]; omega
  have prefixLen := ulen (show (indirectMapBytes [(0, l)]).length < 2 ^ 32 by omega)
  change (indirectSubBytes 2 (if l.isEmpty then [] else [(0, l)])).length ≤ _
  split <;> simp [indirectSubBytes]; omega

theorem namesFit_of_slots {F : Frame} (h : 39 + 18 * F.slots.length < 2 ^ 32) : NamesFit F := by
  have digit (k : Nat) (hk : k < 10) : (Nat.repr k).utf8ByteSize = 1 := by
    rw [← Nat.toString_eq_repr, decimal, Nat.toDigits_of_lt_base hk]; rfl
  have hf : (nameSubBytes 1 F.generatedNames.functions).length = 8 := by
    simp [Frame.generatedNames, nameSubBytes, nameMapBytes, vecBytes, Convert.funcName,
      byteArray_toList, String.utf8ByteSize_append, digit, short, show (toString "f_").utf8ByteSize = 2 from rfl]
  have ht : (nameSubBytes 4 F.generatedNames.types).length = 13 := by
    simp [Frame.generatedNames, nameSubBytes, nameMapBytes, vecBytes, Convert.typeName,
      byteArray_toList, String.utf8ByteSize_append, digit, short, show (toString "t_").utf8ByteSize = 2 from rfl]
  have hl := localSize F h
  simp only [NamesFit, names, nameContentBytes, List.length_append, hf, ht]
  change 8 + (indirectSubBytes 2 F.generatedNames.locals).length + 13 + 5 < 2 ^ 32
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

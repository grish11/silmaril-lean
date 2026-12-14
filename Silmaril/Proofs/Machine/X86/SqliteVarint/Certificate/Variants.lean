module

public import Silmaril.Machine.X86.SqliteVarint.Certificate.Variants

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate

open Silmaril.X86.SqliteVarint Silmaril.X86.SqliteVarint.Certificate
open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint

variable {ι : Type} [DecidableEq ι] {edit : Rule → ι → ι}

theorem unchanged (id : ∀ i, edit {} i = i) (is : List ι) :
    packets edit is is (List.replicate is.length {}) = true := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [packets, List.replicate_succ, id, ih]

private theorem replace (id : ∀ i, edit {} i = i) (is : List ι) (idx : Nat)
    {i j : ι} (atIdx : is[idx]? = some i) {r : Rule} (e : j = edit r i) (ne : j ≠ i) :
    packets edit is (is.set idx j) ((List.replicate is.length {}).set idx r) = true ∧
      is.set idx j ≠ is := by
  induction is generalizing idx with
  | nil => simp at atIdx
  | cons x xs ih =>
    cases idx with
    | zero =>
      have : x = i := Option.some.inj atIdx
      subst x
      simp [packets, List.replicate_succ, unchanged id, ← e, ne]
    | succ idx =>
      simpa [packets, List.replicate_succ, id] using ih idx atIdx

theorem length_variant (k : Nat) :
    Length.check lengthImage (Variants.length k) (Variants.lengthCert k) = true ∧
      Variants.length k ≠ Varint.code := by
  simp only [Length.check, decide_true, Bool.true_and]
  refine replace (edit := Length.edit) (by simp [Length.edit]) Varint.code 6
    (i := ⟨23, 2, ops23⟩) rfl ?_ ?_
  · simp [Length.edit, ops23, Length.op, Length.node, Rule.move, Variants.branch]
  · simp [Variants.branch, ops23]

theorem codec_variant (k : Nat) :
    CodecIR.check codecImage (Variants.codec k) (Variants.codecCert k) = true ∧
      Variants.codec k ≠ Codec.code := by
  simp only [CodecIR.check, decide_true, Bool.true_and]
  refine replace (edit := CodecIR.edit) (by simp [CodecIR.edit]) Codec.code 57
    (i := ⟨226, 4, Codec.ops226⟩) rfl ?_ ?_
  · simp [CodecIR.edit, Codec.ops226, CodecIR.op, CodecIR.node, Rule.move, Variants.store]
  · simp [Variants.store, Codec.ops226]

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate

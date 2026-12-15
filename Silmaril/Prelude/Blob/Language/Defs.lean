module

public import Silmaril.Prelude.Blob.Algebra.Defs
public import Silmaril.Prelude.Blob.Set.Thms

/-! # Languages under concatenation -/

@[expose] public section

namespace Silmaril.BlobSet

def singleton (x : ByteArray) : BlobSet := (Blob.ofBytes x).toBlobSet

/-- No strings, distinct from the language containing the empty string. -/
def empty : BlobSet := ⟨fun _ => False⟩
def epsilon : BlobSet := singleton ByteArray.empty
def union (s t : BlobSet) : BlobSet := ⟨fun x => x ∈ s ∨ x ∈ t⟩

/-- All concatenations in order. Neither factor need be deterministic. -/
def product (s t : BlobSet) : BlobSet :=
  ⟨fun z => ∃ x y, x ∈ s ∧ y ∈ t ∧ x ++ y = z⟩

instance : Singleton ByteArray BlobSet := ⟨singleton⟩
instance : EmptyCollection BlobSet := ⟨empty⟩
instance : Union BlobSet := ⟨union⟩
instance : One BlobSet := ⟨epsilon⟩
instance : Mul BlobSet := ⟨product⟩
instance : Append BlobSet := ⟨product⟩
instance : LE BlobSet := ⟨fun s t => ∀ ⦃x⦄, x ∈ s → x ∈ t⟩
instance : LT BlobSet := ⟨fun s t => s ≤ t ∧ ¬ t ≤ s⟩

/-- Finite repetitions, including zero factors even for the empty language. -/
inductive Repeats (s : BlobSet) : ByteArray → Prop where
  | nil : Repeats s ByteArray.empty
  | cons {x y} : x ∈ s → Repeats s y → Repeats s (x ++ y)

def star (s : BlobSet) : BlobSet := ⟨Repeats s⟩

@[simp] theorem mem_singleton (x y : ByteArray) : x ∈ singleton y ↔ y = x := Iff.rfl
@[simp] theorem mem_empty (x : ByteArray) : x ∈ (∅ : BlobSet) ↔ False := Iff.rfl
@[simp] theorem mem_one (x : ByteArray) : x ∈ (1 : BlobSet) ↔ ByteArray.empty = x := Iff.rfl
@[simp] theorem mem_union (s t : BlobSet) (x : ByteArray) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := Iff.rfl
theorem mem_mul (s t : BlobSet) (z : ByteArray) :
    z ∈ s * t ↔ ∃ x y, x ∈ s ∧ y ∈ t ∧ x ++ y = z := Iff.rfl

theorem mul_eq_append (s t : BlobSet) : s * t = s ++ t := rfl

end Silmaril.BlobSet

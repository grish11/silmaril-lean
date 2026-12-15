module

public import Silmaril.Prelude.Blob.Defs

/-! # Valid values and byte boundaries -/

@[expose] public section

namespace Silmaril

universe u v

/-- Inhabitation in the reverse direction of `HasImage`. -/
class Valid (S : Type u) {V : Type v} [Image V S] (v : V) : Prop where
  exists_state : ∃ s : S, IsImage s v

namespace Blob

variable (S : Type u) [Image S]
variable {T : Type v} [Image T] [BlobLike T]

/-- The first exactly `n` bytes are represented. The suffix is unrestricted.
The input needs only a canonical abstract blob, never an executable reader. -/
class ValidPrefix (input : T) (n : Nat) : Prop where
  fits : n ≤ (toBlob input).out.size
  represented : Valid S (ofBytes ((toBlob input).out.extract 0 n))

class MinPrefix (input : T) (n : Nat) : Prop extends ValidPrefix S input n where
  least : ∀ {k}, ValidPrefix S input k → n ≤ k

class MaxPrefix (input : T) (n : Nat) : Prop extends ValidPrefix S input n where
  greatest : ∀ {k}, ValidPrefix S input k → k ≤ n

/-- A single inheritance path to validity. The two extremal witnesses are explicit. -/
class UniquePrefix (input : T) (n : Nat) : Prop extends ValidPrefix S input n where
  only : ∀ {k}, ValidPrefix S input k → k = n

/-- All byte strings occur as canonical inputs. Checking this domain suffices
for arbitrary carriers, including ones with no executable bytes. -/
class PrefixFree : Prop where
  eq_length : ∀ {input : ByteArray} {m n}, ValidPrefix S input m → ValidPrefix S input n → m = n

/-- Conditional existence on every byte string. Empty candidate sets impose no obligation. -/
class MinPrefixes : Prop where
  onBytes : ∀ {b : ByteArray}, (∃ n, ValidPrefix S b n) → ∃ n, MinPrefix S b n

class MaxPrefixes : Prop where
  onBytes : ∀ {b : ByteArray}, (∃ n, ValidPrefix S b n) → ∃ n, MaxPrefix S b n

class UniquePrefixes : Prop where
  onBytes : ∀ {b : ByteArray}, (∃ n, ValidPrefix S b n) → ∃ n, UniquePrefix S b n

inductive Policy where
  | shortest
  | longest
  | unique

def Boundary (policy : Policy) (input : T) (n : Nat) : Prop :=
  match policy with
  | .shortest => MinPrefix S input n
  | .longest => MaxPrefix S input n
  | .unique => UniquePrefix S input n

variable {S} {input : T} {m n : Nat} {policy : Policy} {b : ByteArray}

theorem validPrefix_iff :
    ValidPrefix S input n ↔ n ≤ (toBlob input).out.size ∧
      Valid S (ofBytes ((toBlob input).out.extract 0 n)) :=
  ⟨fun h => ⟨h.fits, h.represented⟩, fun h => ⟨h.1, h.2⟩⟩

theorem validPrefix_byteArray_iff :
    ValidPrefix S b n ↔ n ≤ b.size ∧ Valid S (ofBytes (b.extract 0 n)) := by
  rw [validPrefix_iff, show toBlob b = ofBytes b from rfl, Blob.out_ofBytes]

theorem validPrefix_out_iff :
    ValidPrefix S (toBlob input).out n ↔ ValidPrefix S input n :=
  validPrefix_byteArray_iff.trans validPrefix_iff.symm

theorem ValidPrefix.bound (h : ValidPrefix S b n) : n ≤ b.size :=
  (validPrefix_byteArray_iff.1 h).1

theorem ValidPrefix.image (h : ValidPrefix S b n) : Valid S (ofBytes (b.extract 0 n)) :=
  (validPrefix_byteArray_iff.1 h).2

theorem UniquePrefix.toMinPrefix (h : UniquePrefix S input n) : MinPrefix S input n :=
  { toValidPrefix := h.toValidPrefix, least := fun k => Nat.le_of_eq (h.only k).symm }

theorem UniquePrefix.toMaxPrefix (h : UniquePrefix S input n) : MaxPrefix S input n :=
  { toValidPrefix := h.toValidPrefix, greatest := fun k => Nat.le_of_eq (h.only k) }

theorem ValidPrefix.unique [PrefixFree S] (h : ValidPrefix S input n) : UniquePrefix S input n :=
  { toValidPrefix := h, only := fun k =>
      PrefixFree.eq_length (validPrefix_out_iff.2 k) (validPrefix_out_iff.2 h) }

theorem Boundary.valid (h : Boundary S policy input n) : ValidPrefix S input n := by
  cases policy <;> exact h.toValidPrefix

theorem Boundary.eq_length (h : Boundary S policy input m) (k : Boundary S policy input n) :
    m = n := by
  cases policy
  · exact Nat.le_antisymm (h.least k.valid) (k.least h.valid)
  · exact Nat.le_antisymm (k.greatest h.valid) (h.greatest k.valid)
  · exact k.only h.valid

/-- Exact byte-driven framing. Select from *all* valid prefixes before requiring
progress. Each recursive step sees the entire remaining input. -/
def Framed (policy : Policy) : List S → ByteArray → Prop
  | [], input => input = ByteArray.empty
  | x :: xs, input => ∃ n, Boundary S policy input n ∧ 0 < n ∧
      IsImage x (ofBytes (input.extract 0 n)) ∧ Framed policy xs (input.extract n input.size)

structure Shortest (S : Type u) where
  elems : List S

structure Longest (S : Type u) where
  elems : List S

instance : Image (Shortest S) := ⟨fun xs b => Framed .shortest xs.elems b.out⟩
instance : Image (Longest S) := ⟨fun xs b => Framed .longest xs.elems b.out⟩

/-- Use `letI := Blob.uniqueListImage S` to select unique framing locally for `List S`.
It requires a unique boundary on every consumed suffix. The global packed list
instance is unchanged. -/
@[instance_reducible] def uniqueListImage (S : Type u) [Image S] : Image (List S) :=
  ⟨fun xs b => Framed .unique xs b.out⟩

end Blob
end Silmaril

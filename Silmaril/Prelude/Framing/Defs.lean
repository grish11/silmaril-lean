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

/-- The first exactly `n` bytes have a representing state. The suffix is unrestricted.
The bound excludes lengths for which `extract` would silently truncate. -/
def ValidPrefix (input : ByteArray) (n : Nat) : Prop :=
  n ≤ input.size ∧ Valid S (ofBytes (input.extract 0 n))

class MinPrefix (input : ByteArray) (n : Nat) : Prop where
  valid : ValidPrefix S input n
  least : ∀ {k}, ValidPrefix S input k → n ≤ k

class MaxPrefix (input : ByteArray) (n : Nat) : Prop where
  valid : ValidPrefix S input n
  greatest : ∀ {k}, ValidPrefix S input k → k ≤ n

class UniquePrefix (input : ByteArray) (n : Nat) : Prop
    extends MinPrefix S input n, MaxPrefix S input n

/-- On every input there is at most one valid boundary. There may be no prefix,
or multiple states representing the same prefix. -/
class PrefixFree : Prop where
  eq_length : ∀ {input m n}, ValidPrefix S input m → ValidPrefix S input n → m = n

inductive Policy where
  | shortest
  | longest
  | unique

def Boundary (policy : Policy) (input : ByteArray) (n : Nat) : Prop :=
  match policy with
  | .shortest => MinPrefix S input n
  | .longest => MaxPrefix S input n
  | .unique => UniquePrefix S input n

variable {S} {input : ByteArray} {m n : Nat} {policy : Policy}

theorem UniquePrefix.only (h : UniquePrefix S input n) (k : ValidPrefix S input m) : m = n :=
  Nat.le_antisymm (h.greatest k) (h.least k)

theorem UniquePrefix.of_only (h : ValidPrefix S input n)
    (only : ∀ {k}, ValidPrefix S input k → k = n) : UniquePrefix S input n :=
  { valid := h, least := fun k => Nat.le_of_eq (only k).symm
    greatest := fun k => Nat.le_of_eq (only k) }

theorem ValidPrefix.unique [PrefixFree S] (h : ValidPrefix S input n) : UniquePrefix S input n :=
  .of_only h (fun k => PrefixFree.eq_length k h)

theorem Boundary.valid (h : Boundary S policy input n) : ValidPrefix S input n := by
  cases policy <;> exact h.valid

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

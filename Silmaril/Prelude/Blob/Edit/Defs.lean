module

public import Silmaril.Prelude.Blob.Facts.Thms
public import Silmaril.Prelude.Blob.Length.Thms
import Init.Data.ByteArray.Lemmas

/-! # Bounded byte edits

All offsets and counts are natural numbers. Empty ranges may start at the end
of a buffer. The two-input copy reads independent values,
even when equal. The one-buffer copy requires disjoint ranges. A move reads the
original buffer, including when the ranges overlap. All operations are pure.

The abstract edits build only an erased image. For executable bounds checks,
use the indexed API, or apply it to `a.fixed` for a `KnownBlob`. Use the
`ByteArray` operations to compute the actual bytes.
-/

@[expose] public section
namespace Silmaril.Blob

/-- Keep at most `n` bytes. -/
def truncateBytes (a : ByteArray) (n : Nat) : ByteArray :=
  if n < a.size then a.extract 0 n else a

theorem truncateBytes_eq_extract (a : ByteArray) (n : Nat) : truncateBytes a n = a.extract 0 n := by
  unfold truncateBytes; split
  · rfl
  · simpa [Nat.max_eq_left (by omega : a.size ≤ n)] using
      (ByteArray.extract_zero_max_size (a := a) (i := n)).symm

/-- Keep the prefix that fits, then right-pad with zeros to exactly `n` bytes. -/
def resizeBytes (a : ByteArray) (n : Nat) : ByteArray :=
  truncateBytes a n ++ zeros (n - a.size)

@[simp] theorem size_truncateBytes (a : ByteArray) (n : Nat) :
    (truncateBytes a n).size = min n a.size := by simp [truncateBytes_eq_extract]

@[simp] theorem size_resizeBytes (a : ByteArray) (n : Nat) :
    (resizeBytes a n).size = n := by
  rw [resizeBytes, ByteArray.size_append, size_truncateBytes]
  simp only [zeros, ByteArray.size, Array.size_replicate]
  omega

/-- Two equal-length ranges in the same coordinate space, with no byte in common. -/
def Nonoverlap (s : Span) (i : Nat) : Prop :=
  s.stop ≤ i ∨ i + s.length ≤ s.start

instance (s : Span) (i : Nat) : Decidable (Nonoverlap s i) :=
  inferInstanceAs (Decidable (_ ≤ _ ∨ _ ≤ _))

/-- Same-buffer copy. Reject overlap, including identical nonempty ranges. -/
def memcpyWithin? (a : ByteArray) (s : Span) (i : Nat) : Option ByteArray :=
  if Nonoverlap s i then memcpy? a s a i else none

/-- Same-buffer move. Both bounds are checked even when the count is zero. -/
def memmove? (a : ByteArray) (s : Span) (i : Nat) : Option ByteArray :=
  memcpy? a s a i

def sliceBytes (a : ByteArray) (s : Span) (_ : s.Fits a.size) : ByteArray :=
  a.extract s.start s.stop

def copyBytes (a : ByteArray) (s : Span) (b : ByteArray) (i : Nat)
    (_ : s.Fits a.size) (_ : i + s.length ≤ b.size) : ByteArray :=
  a.copySlice s.start b i s.length

theorem segment?_sliceBytes (a : ByteArray) (s : Span) (h : s.Fits a.size) :
    segment? s a = some (sliceBytes a s h) := by simp [segment?, h, sliceBytes]

theorem memcpy?_copyBytes (a : ByteArray) (s : Span) (b : ByteArray) (i : Nat)
    (ha : s.Fits a.size) (hb : i + s.length ≤ b.size) :
    memcpy? a s b i = some (copyBytes a s b i ha hb) := by simp [memcpy?, ha, hb, copyBytes]

@[simp] theorem size_sliceBytes (a : ByteArray) (s : Span) (h : s.Fits a.size) :
    (sliceBytes a s h).size = s.length := segment?_size (segment?_sliceBytes a s h)

@[simp] theorem size_copyBytes (a : ByteArray) (s : Span) (b : ByteArray) (i : Nat)
    (ha : s.Fits a.size) (hb : i + s.length ≤ b.size) :
    (copyBytes a s b i ha hb).size = b.size := memcpy?_size (memcpy?_copyBytes a s b i ha hb)

def truncate (a : Blob) (n : Nat) : FinBlob (min n a.length) :=
  ⟨ofBytes (truncateBytes a.out n), (length_ofBytes _).trans (size_truncateBytes _ _)⟩

def resize (a : Blob) (n : Nat) : FinBlob n :=
  ⟨ofBytes (resizeBytes a.out n), (length_ofBytes _).trans (size_resizeBytes _ _)⟩

def slice (a : Blob) (s : Span) (h : s.Fits a.length) : FinBlob s.length :=
  ⟨ofBytes (sliceBytes a.out s h), (length_ofBytes _).trans (size_sliceBytes _ _ _)⟩

def memcpy (a : Blob) (s : Span) (b : Blob) (i : Nat)
    (ha : s.Fits a.length) (hb : i + s.length ≤ b.length) : FinBlob b.length :=
  ⟨ofBytes (copyBytes a.out s b.out i ha hb),
    (length_ofBytes _).trans (size_copyBytes _ _ _ _ _ _)⟩

def memmove (a : Blob) (s : Span) (i : Nat)
    (hs : s.Fits a.length) (hi : i + s.length ≤ a.length) : FinBlob a.length :=
  memcpy a s a i hs hi

def memcpyWithin (a : Blob) (s : Span) (i : Nat)
    (hs : s.Fits a.length) (hi : i + s.length ≤ a.length) (_ : Nonoverlap s i) :
    FinBlob a.length :=
  memmove a s i hs hi

end Silmaril.Blob

namespace Silmaril.FinBlob

variable {m n : Nat}

def truncate (a : FinBlob m) (n : Nat) : FinBlob (min n m) :=
  cast (congrArg (min n) a.length_eq) (a.blob.truncate n)

def resize (a : FinBlob m) (n : Nat) : FinBlob n := a.blob.resize n

def slice (a : FinBlob m) (s : Span) (h : s.Fits m) : FinBlob s.length :=
  a.blob.slice s (a.length_eq.symm ▸ h)

def memcpy (a : FinBlob m) (s : Span) (b : FinBlob n) (i : Nat)
    (ha : s.Fits m) (hb : i + s.length ≤ n) : FinBlob n :=
  cast b.length_eq (a.blob.memcpy s b.blob i (a.length_eq.symm ▸ ha) (b.length_eq.symm ▸ hb))

def memmove (a : FinBlob m) (s : Span) (i : Nat)
    (hs : s.Fits m) (hi : i + s.length ≤ m) : FinBlob m :=
  memcpy a s a i hs hi

def memcpyWithin (a : FinBlob m) (s : Span) (i : Nat)
    (hs : s.Fits m) (hi : i + s.length ≤ m) (_ : Blob.Nonoverlap s i) : FinBlob m :=
  memmove a s i hs hi

/-- Bounds checks use only the indices. -/
def slice? (a : FinBlob m) (s : Span) : Option (FinBlob s.length) :=
  if h : s.Fits m then some (a.slice s h) else none

def memcpy? (a : FinBlob m) (s : Span) (b : FinBlob n) (i : Nat) : Option (FinBlob n) :=
  if h : s.Fits m ∧ i + s.length ≤ n then some (a.memcpy s b i h.1 h.2) else none

def memmove? (a : FinBlob m) (s : Span) (i : Nat) : Option (FinBlob m) :=
  memcpy? a s a i

def memcpyWithin? (a : FinBlob m) (s : Span) (i : Nat) : Option (FinBlob m) :=
  if Blob.Nonoverlap s i then memmove? a s i else none

end Silmaril.FinBlob

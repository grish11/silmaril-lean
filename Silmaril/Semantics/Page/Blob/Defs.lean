module

public import Silmaril.Semantics.Page.Array.Defs
public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Blob.Window.Thms

/-! # Byte images of zero-based page tables -/

@[expose] public section
namespace Silmaril.Semantics.Page

universe u v
variable {P : Type u} {M : Type v} {w n : Nat} [PageLike P w] [NeZero w]

/-- Only defined pages constrain bytes. This projection forgets allocation state.
It does not change Store.Completion or make an absent or undefined page readable. -/
def Store.byte? (store : Store Nat P M) (m : M) (a : Nat) : Option UInt8 :=
  (store.lookup m (a / w)).value.map fun p =>
    PageLike.get p ⟨a % w, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne w))⟩

def Store.blobWindow (store : Store Nat P M) (m : M) (s : Span) : Blob.Window :=
  ⟨s, store.byte? m⟩

def MapMemory.blobWindow (m : MapMemory Nat P) (s : Span) : Blob.Window :=
  (mapStore Nat P).blobWindow m s

/-- Arrays have a declared page count. Keep the full last page even if undefined. -/
def UndefArray.blobWindow (a : UndefArray n P) : Blob.Window :=
  a.toMemory.blobWindow ⟨0, n * w⟩

instance : Blob.Image (UndefArray n P) := ⟨fun a b => Blob.IsImage a.blobWindow b⟩
instance : Blob.Sized (UndefArray n P) where
  width := n * w
  inhabitedImage a := ⟨(Blob.DynSized.inhabitedImage a.blobWindow).exists_image⟩
  size_eq h := h.1

/-- Direct bounded byte access to a total page array. -/
def Array.byte (a : Array n P) (i : Fin (n * w)) : UInt8 :=
  PageLike.get (a ⟨i.val / w, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne w))).mpr i.isLt⟩)
    ⟨i.val % w, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne w))⟩

def Array.contents (a : Array n P) : ByteArray := Blob.buffer (List.ofFn a.byte)

instance : Blob.Image (Array n P) := Blob.imageOfBytes Array.contents
instance : Blob.Bytes (Array n P) := Blob.Bytes.ofFn Array.contents
instance : Blob.Sized (Array n P) := Blob.Sized.ofBytes (n * w) fun _ => List.length_ofFn

end Silmaril.Semantics.Page

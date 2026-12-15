module

public import Silmaril.Prelude.Layout.Defs

/-! # Changing only an object's required base alignment -/

@[expose] public section
namespace Silmaril.LocatedLayout

universe u v
variable {A : Type v} {T : Type u}

instance (n : Nat) [NeZero n] : OfNat Alignment n :=
  ⟨⟨n, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩

inductive Mode where
  | fixed | minimum | maximum
  deriving DecidableEq, Repr

/-- A minimum adds a requirement. A maximum keeps the strongest common divisor. -/
def Mode.combine (mode : Mode) (a b : Alignment) : Alignment :=
  match mode with
  | .fixed => a
  | .minimum => b.join a
  | .maximum => ⟨b.val.gcd a.val, Nat.gcd_pos_of_pos_left _ b.positive⟩

def Mode.apply (mode : Mode) (a : Alignment) (l : Layout) : Layout :=
  Layout.ofSizeAlign l.size (mode.combine a l.alignment)

/-- Every base permitted by the layout satisfies this requirement. -/
class Above (l : Layout) (a : Alignment) : Prop where
  dvd : a.val ∣ l.align

/-- This requirement suffices for any base of the layout. -/
class Below (l : Layout) (a : Alignment) : Prop where
  dvd : l.align ∣ a.val

abbrev IsUnaligned (l : Layout) := Below l 1

/-- Compare placement contracts at the same byte width. -/
def Stronger (l k : Layout) : Prop := l.size = k.size ∧ k.align ∣ l.align
abbrev Weaker (l k : Layout) := Stronger k l

inductive Boundary where
  | cacheLine | page | largePage | hugePage
  deriving DecidableEq, Repr

/-- A placement policy selected by the caller's profile. -/
class BoundaryPolicy (abi : A) where
  multiple : Boundary → Alignment

/-- Conventional x86-64 Linux choices. These imply no hardware or OS capability. -/
instance : BoundaryPolicy ScalarABI.Target.x86_64SysV where
  multiple
    | .cacheLine => 64
    | .page => 4096
    | .largePage => 2097152
    | .hugePage => 1073741824

inductive Request where
  | bytes (a : Alignment)
  | boundary (b : Boundary)
  deriving DecidableEq, Repr

/-- A literal byte count works even on profiles without a boundary policy. -/
class Resolve (abi : A) (r : Request) where
  multiple : Alignment

instance (abi : A) (a : Alignment) : Resolve abi (.bytes a) := ⟨a⟩
instance (abi : A) [BoundaryPolicy abi] (b : Boundary) : Resolve abi (.boundary b) :=
  ⟨BoundaryPolicy.multiple (abi := abi) b⟩

/-- A value wrapper. This changes the contract for the object base only. -/
structure Realigned (mode : Mode) (request : Request) (T : Type u) where
  value : T

abbrev Fixed (a : Alignment) := Realigned .fixed (.bytes a)
abbrev MinAligned (a : Alignment) := Realigned .minimum (.bytes a)
abbrev MaxAligned (a : Alignment) := Realigned .maximum (.bytes a)
abbrev Unaligned := Fixed 1

abbrev CacheAligned := Realigned .minimum (.boundary .cacheLine)
abbrev PageAligned := Realigned .minimum (.boundary .page)
abbrev LargePageAligned := Realigned .minimum (.boundary .largePage)
abbrev HugePageAligned := Realigned .minimum (.boundary .hugePage)

variable {m : Mode} {r : Request}

instance [LayoutLike T] [p : Resolve ScalarABI.Target.x86_64SysV r] :
    LayoutLike (Realigned m r T) := ⟨fun x => m.apply p.multiple (LayoutLike.layout x.value)⟩

instance [HasLayout T] [p : Resolve ScalarABI.Target.x86_64SysV r] :
    HasLayout (Realigned m r T) := ⟨m.apply p.multiple (layoutOf T)⟩

instance (abi : A) [HasLayoutIn abi T] [p : Resolve abi r] :
    HasLayoutIn abi (Realigned m r T) := ⟨m.apply p.multiple (layoutIn abi T)⟩

/-- Changing the base requirement cannot complete an opaque or invalid layout. -/
instance [HasPartialLayout T] [p : Resolve ScalarABI.Target.x86_64SysV r] :
    HasPartialLayout (Realigned m r T) :=
  ⟨(partialLayoutOf T).map (m.apply p.multiple)⟩

instance (abi : A) [HasPartialLayoutIn abi T] [p : Resolve abi r] :
    HasPartialLayoutIn abi (Realigned m r T) :=
  ⟨(partialLayoutIn abi T).map (m.apply p.multiple)⟩

end Silmaril.LocatedLayout

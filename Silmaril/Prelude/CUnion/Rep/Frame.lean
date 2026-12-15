module

public import Silmaril.Prelude.CUnion.Rep.Defs
public import Silmaril.Prelude.LayoutRep.Thms

/-! # A fixed object containing a header and a variable active payload

Supply the offsets from the selected geometry. Inactive storage, the gap
and tail padding are free. Both submodels retain their own padding laws.
-/

@[expose] public section
namespace Silmaril.CUnion
open LayoutRep
universe u
variable {T : Type u} {l : Layout}

structure Frame (T : Type u) (l : Layout) where
  header : Layout
  active : T → Layout
  start : Nat
  ordered : header.size ≤ start
  fits : ∀ x, start + (active x).size ≤ l.size
  prefixModel : Fixed T header
  payloadModel : Model T active

namespace Frame

def bare (l : Layout) {g : T → Layout} (m : Model T g) (fits : ∀ x, (g x).size ≤ l.size) :
    Frame T l where
  header := .packed 0
  active := g
  start := 0
  ordered := Nat.le_refl _
  fits x := by simpa using fits x
  prefixModel := .ofBytes _ (fun _ => ByteArray.empty) (fun _ => rfl)
  payloadModel := m

variable (f : Frame T l)

def valid (x : T) (b : ByteArray) : Prop :=
  b.size = l.size ∧ f.prefixModel.valid x (b.extract 0 f.header.size) ∧
    f.payloadModel.valid x (b.extract f.start (f.start + (f.active x).size))

def mask (x : T) (i : Nat) : Bool :=
  f.prefixModel.meaningful x i ||
    (f.start ≤ i && f.payloadModel.meaningful x (i - f.start))

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A witness constructor. The validity relation also allows nonzero padding. -/
def assemble (tag data : ByteArray) : ByteArray :=
  (tag ++ zeros (f.start - tag.size)) ++ (data ++ zeros (l.size - (f.start + data.size)))

end Frame
end Silmaril.CUnion

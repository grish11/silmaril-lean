module

public import Silmaril.Prelude.CUnion.Rep.Frame
public import Silmaril.Prelude.CUnion.Rep.Thms
import Silmaril.Proofs.Prelude.CUnion.Rep.Frame
import Silmaril.Prelude.CLayout.Thms

/-! # Certified whole-object models and executable selectors -/

@[expose] public section
namespace Silmaril.CUnion.Frame
open LayoutRep
universe u v
variable {T : Type u} {ι : Type v} {l : Layout} (f : Frame T l)

theorem assemble_valid {x : T} {tag data : ByteArray}
    (ht : f.prefixModel.valid x tag) (hd : f.payloadModel.valid x data) :
    f.valid x (f.assemble tag data) :=
  Proofs.Prelude.CUnion.assemble_valid f ht hd

theorem padding_irrel {x : T} {a b : ByteArray} (h : f.valid x a) (hs : b.size = a.size)
    (ha : Agree (f.mask x) a b) : f.valid x b :=
  Proofs.Prelude.CUnion.frame_padding f h hs ha

def model : Fixed T l where
  mask := f.mask
  valid := f.valid
  nonempty x :=
    let ⟨_, ht⟩ := f.prefixModel.nonempty x
    let ⟨_, hd⟩ := f.payloadModel.nonempty x
    ⟨_, f.assemble_valid ht hd⟩
  size_eq h := h.1
  padding_irrel := f.padding_irrel

@[instance_reducible] def selector (tag : Selector f.prefixModel) (data : Selector f.payloadModel) : Selector f.model :=
  ⟨fun x => f.assemble (tag.encode x) (data.encode x),
   fun x => f.assemble_valid (tag.mem x) (data.mem x)⟩

/-- A reader proved on the tag model suffices for every valid whole image. -/
def fixedTag {arm : T → ι} (d : Discriminator f.prefixModel arm) : FixedTag f.model arm where
  offset := 0
  size := f.header.size
  fits x := by have := f.ordered; have := f.fits x; simp only [Nat.zero_add]; omega
  read := d.read
  recovers h := by simpa using d.recovers h.2.1

/-- Shared subimages produce a shared whole image. -/
theorem pun_of_parts {x y : T} (ht : Pun f.prefixModel f.prefixModel x y)
    (hd : Pun f.payloadModel f.payloadModel x y) : Pun f.model f.model x y := by
  obtain ⟨_, tx, ty⟩ := ht
  obtain ⟨_, dx, dy⟩ := hd
  exact ⟨_, f.assemble_valid tx dx, f.assemble_valid ty dy⟩

theorem pun_prefix {x y : T} (h : Pun f.model f.model x y) :
    Pun f.prefixModel f.prefixModel x y :=
  let ⟨_, hx, hy⟩ := h; ⟨_, hx.2.1, hy.2.1⟩

/-- Active slices can be compared as complete images only at equal widths. -/
theorem pun_payload {x y : T} (same : (f.active x).size = (f.active y).size)
    (h : Pun f.model f.model x y) : Pun f.payloadModel f.payloadModel x y := by
  obtain ⟨b, hx, hy⟩ := h
  exact ⟨_, hx.2.2, by rw [same]; exact hy.2.2⟩

variable {n : Nat} (inner : CLayout.Layout n) (isUnion : inner.kind = .union)
    (arm : T → Fin n) (data : Model T (fun x => inner.member (arm x)))

theorem member_fits (i : Fin n) (h : inner.kind = .union) :
    (inner.member i).size ≤ inner.size := by
  have bound := inner.bound i
  simpa [inner.union_offset i h] using bound

/-- The aggregate supplies the width bound. Alignment belongs to the enclosing object. -/
def ofUnion : Frame T inner.field :=
  bare inner.field data fun x => member_fits inner (arm x) isUnion

variable (outer : CLayout.Layout 2)

theorem header_offset (h : outer.kind = .struct) : outer.offset 0 = 0 :=
  Proofs.Prelude.CUnion.header_offset outer h

theorem header_le (h : outer.kind = .struct) : (outer.member 0).size ≤ outer.offset 1 :=
  by simpa [header_offset outer h] using outer.ordered 0 h 1 (by decide)

theorem payload_fits (i : Fin n) (u : inner.kind = .union)
    (eq : (outer.member 1).size = inner.size) :
    outer.offset 1 + (inner.member i).size ≤ outer.size :=
  Nat.le_trans (Nat.add_le_add_left (eq.symm ▸ member_fits inner i u) _) (outer.bound 1)

/-- Tag-first C struct. The leading slot starts at zero. Require exact storage
for the payload union. A caller supplies the active bytes and tag policy. -/
def ofTagged (isStruct : outer.kind = .struct)
    (eq : outer.member 1 = inner.field) (tag : Fixed T (outer.member 0)) : Frame T outer.field where
  header := outer.member 0
  start := outer.offset 1
  ordered := header_le outer isStruct
  active x := inner.member (arm x)
  fits x := payload_fits inner outer (arm x) isUnion (congrArg (·.size) eq)
  prefixModel := tag
  payloadModel := data

end Silmaril.CUnion.Frame

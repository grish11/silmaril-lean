module

public import Silmaril.Prelude.Read.Defs
public import Silmaril.Prelude.Image.Thms

/-! # Read laws -/

public section

namespace Silmaril

universe u v w x y
variable {V : Type v} {W : Type w} {S : Type u} {T : Type x} {U : Type y}
variable {R : ReadRange V W} {v : V} {w : W}

@[simp] theorem ReadRange.ofPartial_at (f : V → Option W) :
    (ofPartial f).At v w ↔ f v = some w :=
  ⟨And.left, fun h => ⟨h, fun _ k => Option.some.inj (k.symm.trans h)⟩⟩

variable [Image V S] [Image W T] [Image W U] {a : S} {b : T} {c : U}

theorem readAt_iff (hb : CanonImage b w) : ReadAt R v b ↔ R.At v w :=
  ⟨fun ⟨_, h, k⟩ => hb.only k.mem ▸ h, fun h => ⟨w, h, hb⟩⟩

theorem ReadAt.valEq (h : ReadAt R v b) (k : ReadAt R v c) : ValEq W b c := by
  obtain ⟨_, hr, hb⟩ := h
  obtain ⟨_, kr, hc⟩ := k
  exact hb.valEq (hr.2 _ kr.1 ▸ hc)

theorem ReadBoth.read (h : ReadBoth R a b) : Read R a b :=
  h.2.exists_image.imp fun v hv => ⟨hv, h.1 v hv⟩

theorem readBoth_iff : ReadBoth R a b ↔ ReadAll R a b ∧ Read R a b :=
  ⟨fun h => ⟨h.1, h.read⟩, fun ⟨h, v, hv, _⟩ => ⟨h, ⟨v, hv⟩⟩⟩

/-- Agreement of two outputs only needs one common input witness. -/
theorem ReadAll.valEq (h : ReadAll R a b) (k : Read R a c) : ValEq W b c :=
  let ⟨v, hv, hc⟩ := k
  (h v hv).valEq hc

theorem read_iff (ha : CanonImage a v) : Read R a b ↔ ReadAt R v b :=
  ⟨fun ⟨_, hv, h⟩ => ha.only hv ▸ h, fun h => ⟨v, ha.mem, h⟩⟩

theorem readAll_iff (ha : CanonImage a v) : ReadAll R a b ↔ ReadAt R v b :=
  ⟨fun h => h v ha.mem, fun h _ hv => (ha.only hv).symm ▸ h⟩

theorem readBoth_iff_at (ha : CanonImage a v) (hb : CanonImage b w) :
    ReadBoth R a b ↔ R.At v w := by
  rw [readBoth_iff, readAll_iff ha, read_iff ha, and_self, readAt_iff hb]

end Silmaril

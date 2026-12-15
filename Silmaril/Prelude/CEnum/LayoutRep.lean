module

public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.LayoutRep.Defs

/-! Optional value isomorphisms and integer image models.
No byte representation or geometry for the original payload is assumed. -/

@[expose] public section
namespace Silmaril.CEnum

universe u

variable {T : Type u} [CEnum T] {l : Layout}

/-- The closed carrier fixes the vocabulary before instance search reduces the tag type. -/
instance : LayoutIso (Closed T) (no_index (Tag T)) :=
  ⟨ofClosed, toClosed, toClosed_ofClosed, ofClosed_toClosed⟩

instance : LayoutIso (Open T) (no_index (Code T)) :=
  ⟨Open.raw, Open.mk, fun _ => rfl, fun _ => rfl⟩

instance [CFlags T] : LayoutIso (CFlags.Set T) (no_index (Code T)) :=
  ⟨CFlags.Set.toInt, CFlags.Set.ofInt, CFlags.Set.ofInt_toInt, CFlags.Set.toInt_ofInt⟩

variable (M : LayoutRep.Fixed (Code T) l)

def tagModel : LayoutRep.Fixed (Tag T) l := M.comap encode
def closedModel : LayoutRep.Fixed (Closed T) l := M.comap Subtype.val
def openModel : LayoutRep.Fixed (Open T) l := M.comap Open.raw
def flagModel [CFlags T] : LayoutRep.Fixed (CFlags.Set T) l := M.comap CFlags.Set.toInt

theorem tag_closed_valid (t : Tag T) (b : ByteArray) :
    (tagModel M).valid t b ↔ (closedModel M).valid (toClosed t) b := Iff.rfl

theorem tag_closed_mask (t : Tag T) :
    (tagModel M).mask t = (closedModel M).mask (toClosed t) := rfl

theorem open_precise_iff : (openModel M).Precise ↔ M.Precise :=
  ⟨fun h c => h ⟨c⟩, fun h x => h x.raw⟩

theorem flag_precise_iff [CFlags T] : (flagModel M).Precise ↔ M.Precise :=
  ⟨fun h c => h ⟨c⟩, fun h x => h x.toInt⟩

theorem tag_precise (h : M.Precise) : (tagModel M).Precise :=
  fun t => h (encode t)

theorem closed_precise (h : M.Precise) : (closedModel M).Precise :=
  fun c => h c.val

theorem tag_noPadding (h : M.NoPadding) : (tagModel M).NoPadding :=
  ⟨tag_precise M h.1, fun t => h.2 (encode t)⟩

variable [s : LayoutRep.Selector M]

/-- Index by the model so instance search also works when the tag has reduced to a concrete type. -/
instance : LayoutRep.Selector (T := no_index (Tag T)) (tagModel M) := s.comap encode
instance : LayoutRep.Selector (closedModel M) := s.comap Subtype.val
instance : LayoutRep.Selector (openModel M) := s.comap Open.raw
instance [CFlags T] : LayoutRep.Selector (flagModel M) := s.comap CFlags.Set.toInt

end Silmaril.CEnum

module

public import Silmaril.Prelude.CUnion.Rep.Defs
import Silmaril.Proofs.Prelude.CUnion.Rep.Laws

@[expose] public section
namespace Silmaril.CUnion
open LayoutRep
universe u v
variable {T : Type u} {ι : Type v} {g : T → Layout} {m : Model T g} {arm : T → ι}

theorem Discriminator.disjoint (d : Discriminator m arm) : Disjoint m arm := by
  rintro x y ⟨b, hx, hy⟩
  exact Option.some.inj ((d.recovers hx).symm.trans (d.recovers hy))

/-- The forward implication uses choice. It supplies no executable decoder. -/
theorem disjoint_iff : Disjoint m arm ↔ Nonempty (Discriminator m arm) :=
  ⟨Proofs.Prelude.CUnion.exists_discriminator m arm, fun ⟨d⟩ => d.disjoint⟩

theorem FixedTag.slice_size (d : FixedTag m arm) {x b} (h : m.valid x b) :
    (b.extract d.offset (d.offset + d.size)).size = d.size := by
  rw [ByteArray.size_extract, m.size_eq h, Nat.min_eq_left (d.fits x), Nat.add_sub_cancel_left]

theorem Disjoint.unique (h : Disjoint m arm)
    (within : ∀ {x y}, arm x = arm y → Pun m m x y → x = y)
    {x y} (overlap : Pun m m x y) : x = y := within (h overlap) overlap

variable {l : Layout} (s : Fixed T l)

theorem View.padding_irrel {q : View s} {a b : ByteArray} :
    View.valid s q a → b.size = a.size → Agree (View.mask s q) a b → View.valid s q b :=
  Proofs.Prelude.CUnion.view_padding s

def View.model : Fixed (View s) l where
  valid := View.valid s
  mask := View.mask s
  nonempty q := Quotient.inductionOn q s.nonempty
  size_eq {q} := Quotient.inductionOn q fun _ => s.size_eq
  padding_irrel := View.padding_irrel s

instance : HasLayout (View s) := ⟨l⟩
instance : HasLayoutRep (View s) := ⟨View.model s⟩

theorem view_eq_iff (x y : T) : view s x = view s y ↔
    s.valid x = s.valid y ∧ s.meaningful x = s.meaningful y :=
  ⟨@Quotient.exact _ (observations s) x y, @Quotient.sound _ (observations s) x y⟩

/-- With a precise mask, image equality alone suffices. -/
theorem precise_view_eq (hp : s.Precise) (x y : T) :
    view s x = view s y ↔ s.valid x = s.valid y :=
  ⟨fun h => ((view_eq_iff s x y).mp h).1, fun e => (view_eq_iff s x y).mpr
    ⟨e, Proofs.Prelude.CUnion.precise_mask s hp e⟩⟩

theorem view_eq_pun {x y : T} (h : view s x = view s y) : Pun s s x y := by
  obtain ⟨b, hx⟩ := s.nonempty x
  exact ⟨b, hx, ((view_eq_iff s x y).mp h).1 ▸ hx⟩

@[simp] theorem view_pun (x y : T) :
    Pun (View.model s) (View.model s) (view s x) (view s y) ↔ Pun s s x y := Iff.rfl

/-- A disjoint arm projection survives quotienting. -/
def View.project (proj : T → ι) (h : Disjoint s proj) : View s → ι :=
  Quotient.lift proj fun _ _ eq => h (view_eq_pun s (Quotient.sound eq))

end Silmaril.CUnion

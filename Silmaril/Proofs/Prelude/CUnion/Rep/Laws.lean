module

public import Silmaril.Prelude.CUnion.Rep.Defs
import Silmaril.Prelude.LayoutRep.Thms

public section
namespace Silmaril.Proofs.Prelude.CUnion
open Silmaril.CUnion LayoutRep
universe u v
variable {T : Type u} {ι : Type v} {g : T → Layout} {l : Layout}

theorem exists_discriminator (m : Model T g) (arm : T → ι) (h : Disjoint m arm) :
    Nonempty (Discriminator m arm) := by
  classical
  refine ⟨⟨fun b => if e : ∃ x, m.valid x b then some (arm e.choose) else none, ?_⟩⟩
  intro x b hx
  have e : ∃ y, m.valid y b := ⟨x, hx⟩
  simp only [dite_eq_left e]
  exact congrArg some (h ⟨b, e.choose_spec, hx⟩)

theorem view_padding (m : Fixed T l) {q : View m} {a b : ByteArray} :
    View.valid m q a → b.size = a.size → Agree (View.mask m q) a b → View.valid m q b := by
  induction q using Quotient.inductionOn with
  | _ x =>
    intro ha sz eq
    apply m.padding_irrel ha sz
    intro i hi hm
    apply eq i hi
    change m.meaningful x i = true
    have sz' : a.size = l.size := m.size_eq ha
    simp [Model.meaningful, ← sz', hi, hm]

theorem precise_mask (m : Fixed T l) (hp : m.Precise) {x y : T} (eq : m.valid x = m.valid y) :
    m.meaningful x = m.meaningful y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [m.meaningful_iff hp, m.meaningful_iff hp]
  simp only [Model.Essential, eq]

end Silmaril.Proofs.Prelude.CUnion

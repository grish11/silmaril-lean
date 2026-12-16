module

public import Silmaril.SSA.UnconditionalConsequence.Defs
import Silmaril.Proofs.SSA.UnconditionalConsequence.Comparison

/-! # Computations modulo mutual uniform cost bounds -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

universe u
variable {D E A B C : Type u}

namespace Cost

theorem Covers.trans {f g h : Cost D A} (fg : Covers f g) (gh : Covers g h) : Covers f h :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.trans fg gh

theorem Covers.reidx (v : E → D) {f g : Cost D A} (h : Covers f g) :
    Covers (Cost.reidx v f) (Cost.reidx v g) :=
  let ⟨k, p⟩ := h
  ⟨k, fun e => p (v e)⟩

theorem Covers.bind {f f' : Cost D A} {g g' : Cost (D × A) B}
    (h : Covers f f') (k : Covers g g') : Covers (Cost.bind f g) (Cost.bind f' g') :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.bind_covers h k

theorem Covers.case {f f' : Cost (D × A) C} {g g' : Cost (D × B) C}
    (h : Covers f f') (k : Covers g g') : Covers (Cost.case f g) (Cost.case f' g') :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.case_covers h k

theorem Covers.iter {f g : Cost (D × A) (B ⊕ A)} (h : Covers f g) :
    Covers (Cost.iter f) (Cost.iter g) :=
  Silmaril.Proofs.SSA.UnconditionalConsequence.iter_covers h

/-- This quotient compares the cheapest return paths up to a uniform
constant factor after adding one. Unreachable returns must agree. -/
def uniform (D A : Type u) : Setoid (Cost D A) where
  r f g := Covers f g ∧ Covers g f
  iseqv := ⟨fun f => ⟨.refl f, .refl f⟩, And.symm,
    fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

end Cost

abbrev Hom (D A : Type u) := Quotient (Cost.uniform D A)

namespace Hom

def mk (f : Cost D A) : Hom D A := Quotient.mk _ f

theorem mk_eq {f g : Cost D A} : mk f = mk g ↔ Cost.Covers f g ∧ Cost.Covers g f :=
  ⟨Quotient.exact, @Quotient.sound _ (Cost.uniform D A) f g⟩

def reidx (v : E → D) : Hom D A → Hom E A :=
  Quotient.map (Cost.reidx v) fun _ _ h => ⟨h.1.reidx v, h.2.reidx v⟩

def pure (v : D → A) : Hom D A := mk (Cost.pure v)

def bind : Hom D A → Hom (D × A) B → Hom D B :=
  Quotient.map₂ Cost.bind fun _ _ h _ _ k => ⟨h.1.bind k.1, h.2.bind k.2⟩

def case : Hom (D × A) C → Hom (D × B) C → Hom (D × (A ⊕ B)) C :=
  Quotient.map₂ Cost.case fun _ _ h _ _ k => ⟨h.1.case k.1, h.2.case k.2⟩

def iter : Hom (D × A) (B ⊕ A) → Hom (D × A) B :=
  Quotient.map Cost.iter fun _ _ h => ⟨h.1.iter, h.2.iter⟩

end Hom

end Silmaril.SSA.UnconditionalConsequence

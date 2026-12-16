module

public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms
public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms
public import Silmaril.Semantics.Calco2019.KleisliTriple
public import Mathlib.CategoryTheory.Yoneda

/-!
# Representability of Neel Krishnaswami's indexed computations

New construction for the indexed Freyd categories of *ssa-v2*,
`notes/proofs.md` §§1.1–1.9. See `NOTICES/KrishnaswamiSSA`.
The only input beyond the Freyd structure is a representing object
for each result type, natural in the value context.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (IndexedFreyd Distributive StrongMonad)
open scoped _root_.SSA

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : IndexedFreyd.{w} V)

/-- Computations with a fixed result, contravariant in the pure context. -/
def computations (A : V) : Vᵒᵖ ⥤ Type w where
  obj Δ := K.Hom Δ.unop A
  map f := ↾K.reidx f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ (K.reidx_id)
  map_comp f g := ConcreteCategory.hom_ext _ _ (K.reidx_comp g.unop f.unop)

/-- No compatibility in the result type, with bind, or with iteration is assumed. -/
def Representable : Prop := ∀ A, (computations K A).IsRepresentable

structure Representation where
  obj : V → V
  repr (A : V) : (computations K A).RepresentableBy (obj A)

variable {K}

noncomputable def Representable.choose (h : Representable K) : Representation K where
  obj A := letI := h A; (computations K A).reprX
  repr A := letI := h A; (computations K A).representableBy

theorem Representation.representable (r : Representation K) : Representable K :=
  fun A => (r.repr A).isRepresentable

/-- Kleisli computations are represented by the underlying monad object. -/
def ofMonad (T : StrongMonad V) : Representation T.toIndexedFreyd where
  obj := T.obj
  repr _ := ⟨Equiv.refl _, fun _ _ => rfl⟩

namespace Representation

variable (r : Representation K) {Δ Δ' A B C : V}

def encode (f : K.Hom Δ A) : Δ ⟶ r.obj A := (r.repr A).homEquiv.symm f
def decode (f : Δ ⟶ r.obj A) : K.Hom Δ A := (r.repr A).homEquiv f

@[simp] theorem encode_decode (f : Δ ⟶ r.obj A) : r.encode (r.decode f) = f :=
  (r.repr A).homEquiv.symm_apply_apply f

@[simp] theorem decode_encode (f : K.Hom Δ A) : r.decode (r.encode f) = f :=
  (r.repr A).homEquiv.apply_symm_apply f

theorem encode_injective : Function.Injective (r.encode (Δ := Δ) (A := A)) :=
  (r.repr A).homEquiv.symm.injective

theorem encode_reidx (u : Δ' ⟶ Δ) (f : K.Hom Δ A) :
    r.encode (K.reidx u f) = u ≫ r.encode f :=
  ((r.repr A).comp_homEquiv_symm f u).symm

/-- This single computation generates every computation returning A by substitution. -/
def generic (A : V) : K.Hom (r.obj A) A := r.decode (𝟙 _)

@[simp] theorem encode_generic (A : V) : r.encode (r.generic A) = 𝟙 _ := r.encode_decode _

theorem generic_reidx (f : K.Hom Δ A) : K.reidx (r.encode f) (r.generic A) = f :=
  r.encode_injective (by rw [r.encode_reidx, r.encode_generic, Category.comp_id])

def unit (A : V) : A ⟶ r.obj A := r.encode (K.pure (𝟙 A))

def extend (f : A ⟶ r.obj B) : r.obj A ⟶ r.obj B :=
  r.encode (K.comp (r.generic A) (r.decode f))

def strength (Δ A : V) : Δ ⊗ r.obj A ⟶ r.obj (Δ ⊗ A) :=
  r.encode (K.act Δ (r.generic A))

theorem encode_pure (u : Δ ⟶ A) : r.encode (K.pure u) = u ≫ r.unit A := by
  rw [unit, ← r.encode_reidx, K.reidx_pure, Category.comp_id]

theorem encode_comp (f : K.Hom A B) (g : K.Hom B C) :
    r.encode (K.comp f g) = r.encode f ≫ r.extend (r.encode g) := by
  rw [extend, r.decode_encode, ← r.encode_reidx, K.reidx_comp_left, r.generic_reidx]

theorem encode_before (u : A ⟶ B) (g : K.Hom B C) :
    r.encode (K.comp (K.pure u) g) = u ≫ r.encode g := by
  rw [K.pure_comp, r.encode_reidx]

theorem encode_act (Δ : V) (f : K.Hom A B) :
    r.encode (K.act Δ f) = Δ ◁ r.encode f ≫ r.strength Δ B := by
  rw [strength, ← r.encode_before, ← K.act_pure, ← K.act_comp, K.pure_comp, r.generic_reidx]

/-- The Freyd category laws imply the Kleisli triple laws. -/
def triple : Calco2019.KleisliTriple V where
  obj := r.obj
  unit := r.unit
  extend := r.extend
  unit_extend f := by
    have h := congrArg r.encode (K.id_comp' (r.decode f))
    rw [r.encode_comp, r.encode_decode] at h
    exact h
  extend_unit A := by rw [extend, unit, r.decode_encode, K.comp_id', r.encode_generic]
  extend_comp {A _ _} f g := by
    have h := congrArg r.encode (K.comp_assoc (r.generic A) (r.decode f) (r.decode g))
    simpa only [r.encode_comp, r.encode_decode, r.encode_generic, Category.id_comp] using h

abbrev monad : CategoryTheory.Monad V := r.triple.monad

theorem encode_after (f : K.Hom A B) (g : B ⟶ C) :
    r.encode (K.comp f (K.pure g)) = r.encode f ≫ r.monad.map g := by
  rw [r.encode_comp, r.encode_pure]
  rfl

end Representation
end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

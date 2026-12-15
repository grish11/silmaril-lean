module

public import Mathlib.CategoryTheory.Groupoid
public import Silmaril.Semantics.Pomset.Substitution.Defs
import Silmaril.Proofs.Semantics.Pomset.Substitution.Basic
import Silmaril.Proofs.Semantics.Pomset.Substitution.Finite
import Silmaril.Proofs.Semantics.Pomset.Substitution.Products

/-!
# Substitution on the groupoid of labelled pomsets

Use `open scoped Silmaril.Semantics.Pomset.Substitution` for the groupoid.
For fixed replacements, `Substitution.functor` acts on the original concrete
pomsets and their isomorphisms. `unitIso` and `compIso` are natural in the
outer pomset. The carrier bijections account for the different nestings of
event pairs. No equality-based monad or monoidal coherence is asserted.

Empty blocks erase occurrences. The strict outer order still compares surviving
blocks across an erased occurrence. Substitution distributes over `par` and
`concat`. Erasing an infinite left operand can change the guard of `seq`.
See `finite_bind_iff` and `finiteHeight_bind_iff` for the exact size conditions.
-/

public section

namespace Silmaril.Semantics.Pomset

open CategoryTheory

universe u v w z
variable {A : Type v} {B : Type w} {C : Type z}

/-- Substituting into one event gives its replacement. -/
def singleBind (a : A) (f : A → Pomset.{u} B) : Iso ((single a).bind f) (f a) :=
  Proofs.Semantics.Pomset.Substitution.leftUnit a f

theorem singleBind_apply (a : A) (f : A → Pomset.{u} B) (p : ((single a).bind f).E) :
    (singleBind a f).toEquiv p = p.2 := by rfl

/-- Replacing each label by a single renamed event agrees with relabelling. -/
def bindRelabel (P : Pomset.{u} A) (f : A → B) :
    Iso (P.bind (fun a => single (f a))) (P.relabel f) :=
  Proofs.Semantics.Pomset.Substitution.mapIso P f

def bindSingle (P : Pomset.{u} A) : Iso (P.bind single) P :=
  bindRelabel P id

theorem bindSingle_apply (P : Pomset.{u} A) (p : (P.bind single).E) :
    (bindSingle P).toEquiv p = p.1 := by rfl

/-- Reassociate the nested dependent sums of events, preserving order and labels. -/
def bindAssoc (P : Pomset.{u} A) (f : A → Pomset.{u} B) (g : B → Pomset.{u} C) :
    Iso ((P.bind f).bind g) (P.bind (fun a => (f a).bind g)) :=
  Proofs.Semantics.Pomset.Substitution.assoc P f g

theorem bindAssoc_apply (P : Pomset.{u} A) (f : A → Pomset.{u} B) (g : B → Pomset.{u} C)
    (x : ((P.bind f).bind g).E) :
    (bindAssoc P f g).toEquiv x = ⟨x.1.1, x.1.2, x.2⟩ := by rfl

/-- Transport a substitution along an outer iso and a family of block isos. -/
def bindCongr {P Q : Pomset.{u} A} {f g : A → Pomset.{u} B}
    (i : Iso P Q) (d : ∀ a, Iso (f a) (g a)) : Iso (P.bind f) (Q.bind g) :=
  Proofs.Semantics.Pomset.Substitution.congr i d

theorem bindCongr_apply {P Q : Pomset.{u} A} {f g : A → Pomset.{u} B}
    (i : Iso P Q) (d : ∀ a, Iso (f a) (g a)) (e : P.E) (x : (f (P.label e)).E) :
    (bindCongr i d).toEquiv ⟨e, x⟩ =
      ⟨i.toEquiv e, ((i.label_eq e).symm ▸ d (P.label e) :
        Iso (f (P.label e)) (g (Q.label (i.toEquiv e)))).toEquiv x⟩ := by rfl

theorem bindCongr_refl (P : Pomset.{u} A) (f : A → Pomset.{u} B) :
    bindCongr (Iso.refl P) (fun a => Iso.refl (f a)) = Iso.refl (P.bind f) :=
  Proofs.Semantics.Pomset.Substitution.congr_refl P f

theorem bindCongr_trans {P Q R : Pomset.{u} A} {f g h : A → Pomset.{u} B}
    (i : Iso P Q) (j : Iso Q R) (d : ∀ a, Iso (f a) (g a)) (k : ∀ a, Iso (g a) (h a)) :
    bindCongr (i.trans j) (fun a => (d a).trans (k a)) = (bindCongr i d).trans (bindCongr j k) :=
  Proofs.Semantics.Pomset.Substitution.congr_trans i j d k

namespace Substitution

theorem iso_ext {P Q : Pomset.{u} A} {i j : Iso P Q}
    (h : i.toEquiv = j.toEquiv) : i = j := Proofs.Semantics.Pomset.Substitution.iso_ext h

/-- Open this scope to use the groupoid of explicit label-preserving order isomorphisms. -/
scoped instance isoGroupoid : Groupoid.{u} (Pomset.{u} A) where
  Hom := Iso
  id := Iso.refl
  comp := Iso.trans
  inv := Iso.symm
  id_comp i := iso_ext (by
    simp only [Iso.trans_toEquiv, Iso.refl_toEquiv, Equiv.refl_trans])
  comp_id i := iso_ext (by
    simp only [Iso.trans_toEquiv, Iso.refl_toEquiv, Equiv.trans_refl])
  assoc i j k := iso_ext (by
    simp only [Iso.trans_toEquiv, Equiv.trans_assoc])
  inv_comp i := iso_ext (by
    simp only [Iso.trans_toEquiv, Iso.refl_toEquiv, Iso.symm_toEquiv, Equiv.symm_trans_self])
  comp_inv i := iso_ext (by
    simp only [Iso.trans_toEquiv, Iso.refl_toEquiv, Iso.symm_toEquiv, Equiv.self_trans_symm])

/-- For fixed replacements, substitution preserves identities and composition of arrows exactly. -/
@[expose] def functor (f : A → Pomset.{u} B) : Pomset.{u} A ⥤ Pomset.{u} B where
  obj P := P.bind f
  map i := bindCongr i (fun a => Iso.refl (f a))
  map_id P := bindCongr_refl P f
  map_comp i j := by
    have law := bindCongr_trans i j (fun a => Iso.refl (f a)) (fun a => Iso.refl (f a))
    simp only [show ∀ a, (Iso.refl (f a)).trans (Iso.refl (f a)) = Iso.refl (f a)
      from fun a => Category.id_comp (𝟙 (f a))] at law
    exact law

/-- Singleton substitution acts as the identity, naturally in the outer pomset. -/
@[expose] def unitIso : functor (single : A → Pomset.{u} A) ≅ 𝟭 (Pomset.{u} A) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (bindSingle P))
    (by intro _ _ i; exact Proofs.Semantics.Pomset.Substitution.single_natural i)

/-- Composing substitutions is naturally isomorphic to substituting the composite blocks. -/
@[expose] def compIso (f : A → Pomset.{u} B) (g : B → Pomset.{u} C) :
    functor f ⋙ functor g ≅ functor (fun a => (f a).bind g) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm (bindAssoc P f g))
    (by intro _ _ i; exact Proofs.Semantics.Pomset.Substitution.assoc_natural i f g)

end Substitution

/-! ## Products -/

def bindPar (P Q : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Iso ((P.par Q).bind f) ((P.bind f).par (Q.bind f)) :=
  Proofs.Semantics.Pomset.Substitution.parIso P Q f

def bindConcat (P Q : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Iso ((P.concat Q).bind f) ((P.bind f).concat (Q.bind f)) :=
  Proofs.Semantics.Pomset.Substitution.concatIso P Q f

/-- Sequencing distributes when the left carrier's finiteness guard is unchanged. -/
noncomputable def bindSeq (P Q : Pomset.{u} A) (f : A → Pomset.{u} B)
    (stable : Finite P.E ↔ Finite (P.bind f).E) :
    Iso ((P.seq Q).bind f) ((P.bind f).seq (Q.bind f)) :=
  Proofs.Semantics.Pomset.Substitution.seqIso P Q f stable

/-! ## Finiteness and finite strict past -/

/-- Only occurrences with nonempty replacements count toward the outer cardinality bound. -/
theorem finite_bind_iff (P : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Finite (P.bind f).E ↔ (∀ e, Finite (f (P.label e)).E) ∧
      Finite {e // Nonempty (f (P.label e)).E} :=
  Proofs.Semantics.Pomset.Substitution.finite_bind_iff P f

theorem finite_bind (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    [Finite P.E] (fin : ∀ e, Finite (f (P.label e)).E) : Finite (P.bind f).E :=
  Proofs.Semantics.Pomset.Substitution.finite_bind P f fin

/-- Finite nonempty blocks suffice to preserve and reflect the guard of `seq`. -/
theorem finite_iff_finite_bind (P : Pomset.{u} A) (f : A → Pomset.{u} B)
    (fin : ∀ e, Finite (f (P.label e)).E) (live : ∀ e, Nonempty (f (P.label e)).E) :
    Finite P.E ↔ Finite (P.bind f).E :=
  Proofs.Semantics.Pomset.Substitution.finite_stable P f fin live

/-- Each block has finite strict past and the predecessor blocks of every
surviving occurrence have finitely many events in total. -/
theorem finiteHeight_bind_iff (P : Pomset.{u} A) (f : A → Pomset.{u} B) :
    (P.bind f).FiniteHeight ↔ (∀ e, (f (P.label e)).FiniteHeight) ∧
      ∀ e, Nonempty (f (P.label e)).E → Finite (Σ i : P.below e, (f (P.label i.val)).E) :=
  Proofs.Semantics.Pomset.Substitution.finiteHeight_bind_iff P f

theorem FiniteHeight.bind {P : Pomset.{u} A} (hP : P.FiniteHeight)
    (f : A → Pomset.{u} B) (fin : ∀ e, Finite (f (P.label e)).E) :
    (P.bind f).FiniteHeight :=
  Proofs.Semantics.Pomset.Substitution.finiteHeight_bind P f hP fin

end Silmaril.Semantics.Pomset

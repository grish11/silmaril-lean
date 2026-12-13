module

public import Silmaril.Semantics.Pomset.Substitution.Defs

@[expose] public section

namespace Silmaril.Proofs.Semantics.Pomset.Substitution

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w z
variable {A : Type v} {B : Type w} {C : Type z}

def leftUnit (a : A) (f : A → Pomset.{u} B) :
    Iso ((Pomset.single a).bind f) (f a) where
  toEquiv := {
    toFun := fun p => p.2
    invFun := fun x => ⟨.unit, x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  lt_iff := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩
    constructor
    · exact fun h => .inr ⟨rfl, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact h.elim
      · exact h
  label_eq _ := rfl

/-- Singleton replacement is relabelling up to isomorphism. -/
def mapIso (P : Pomset.{u} A) (f : A → B) :
    Iso (P.bind (fun a => Pomset.single (f a))) (P.relabel f) where
  toEquiv := {
    toFun := fun p => p.1
    invFun := fun x => ⟨x, .unit⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  lt_iff := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact h.elim
  label_eq _ := rfl

/-- Reassociating the nested dependent sum preserves and reflects all three
possible comparisons, at the outer, middle and inner level. -/
def assoc (P : Pomset.{u} A) (f : A → Pomset.{u} B) (g : B → Pomset.{u} C) :
    Iso ((P.bind f).bind g) (P.bind (fun a => (f a).bind g)) where
  toEquiv := {
    toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
    invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  lt_iff := by
    rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩
    change (P.bind (fun s => (f s).bind g)).lt ⟨i, x, a⟩ ⟨j, y, b⟩ ↔ _
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact .inl (.inl h)
      · rcases h with h | ⟨rfl, h⟩
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr ⟨rfl, h⟩
    · rintro ((h | ⟨rfl, h⟩) | ⟨e, h⟩)
      · exact .inl h
      · exact .inr ⟨rfl, .inl h⟩
      · cases e
        exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
  label_eq _ := rfl

/-- An outer isomorphism and isomorphisms between corresponding blocks
give an isomorphism of substitutions. -/
def congrBlocks {P Q : Pomset.{u} A} {f g : A → Pomset.{u} B}
    (i : Iso P Q)
    (d : ∀ e, Iso (f (P.label e)) (g (Q.label (i.toEquiv e)))) :
    Iso (P.bind f) (Q.bind g) where
  toEquiv := Equiv.sigmaCongr i.toEquiv (fun e => (d e).toEquiv)
  lt_iff := by
    rintro ⟨e, x⟩ ⟨e', y⟩
    change (Q.bind g).lt ⟨i.toEquiv e, (d e).toEquiv x⟩
      ⟨i.toEquiv e', (d e').toEquiv y⟩ ↔ _
    constructor
    · rintro (h | ⟨same, h⟩)
      · exact .inl ((i.lt_iff e e').mp h)
      · have eq := i.toEquiv.injective same
        subst e'
        exact .inr ⟨rfl, ((d e).lt_iff x y).mp h⟩
    · rintro (h | ⟨rfl, h⟩)
      · exact .inl ((i.lt_iff e e').mpr h)
      · exact .inr ⟨rfl, ((d e).lt_iff x y).mpr h⟩
  label_eq p := (d p.1).label_eq p.2

def adjust {f g : A → Pomset.{u} B} (d : ∀ a, Iso (f a) (g a))
    {a b : A} (h : b = a) : Iso (f a) (g b) :=
  h.symm ▸ d a

def congr {P Q : Pomset.{u} A} {f g : A → Pomset.{u} B}
    (i : Iso P Q) (d : ∀ a, Iso (f a) (g a)) :
    Iso (P.bind f) (Q.bind g) :=
  congrBlocks i (fun e => adjust d (i.label_eq e))

theorem iso_ext {P Q : Pomset.{u} A} {i j : Iso P Q}
    (h : i.toEquiv = j.toEquiv) : i = j := by
  cases i; cases j; cases h; rfl

private theorem adjust_trans {f g h : A → Pomset.{u} B}
    (d : ∀ a, Iso (f a) (g a)) (k : ∀ a, Iso (g a) (h a))
    {a b c : A} (ab : b = a) (bc : c = b) (x : (f a).E) :
    (adjust (fun a => (d a).trans (k a)) (bc.trans ab)).toEquiv x =
      (adjust k bc).toEquiv ((adjust d ab).toEquiv x) := by
  subst b; subst c
  change ((d a).trans (k a)).toEquiv x = (k a).toEquiv ((d a).toEquiv x)
  rw [Iso.trans_toEquiv]
  rfl

theorem congr_refl (P : Pomset.{u} A) (f : A → Pomset.{u} B) :
    congr (Iso.refl P) (fun a => Iso.refl (f a)) = Iso.refl (P.bind f) := by
  apply iso_ext
  have hp : Iso.refl P = ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩ :=
    iso_ext (Iso.refl_toEquiv P)
  rw [hp, Iso.refl_toEquiv]
  apply Equiv.ext
  rintro ⟨e, x⟩
  change (⟨e, (Iso.refl (f (P.label e))).toEquiv x⟩ : (P.bind f).E) = ⟨e, x⟩
  rw [Iso.refl_toEquiv]
  rfl

theorem congr_trans {P Q R : Pomset.{u} A} {f g h : A → Pomset.{u} B}
    (i : Iso P Q) (j : Iso Q R) (d : ∀ a, Iso (f a) (g a)) (k : ∀ a, Iso (g a) (h a)) :
    congr (i.trans j) (fun a => (d a).trans (k a)) = (congr i d).trans (congr j k) := by
  apply iso_ext
  have hij : i.trans j = ⟨i.toEquiv.trans j.toEquiv,
      fun _ _ => (j.lt_iff _ _).trans (i.lt_iff _ _),
      fun _ => (j.label_eq _).trans (i.label_eq _)⟩ := iso_ext (Iso.trans_toEquiv i j)
  rw [hij, Iso.trans_toEquiv]
  apply Equiv.ext
  rintro ⟨e, x⟩
  exact congrArg (fun y => (⟨j.toEquiv (i.toEquiv e), y⟩ : (R.bind h).E))
    (adjust_trans d k (i.label_eq e) (j.label_eq (i.toEquiv e)) x)

theorem single_natural {P Q : Pomset.{u} A} (i : Iso P Q) :
    (congr i (fun a => Iso.refl (single a))).trans (show Iso (Q.bind single) Q from mapIso Q id) =
      (show Iso (P.bind single) P from mapIso P id).trans i := by
  apply iso_ext
  rw [Iso.trans_toEquiv, Iso.trans_toEquiv]
  exact Equiv.ext fun _ => rfl

private theorem adjust_assoc (f : A → Pomset.{u} B) (g : B → Pomset.{u} C)
    {a b : A} (h : b = a) (x : (f a).E) (y : (g ((f a).label x)).E) :
    let i := adjust (fun a => Iso.refl (f a)) h
    (⟨i.toEquiv x, (adjust (fun c => Iso.refl (g c)) (i.label_eq x)).toEquiv y⟩ :
      ((f b).bind g).E) =
      (adjust (fun a => Iso.refl ((f a).bind g)) h).toEquiv ⟨x, y⟩ := by
  subst b
  have ha : Iso.refl (f a) = ⟨Equiv.refl _, fun _ _ => Iff.rfl, fun _ => rfl⟩ :=
    iso_ext (Iso.refl_toEquiv _)
  dsimp only [adjust]
  rw [ha, Iso.refl_toEquiv, Iso.refl_toEquiv]
  rfl

theorem assoc_natural {P Q : Pomset.{u} A} (i : Iso P Q)
    (f : A → Pomset.{u} B) (g : B → Pomset.{u} C) :
    (congr (congr i (fun a => Iso.refl (f a))) (fun b => Iso.refl (g b))).trans (assoc Q f g) =
      (assoc P f g).trans (congr i (fun a => Iso.refl ((f a).bind g))) := by
  apply iso_ext
  rw [Iso.trans_toEquiv, Iso.trans_toEquiv]
  apply Equiv.ext
  rintro ⟨⟨e, x⟩, y⟩
  exact congrArg (fun z => (⟨i.toEquiv e, z⟩ : (Q.bind (fun a => (f a).bind g)).E))
    (adjust_assoc f g (i.label_eq e) x y)

end Silmaril.Proofs.Semantics.Pomset.Substitution

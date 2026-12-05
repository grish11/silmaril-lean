module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Sigma

/-!
# Pomsets: proofs of the algebraic laws

Proofs behind `Silmaril.Semantics.Pomset.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Pomset

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w x

variable {L : Type v}

/-! ## Isomorphisms -/

def isoRefl (P : Pomset.{u} L) : Iso P P where
  toEquiv := Equiv.refl _
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def isoSymm {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) : Iso Q P where
  toEquiv := e.toEquiv.symm
  lt_iff a b := by
    rw [← e.lt_iff]; simp
  label_eq a := by
    rw [← e.label_eq]; simp

def isoTrans {P : Pomset.{u} L} {Q : Pomset.{w} L} {R : Pomset.{x} L}
    (e : Iso P Q) (f : Iso Q R) : Iso P R where
  toEquiv := e.toEquiv.trans f.toEquiv
  lt_iff a b := by simp [f.lt_iff, e.lt_iff]
  label_eq a := by simp [f.label_eq, e.label_eq]

/-! ## Parallel composition -/

def parComm (P Q : Pomset.{u} L) : Iso (par P Q) (par Q P) where
  toEquiv := Equiv.sumComm _ _
  lt_iff a b := by cases a <;> cases b <;> rfl
  label_eq a := by cases a <;> rfl

def parAssoc (P Q R : Pomset.{u} L) : Iso (par (par P Q) R) (par P (par Q R)) where
  toEquiv := Equiv.sumAssoc _ _ _
  lt_iff a b := by
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> rfl
  label_eq a := by rcases a with (a | a) | a <;> rfl

def parEmpty (P : Pomset.{u} L) : Iso (par P empty) P where
  toEquiv := Equiv.sumEmpty _ _
  lt_iff a b := by
    rcases a with a | a
    · rcases b with b | b
      · rfl
      · exact b.elim
    · exact a.elim
  label_eq a := by
    rcases a with a | a
    · rfl
    · exact a.elim

def emptyPar (P : Pomset.{u} L) : Iso (par empty P) P :=
  isoTrans (parComm _ _) (parEmpty P)

def parCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (par P Q) (par P' Q') where
  toEquiv := Equiv.sumCongr e.toEquiv f.toEquiv
  lt_iff a b := by
    rcases a with a | a <;> rcases b with b | b
    · exact e.lt_iff a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact f.lt_iff a b
  label_eq a := by
    rcases a with a | a
    · exact e.label_eq a
    · exact f.label_eq a

/-! ## Concatenation -/

def concatAssoc (P Q R : Pomset.{u} L) : Iso (concat (concat P Q) R) (concat P (concat Q R)) where
  toEquiv := Equiv.sumAssoc _ _ _
  lt_iff a b := by
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> rfl
  label_eq a := by rcases a with (a | a) | a <;> rfl

def concatEmpty (P : Pomset.{u} L) : Iso (concat P empty) P where
  toEquiv := Equiv.sumEmpty _ _
  lt_iff a b := by
    rcases a with a | a
    · rcases b with b | b
      · rfl
      · exact b.elim
    · exact a.elim
  label_eq a := by
    rcases a with a | a
    · rfl
    · exact a.elim

def emptyConcat (P : Pomset.{u} L) : Iso (concat empty P) P where
  toEquiv := Equiv.emptySum _ _
  lt_iff a b := by
    rcases a with a | a
    · exact a.elim
    · rcases b with b | b
      · exact b.elim
      · rfl
  label_eq a := by
    rcases a with a | a
    · exact a.elim
    · rfl

def concatCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (concat P Q) (concat P' Q') where
  toEquiv := Equiv.sumCongr e.toEquiv f.toEquiv
  lt_iff a b := by
    rcases a with a | a <;> rcases b with b | b
    · exact e.lt_iff a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact f.lt_iff a b
  label_eq a := by
    rcases a with a | a
    · exact e.label_eq a
    · exact f.label_eq a

/-! ## Sequential composition -/

/-- The induced sub-pomset on all events is the pomset itself. -/
def inducedTop (P : Pomset.{u} L) (S : P.E → Prop) (h : ∀ e, S e) : Iso (P.induced S) P where
  toEquiv := Equiv.subtypeUnivEquiv h
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

def seqOfFinite (P Q : Pomset.{u} L) (h : Finite P.E) : Iso (seq P Q) (concat P Q) :=
  inducedTop _ _ fun _ => Or.inr h

/-- When the left operand is infinite only its events survive. -/
def seqOfInfinite (P Q : Pomset.{u} L) (h : ¬ Finite P.E) : Iso (seq P Q) P where
  toEquiv :=
    { toFun := fun s => Sum.getLeft s.1 (by
          rcases s with ⟨s, hs⟩
          rcases hs with hs | hs
          · exact hs
          · exact (h hs).elim)
      invFun := fun a => ⟨.inl a, Or.inl rfl⟩
      left_inv := by
        rintro ⟨s, hs⟩
        rcases s with s | s
        · rfl
        · rcases hs with hs | hs
          · simp at hs
          · exact (h hs).elim
      right_inv := fun _ => rfl }
  lt_iff a b := by
    rcases a with ⟨a | a, ha⟩
    · rcases b with ⟨b | b, hb⟩
      · rfl
      · rcases hb with hb | hb
        · simp at hb
        · exact (h hb).elim
    · rcases ha with ha | ha
      · simp at ha
      · exact (h ha).elim
  label_eq a := by
    rcases a with ⟨a | a, ha⟩
    · rfl
    · rcases ha with ha | ha
      · simp at ha
      · exact (h ha).elim

/-! ## Finite height and linearity -/

theorem finiteHeight_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q)
    (h : P.FiniteHeight) : Q.FiniteHeight := by
  intro b
  have hb := h (e.toEquiv.symm b)
  refine Finite.of_surjective (fun a : P.below (e.toEquiv.symm b) => (⟨e.toEquiv a.1, ?_⟩ :
    Q.below b)) ?_
  · have := (e.lt_iff a.1 (e.toEquiv.symm b)).2 a.2
    simpa [below] using this
  · rintro ⟨c, hc⟩
    refine ⟨⟨e.toEquiv.symm c, ?_⟩, by simp⟩
    show P.lt _ _
    rw [← e.lt_iff]
    simpa using (show Q.lt c b from hc)

theorem finiteHeight_par {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (par P Q).FiniteHeight := by
  intro b
  rcases b with b | b
  · have := hP b
    refine Finite.of_surjective (fun a : P.below b => (⟨.inl a.1, a.2⟩ : (par P Q).below (.inl b)))
      ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨⟨c, hc⟩, rfl⟩
    · exact hc.elim
  · have := hQ b
    refine Finite.of_surjective (fun a : Q.below b => (⟨.inr a.1, a.2⟩ : (par P Q).below (.inr b)))
      ?_
    rintro ⟨c | c, hc⟩
    · exact hc.elim
    · exact ⟨⟨c, hc⟩, rfl⟩

theorem finiteHeight_concat {P Q : Pomset.{u} L} [hfin : Finite P.E] (hP : P.FiniteHeight)
    (hQ : Q.FiniteHeight) : (concat P Q).FiniteHeight := by
  intro b
  rcases b with b | b
  · have := hP b
    refine Finite.of_surjective
      (fun a : P.below b => (⟨.inl a.1, a.2⟩ : (concat P Q).below (.inl b))) ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨⟨c, hc⟩, rfl⟩
    · exact hc.elim
  · have := hQ b
    refine Finite.of_surjective
      (fun a : P.E ⊕ Q.below b => match a with
        | .inl a => (⟨.inl a, trivial⟩ : (concat P Q).below (.inr b))
        | .inr a => ⟨.inr a.1, a.2⟩) ?_
    rintro ⟨c | c, hc⟩
    · exact ⟨.inl c, rfl⟩
    · exact ⟨.inr ⟨c, hc⟩, rfl⟩

theorem finiteHeight_induced {P : Pomset.{u} L} (S : P.E → Prop) (hP : P.FiniteHeight) :
    (P.induced S).FiniteHeight := by
  intro b
  have := hP b.1
  refine Finite.of_injective (fun a : (P.induced S).below b => (⟨a.1.1, a.2⟩ : P.below b.1)) ?_
  rintro ⟨⟨a, ha⟩, _⟩ ⟨⟨c, hc⟩, _⟩ h
  have h' : a = c := congrArg Subtype.val h
  subst h'
  rfl

theorem finiteHeight_seq {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (seq P Q).FiniteHeight := by
  by_cases h : Finite P.E
  · exact finiteHeight_of_iso (isoSymm (seqOfFinite P Q h)) (finiteHeight_concat hP hQ)
  · exact finiteHeight_of_iso (isoSymm (seqOfInfinite P Q h)) hP

theorem isLinear_ofList (l : List L) : (ofList l).IsLinear := by
  intro a b
  rcases lt_trichotomy (α := Fin l.length) a b with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem finiteHeight_ofList (l : List L) : (ofList l).FiniteHeight := fun _ =>
  Subtype.finite (α := Fin l.length)

theorem finiteHeight_omegaSeq {Q : ℕ → Pomset.{u} L} (hQ : ∀ n, (Q n).FiniteHeight) :
    (omegaSeq Q).FiniteHeight := by
  rintro ⟨⟨n, a⟩, ha⟩
  have hfin : ∀ m : Fin n, Finite (Q m).E := fun m => ha m m.2
  have := hQ n a
  refine Finite.of_surjective
    (fun x : (Σ m : Fin n, (Q m).E) ⊕ (Q n).below a => match x with
      | .inl ⟨m, b⟩ => (⟨⟨⟨m, b⟩, fun k hk => ha k (Nat.lt_trans hk m.2)⟩, Or.inl m.2⟩ :
          (omegaSeq Q).below ⟨⟨n, a⟩, ha⟩)
      | .inr b => ⟨⟨⟨n, b.1⟩, ha⟩, Or.inr ⟨rfl, b.2⟩⟩) ?_
  rintro ⟨⟨⟨m, b⟩, hb⟩, hlt⟩
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · exact ⟨.inl ⟨⟨m, hlt⟩, b⟩, rfl⟩
  · exact ⟨.inr ⟨b, hlt⟩, rfl⟩

end Silmaril.Proofs.Semantics.Pomset

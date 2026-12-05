module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Pomset
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Pairing buffer writes with global writes

The invariant behind Lemma 4.1, for a pomset `P` run from buffer `L` to buffer `L'`.
The *sources* are the entries of `L`, oldest first, followed by the buffer writes of
`P`. The *targets* are the global writes of `P`, followed by the entries of `L'`.
A `Pairing P L L'` is an isomorphism of these, both ordered lexicographically, that
preserves `(location, value)` and puts each buffer write below its global write.
With `L = L' = []` it is exactly an `ω` (`Pairing.balancing`).

Pairings exist for single actions, flushes and buffer writes, and they compose
along finite `;` and along `∥` of closed pairings.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Relation isomorphisms -/

section Rel

variable {α β γ α' β' : Type*}

/-- `(α ⊕ₗ β) ⊕ₗ γ ≃r α ⊕ₗ (β ⊕ₗ γ)`. -/
def lexAssoc (r : α → α → Prop) (s : β → β → Prop) (t : γ → γ → Prop) :
    Sum.Lex (Sum.Lex r s) t ≃r Sum.Lex r (Sum.Lex s t) :=
  ⟨Equiv.sumAssoc α β γ, by rintro ((a | a) | a) ((b | b) | b) <;> simp⟩

@[simp] theorem lexAssoc_inl_inl {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (a : α) : lexAssoc r s t (.inl (.inl a)) = .inl a := rfl
@[simp] theorem lexAssoc_inl_inr {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (a : β) : lexAssoc r s t (.inl (.inr a)) = .inr (.inl a) := rfl
@[simp] theorem lexAssoc_inr {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (a : γ) : lexAssoc r s t (.inr a) = .inr (.inr a) := rfl
@[simp] theorem lexAssoc_symm_inl {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (a : α) : (lexAssoc r s t).symm (.inl a) = .inl (.inl a) := rfl
@[simp] theorem lexAssoc_symm_inr_inl {r : α → α → Prop} {s : β → β → Prop}
    {t : γ → γ → Prop} (a : β) : (lexAssoc r s t).symm (.inr (.inl a)) = .inl (.inr a) := rfl
@[simp] theorem lexAssoc_symm_inr_inr {r : α → α → Prop} {s : β → β → Prop}
    {t : γ → γ → Prop} (a : γ) : (lexAssoc r s t).symm (.inr (.inr a)) = .inr a := rfl

@[simp] theorem sumLexCongr_inl {r : α → α → Prop} {r' : α' → α' → Prop} {s : β → β → Prop}
    {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : α) :
    RelIso.sumLexCongr e₁ e₂ (.inl a) = .inl (e₁ a) := rfl
@[simp] theorem sumLexCongr_inr {r : α → α → Prop} {r' : α' → α' → Prop} {s : β → β → Prop}
    {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : β) :
    RelIso.sumLexCongr e₁ e₂ (.inr a) = .inr (e₂ a) := rfl
@[simp] theorem sumLexCongr_symm_inl {r : α → α → Prop} {r' : α' → α' → Prop}
    {s : β → β → Prop} {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : α') :
    (RelIso.sumLexCongr e₁ e₂).symm (.inl a) = .inl (e₁.symm a) := rfl
@[simp] theorem sumLexCongr_symm_inr {r : α → α → Prop} {r' : α' → α' → Prop}
    {s : β → β → Prop} {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : β') :
    (RelIso.sumLexCongr e₁ e₂).symm (.inr a) = .inr (e₂.symm a) := rfl

/-- `LiftRel` (disjoint union of relations) respects isomorphism. -/
def liftRelCongr {r : α → α → Prop} {r' : α' → α' → Prop} {s : β → β → Prop}
    {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') : Sum.LiftRel r s ≃r Sum.LiftRel r' s' :=
  ⟨Equiv.sumCongr e₁.toEquiv e₂.toEquiv, by
    rintro (a | a) (b | b) <;> simp [e₁.map_rel_iff, e₂.map_rel_iff]⟩

/-- The order of `Fin n`. -/
def finLt (n : ℕ) (i j : Fin n) : Prop := i < j

/-- `Fin m ⊕ₗ Fin n ≃r Fin (m + n)`. -/
def finAppend (m n : ℕ) : Sum.Lex (finLt m) (finLt n) ≃r finLt (m + n) :=
  ⟨finSumFinEquiv, by
    unfold finLt
    rintro (a | a) (b | b) <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Sum.lex_inl_inl,
        Sum.lex_inr_inr, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] <;>
      simp [Sum.Lex.sep] <;> omega⟩

/-- `Fin m ≃r Fin n` for `m = n`. -/
def finCast {m n : ℕ} (h : m = n) : finLt m ≃r finLt n :=
  ⟨finCongr h, by unfold finLt; intro a b; simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]⟩

@[simp] theorem finAppend_apply (m n : ℕ) (x : Fin m ⊕ Fin n) :
    finAppend m n x = finSumFinEquiv x := rfl

@[simp] theorem finAppend_symm_apply (m n : ℕ) (x : Fin (m + n)) :
    (finAppend m n).symm x = finSumFinEquiv.symm x := rfl

@[simp] theorem finCast_apply {m n : ℕ} (h : m = n) (x : Fin m) : finCast h x = Fin.cast h x := rfl

@[simp] theorem emptySumLex_symm_apply' {r : α → α → Prop} {s : β → β → Prop} [IsEmpty α]
    (x : β) : (RelIso.emptySumLex r s).symm x = .inr x := rfl

@[simp] theorem sumLexEmpty_symm_apply' {r : α → α → Prop} {s : β → β → Prop} [IsEmpty β]
    (x : α) : (RelIso.sumLexEmpty r s).symm x = .inl x := rfl

@[simp] theorem sumLexEmpty_inl {r : α → α → Prop} {s : β → β → Prop} [IsEmpty β]
    (x : α) : RelIso.sumLexEmpty r s (.inl x) = x := rfl

@[simp] theorem emptySumLex_inr {r : α → α → Prop} {s : β → β → Prop} [IsEmpty α]
    (x : β) : RelIso.emptySumLex r s (.inr x) = x := rfl

end Rel

/-! ## Slots -/

/-- The `(location, value)` written by a global or buffer write. -/
def entry : Act Loc Val → Option (Loc × Val)
  | .write x v => some (x, v)
  | .bufWrite x v => some (x, v)
  | _ => none

/-- Events of `P` whose label satisfies `p`. -/
abbrev Ev (P : TPomset Loc Val) (p : Act Loc Val → Prop) := {e : P.E // p (P.label e)}

/-- The order of `P` on the events with labels in `p`. -/
def ltOn (P : TPomset Loc Val) (p : Act Loc Val → Prop) (a b : Ev P p) : Prop := P.lt a.1 b.1

/-- Buffer writes. -/
abbrev BW (P : TPomset Loc Val) := Ev P Act.IsBufWrite

/-- Global writes. -/
abbrev GW (P : TPomset Loc Val) := Ev P Act.IsWrite

/-- Entries of the sources: initial buffer, then buffer writes. -/
def srcEntry (L : Buf Loc Val) (P : TPomset Loc Val) : Fin L.length ⊕ BW P → Option (Loc × Val) :=
  Sum.elim (fun i => some (L.get i)) fun b => entry (P.label b.1)

/-- Entries of the targets: global writes, then final buffer. -/
def tgtEntry (P : TPomset Loc Val) (L : Buf Loc Val) : GW P ⊕ Fin L.length → Option (Loc × Val) :=
  Sum.elim (fun w => entry (P.label w.1)) fun j => some (L.get j)

/-- The pairing of sources with targets. -/
structure Pairing (P : TPomset Loc Val) (L L' : Buf Loc Val) where
  f : Sum.Lex (finLt L.length) (ltOn P Act.IsBufWrite) ≃r
    Sum.Lex (ltOn P Act.IsWrite) (finLt L'.length)
  entry_eq : ∀ s, tgtEntry P L' (f s) = srcEntry L P s
  causal : ∀ b w, f (.inr b) = .inl w → P.lt b.1 w.1

/-! ## Moving events along maps of pomsets -/

/-- An isomorphism restricts to the events with labels in `p`. -/
def evIso {P Q : TPomset Loc Val} (e : Iso P Q) (p : Act Loc Val → Prop) :
    ltOn P p ≃r ltOn Q p :=
  ⟨e.toEquiv.subtypeEquiv fun a => by rw [e.label_eq], fun {a b} => e.lt_iff a.1 b.1⟩

@[simp] theorem evIso_val {P Q : TPomset Loc Val} (e : Iso P Q) (p : Act Loc Val → Prop)
    (a : Ev P p) : (evIso e p a).1 = e.toEquiv a.1 := rfl

@[simp] theorem evIso_symm_val {P Q : TPomset Loc Val} (e : Iso P Q) (p : Act Loc Val → Prop)
    (a : Ev Q p) : ((evIso e p).symm a).1 = e.toEquiv.symm a.1 := rfl

/-- Pairings transport along isomorphisms. -/
def Pairing.ofIso {P Q : TPomset Loc Val} {L L' : Buf Loc Val} (e : Iso P Q)
    (h : Pairing P L L') : Pairing Q L L' where
  f := (RelIso.sumLexCongr (RelIso.refl _) (evIso e _)).symm.trans
    (h.f.trans (RelIso.sumLexCongr (evIso e _) (RelIso.refl _)))
  entry_eq s := by
    have hs : ∀ t, tgtEntry Q L'
        (RelIso.sumLexCongr (evIso e _) (RelIso.refl (finLt L'.length)) t) =
        tgtEntry P L' t := by
      rintro (t | t)
      · simp [tgtEntry, e.label_eq]
      · rfl
    rcases s with s | s
    · simp only [RelIso.trans_apply, sumLexCongr_symm_inl, hs, h.entry_eq]
      rfl
    · simp only [RelIso.trans_apply, sumLexCongr_symm_inr, hs, h.entry_eq]
      simp only [srcEntry, Sum.elim_inr, evIso_symm_val]
      rw [← e.label_eq (e.toEquiv.symm s.1), Equiv.apply_symm_apply]
  causal b w hw := by
    simp only [RelIso.trans_apply, sumLexCongr_symm_inr] at hw
    rcases hf : h.f (.inr ((evIso e _).symm b)) with w' | j
    · rw [hf] at hw
      simp only [sumLexCongr_inl, Sum.inl.injEq] at hw
      subst hw
      have := h.causal _ _ hf
      have h' := (e.lt_iff _ _).2 this
      simpa using h'
    · rw [hf] at hw
      simp at hw

/-! ## Base cases -/

theorem isEmpty_ev_single {a : Act Loc Val} {p : Act Loc Val → Prop} (h : ¬ p a) :
    IsEmpty (Ev (single a) p) := ⟨fun e => h e.2⟩

/-- An action that is neither kind of write leaves the buffer alone. -/
def Pairing.single {a : Act Loc Val} (hw : ¬ a.IsWrite) (hb : ¬ a.IsBufWrite) (L : Buf Loc Val) :
    Pairing (single a) L L :=
  haveI := isEmpty_ev_single (p := Act.IsWrite) hw
  haveI := isEmpty_ev_single (p := Act.IsBufWrite) hb
  { f := (RelIso.sumLexEmpty _ _).trans (RelIso.emptySumLex _ _).symm
    entry_eq := by
      rintro (i | b)
      · rfl
      · exact isEmptyElim b
    causal := fun b => isEmptyElim b }

/-- The single buffer write. -/
def bwSingle (x : Loc) (v : Val) : ltOn (Pomset.single (.bufWrite x v)) Act.IsBufWrite ≃r finLt 1 :=
  ⟨⟨fun _ => 0, fun _ => ⟨PUnit.unit, trivial⟩, fun _ => rfl, fun i => Subsingleton.elim _ _⟩,
    fun {_ _} => by simp [finLt, ltOn, Pomset.single]⟩

/-- A buffer write `x̄ := v` appends `x := v` to the buffer. -/
def Pairing.bufWrite (x : Loc) (v : Val) (L : Buf Loc Val) :
    Pairing (Pomset.single (.bufWrite x v)) L (L ++ [(x, v)]) :=
  haveI := isEmpty_ev_single (a := Act.bufWrite x v) (p := Act.IsWrite) fun h => h
  { f := (RelIso.sumLexCongr (RelIso.refl (finLt L.length)) (bwSingle x v)).trans <|
      (finAppend L.length 1).trans <| (finCast (by simp)).trans (RelIso.emptySumLex _ _).symm
    entry_eq := by
      rintro (i | b)
      · simp [srcEntry, tgtEntry, List.getElem_append_left]
      · simp only [RelIso.trans_apply, sumLexCongr_inr, finAppend_apply, finCast_apply,
          emptySumLex_symm_apply', srcEntry, tgtEntry, Sum.elim_inr, finSumFinEquiv_apply_right]
        simp [bwSingle, entry, Pomset.single]
    causal := fun _ w => isEmptyElim w }

/-- Positions of a flushed buffer. -/
def bufEquiv (L : Buf Loc Val) : (Buf.pomset L).E ≃ Fin L.length :=
  finCongr (List.length_map _)

theorem bufEquiv_label (L : Buf Loc Val) (i : Fin L.length) :
    (Buf.pomset L).label ((bufEquiv L).symm i) = .write L[i].1 L[i].2 := by
  simp [bufEquiv, Buf.pomset, ofList]
  constructor <;> rfl

theorem buf_label (L : Buf Loc Val) (i : (Buf.pomset L).E) :
    (Buf.pomset L).label i = .write L[bufEquiv L i].1 L[bufEquiv L i].2 := by
  rw [← bufEquiv_label, Equiv.symm_apply_apply]

theorem buf_lt_iff (L : Buf Loc Val) (a b : (Buf.pomset L).E) :
    (Buf.pomset L).lt a b ↔ bufEquiv L a < bufEquiv L b := by
  simp only [bufEquiv, Fin.lt_def]
  rfl

/-- The global writes of a flushed buffer, in order. -/
def bufGW (L : Buf Loc Val) : ltOn (Buf.pomset L) Act.IsWrite ≃r finLt L.length :=
  ⟨(Equiv.subtypeUnivEquiv fun i => by rw [buf_label]; trivial).trans (bufEquiv L),
    fun {a b} => (buf_lt_iff L a.1 b.1).symm⟩

@[simp] theorem bufGW_symm_val (L : Buf Loc Val) (i : Fin L.length) :
    ((bufGW L).symm i).1 = (bufEquiv L).symm i := rfl

theorem isEmpty_bufBW (L : Buf Loc Val) : IsEmpty (Ev (Buf.pomset L) Act.IsBufWrite) :=
  ⟨fun e => by have := e.2; rw [buf_label] at this; exact this⟩

/-- Flushing the prefix `L₁` of `L₁ ++ L₂` leaves `L₂`. -/
def Pairing.flush (L₁ L₂ : Buf Loc Val) : Pairing (Buf.pomset L₁) (L₁ ++ L₂) L₂ :=
  haveI := isEmpty_bufBW L₁
  { f := (RelIso.sumLexEmpty _ _).trans <| (finCast (List.length_append)).trans <|
      (finAppend L₁.length L₂.length).symm.trans
        (RelIso.sumLexCongr (bufGW L₁).symm (RelIso.refl _))
    entry_eq := by
      rintro (i | b)
      · simp only [RelIso.trans_apply, sumLexEmpty_inl, finCast_apply, finAppend_symm_apply]
        rcases h : finSumFinEquiv.symm (Fin.cast List.length_append i) with a | a
        · have hi : (i : ℕ) = a := by
            have := congrArg Fin.val (finSumFinEquiv.symm_apply_eq.1 h)
            simpa using this
          simp only [sumLexCongr_inl, srcEntry, tgtEntry, Sum.elim_inl, bufGW_symm_val,
            bufEquiv_label, entry]
          simp [hi, List.getElem_append_left]
        · have hi : (i : ℕ) = L₁.length + a := by
            have := congrArg Fin.val (finSumFinEquiv.symm_apply_eq.1 h)
            simpa using this
          simp [srcEntry, tgtEntry, hi, List.getElem_append_right]
      · exact isEmptyElim b
    causal := fun b => isEmptyElim b }

/-! ## Composition -/

/-- Events of a disjoint union with labels in `p`, split by side. -/
def evSum (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) :
    {s : P.E ⊕ Q.E // p (Sum.elim P.label Q.label s)} ≃ Ev P p ⊕ Ev Q p where
  toFun s := match s with
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr a, h⟩ => .inr ⟨a, h⟩
  invFun s := match s with
    | .inl a => ⟨.inl a.1, a.2⟩
    | .inr a => ⟨.inr a.1, a.2⟩
  left_inv s := by rcases s with ⟨a | a, h⟩ <;> rfl
  right_inv s := by rcases s with a | a <;> rfl

@[simp] theorem evSum_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : P.E) (h) :
    evSum P Q p ⟨.inl a, h⟩ = .inl ⟨a, h⟩ := rfl

@[simp] theorem evSum_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : Q.E) (h) :
    evSum P Q p ⟨.inr a, h⟩ = .inr ⟨a, h⟩ := rfl

@[simp] theorem evSum_symm_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : Ev P p) :
    (evSum P Q p).symm (.inl a) = ⟨.inl a.1, a.2⟩ := rfl

@[simp] theorem evSum_symm_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : Ev Q p) :
    (evSum P Q p).symm (.inr a) = ⟨.inr a.1, a.2⟩ := rfl

/-- Events of a concatenation, split by side. -/
def evConcat (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) :
    ltOn (concat P Q) p ≃r Sum.Lex (ltOn P p) (ltOn Q p) :=
  ⟨evSum P Q p, fun {a b} => by
    rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
    exacts [Sum.lex_inl_inl, ⟨fun _ => trivial, fun _ => Sum.Lex.sep _ _⟩,
      ⟨fun h => (Sum.lex_inr_inl h).elim, False.elim⟩, Sum.lex_inr_inr]⟩

/-- Events of a parallel composition, split by side. -/
def evPar (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) :
    ltOn (par P Q) p ≃r Sum.LiftRel (ltOn P p) (ltOn Q p) :=
  ⟨evSum P Q p, fun {a b} => by
    rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
    exacts [Sum.liftRel_inl_inl, ⟨fun h => (Sum.not_liftRel_inl_inr h).elim, False.elim⟩,
      ⟨fun h => (Sum.not_liftRel_inr_inl h).elim, False.elim⟩, Sum.liftRel_inr_inr]⟩

@[simp] theorem evConcat_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : P.E)
    (h : p ((concat P Q).label (.inl a))) : evConcat P Q p ⟨.inl a, h⟩ = .inl ⟨a, h⟩ := rfl

@[simp] theorem evConcat_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : Q.E)
    (h : p ((concat P Q).label (.inr a))) : evConcat P Q p ⟨.inr a, h⟩ = .inr ⟨a, h⟩ := rfl

@[simp] theorem evConcat_symm_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop)
    (a : Ev P p) : (evConcat P Q p).symm (.inl a) = ⟨.inl a.1, a.2⟩ := rfl

@[simp] theorem evConcat_symm_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop)
    (a : Ev Q p) : (evConcat P Q p).symm (.inr a) = ⟨.inr a.1, a.2⟩ := rfl

@[simp] theorem evPar_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : P.E)
    (h : p ((par P Q).label (.inl a))) : evPar P Q p ⟨.inl a, h⟩ = .inl ⟨a, h⟩ := rfl

@[simp] theorem evPar_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop) (a : Q.E)
    (h : p ((par P Q).label (.inr a))) : evPar P Q p ⟨.inr a, h⟩ = .inr ⟨a, h⟩ := rfl

@[simp] theorem evPar_symm_inl (P Q : TPomset Loc Val) (p : Act Loc Val → Prop)
    (a : Ev P p) : (evPar P Q p).symm (.inl a) = ⟨.inl a.1, a.2⟩ := rfl

@[simp] theorem evPar_symm_inr (P Q : TPomset Loc Val) (p : Act Loc Val → Prop)
    (a : Ev Q p) : (evPar P Q p).symm (.inr a) = ⟨.inr a.1, a.2⟩ := rfl

@[simp] theorem liftRelCongr_inl {α β α' β' : Type*} {r : α → α → Prop} {r' : α' → α' → Prop}
    {s : β → β → Prop} {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : α) :
    liftRelCongr e₁ e₂ (.inl a) = .inl (e₁ a) := rfl

@[simp] theorem liftRelCongr_inr {α β α' β' : Type*} {r : α → α → Prop} {r' : α' → α' → Prop}
    {s : β → β → Prop} {s' : β' → β' → Prop} (e₁ : r ≃r r') (e₂ : s ≃r s') (a : β) :
    liftRelCongr e₁ e₂ (.inr a) = .inr (e₂ a) := rfl

/-- Sequential composition of pairings along concatenation. -/
def Pairing.concat {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hP : Pairing P L M)
    (hQ : Pairing Q M C) : Pairing (concat P Q) L C where
  f := (RelIso.sumLexCongr (RelIso.refl _) (evConcat P Q _)).trans <|
    (lexAssoc _ _ _).symm.trans <|
    (RelIso.sumLexCongr hP.f (RelIso.refl _)).trans <|
    (lexAssoc _ _ _).trans <|
    (RelIso.sumLexCongr (RelIso.refl _) hQ.f).trans <|
    (lexAssoc _ _ _).symm.trans (RelIso.sumLexCongr (evConcat P Q _).symm (RelIso.refl _))
  entry_eq s := by
    -- entries of the intermediate slot types
    let E3 : (GW P ⊕ Fin M.length) ⊕ BW Q → Option (Loc × Val) :=
      Sum.elim (tgtEntry P M) fun b => entry (Q.label b.1)
    let E4 : GW P ⊕ (Fin M.length ⊕ BW Q) → Option (Loc × Val) :=
      Sum.elim (fun w => entry (P.label w.1)) (srcEntry M Q)
    let E5 : GW P ⊕ (GW Q ⊕ Fin C.length) → Option (Loc × Val) :=
      Sum.elim (fun w => entry (P.label w.1)) (tgtEntry Q C)
    have h3 : ∀ x, E3 (RelIso.sumLexCongr hP.f (RelIso.refl (ltOn Q Act.IsBufWrite)) x) =
        Sum.elim (srcEntry L P) (fun b => entry (Q.label b.1)) x := by
      rintro (x | x)
      · exact hP.entry_eq x
      · rfl
    have h4 : ∀ x, E4 (lexAssoc (ltOn P Act.IsWrite) (finLt M.length) (ltOn Q Act.IsBufWrite) x) =
        E3 x := by
      rintro ((x | x) | x) <;> rfl
    have h5 : ∀ x, E5 (RelIso.sumLexCongr (RelIso.refl (ltOn P Act.IsWrite)) hQ.f x) = E4 x := by
      rintro (x | x)
      · rfl
      · exact hQ.entry_eq x
    have h7 : ∀ x, tgtEntry (Pomset.concat P Q) C
        (RelIso.sumLexCongr (evConcat P Q _).symm (RelIso.refl (finLt C.length))
          ((lexAssoc (ltOn P Act.IsWrite) (ltOn Q Act.IsWrite) (finLt C.length)).symm x)) =
        E5 x := by
      rintro (x | x | x) <;> rfl
    have h1 : ∀ x, Sum.elim (srcEntry L P) (fun b => entry (Q.label b.1))
        ((lexAssoc (finLt L.length) (ltOn P Act.IsBufWrite) (ltOn Q Act.IsBufWrite)).symm
          (RelIso.sumLexCongr (RelIso.refl (finLt L.length)) (evConcat P Q _) x)) =
        srcEntry L (Pomset.concat P Q) x := by
      rintro (x | ⟨x | x, hx⟩) <;> rfl
    simp only [RelIso.trans_apply]
    rw [h7, h5, h4, h3, h1]
  causal b w hw := by
    rcases b with ⟨b | b, hb⟩
    · simp only [RelIso.trans_apply, sumLexCongr_inr, evConcat_inl, lexAssoc_symm_inr_inl,
        sumLexCongr_inl] at hw
      rcases h1 : hP.f (.inr ⟨b, hb⟩) with w₁ | m <;> rw [h1] at hw
      · simp only [lexAssoc_inl_inl, sumLexCongr_inl, RelIso.refl_apply, lexAssoc_symm_inl,
          evConcat_symm_inl, Sum.inl.injEq] at hw
        subst hw
        exact hP.causal _ _ h1
      · simp only [lexAssoc_inl_inr, sumLexCongr_inr] at hw
        rcases h2 : hQ.f (.inl m) with w₂ | c <;> rw [h2] at hw
        · simp only [lexAssoc_symm_inr_inl, sumLexCongr_inl, evConcat_symm_inr,
            Sum.inl.injEq] at hw
          subst hw
          exact trivial
        · simp at hw
    · simp only [RelIso.trans_apply, sumLexCongr_inr, evConcat_inr, lexAssoc_symm_inr_inr,
        RelIso.refl_apply, lexAssoc_inr] at hw
      rcases h2 : hQ.f (.inr ⟨b, hb⟩) with w₂ | c <;> rw [h2] at hw
      · simp only [lexAssoc_symm_inr_inl, sumLexCongr_inl, evConcat_symm_inr,
          Sum.inl.injEq] at hw
        subst hw
        exact hQ.causal _ _ h2
      · simp at hw

/-- `;` with a finite left operand composes pairings. -/
noncomputable def Pairing.seq {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hf : Finite P.E)
    (hP : Pairing P L M) (hQ : Pairing Q M C) : Pairing (seq P Q) L C :=
  (hP.concat hQ).ofIso (seqOfFinite P Q hf).symm

/-! ## Closed pairings -/

instance isEmpty_fin_nil : IsEmpty (Fin ([] : Buf Loc Val).length) :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- A pairing from and to the empty buffer is an isomorphism of buffer writes with
global writes. -/
def Pairing.closed {P : TPomset Loc Val} (h : Pairing P [] []) :
    ltOn P Act.IsBufWrite ≃r ltOn P Act.IsWrite :=
  (RelIso.emptySumLex _ _).symm.trans (h.f.trans (RelIso.sumLexEmpty _ _))

theorem Pairing.f_inr {P : TPomset Loc Val} (h : Pairing P [] []) (b : BW P) :
    h.f (.inr b) = .inl (h.closed b) := by
  rcases hb : h.f (.inr b) with w | j
  · simp [Pairing.closed, hb]
  · exact isEmptyElim j

theorem Pairing.closed_entry {P : TPomset Loc Val} (h : Pairing P [] []) (b : BW P) :
    entry (P.label (h.closed b).1) = entry (P.label b.1) := by
  have := h.entry_eq (.inr b)
  rw [h.f_inr] at this
  exact this

theorem Pairing.closed_lt {P : TPomset Loc Val} (h : Pairing P [] []) (b : BW P) :
    P.lt b.1 (h.closed b).1 :=
  h.causal _ _ (h.f_inr b)

/-- A closed pairing from an isomorphism of buffer writes with global writes. -/
def Pairing.ofClosed {P : TPomset Loc Val} (g : ltOn P Act.IsBufWrite ≃r ltOn P Act.IsWrite)
    (he : ∀ b, entry (P.label (g b).1) = entry (P.label b.1)) (hc : ∀ b, P.lt b.1 (g b).1) :
    Pairing P [] [] where
  f := (RelIso.emptySumLex _ _).trans (g.trans (RelIso.sumLexEmpty _ _).symm)
  entry_eq := by
    rintro (i | b)
    · exact isEmptyElim i
    · exact he b
  causal b w hw := by
    simp only [RelIso.trans_apply, emptySumLex_inr, sumLexEmpty_symm_apply', Sum.inl.injEq] at hw
    subst hw
    exact hc b

/-- Parallel composition of closed pairings. -/
def Pairing.par {P Q : TPomset Loc Val} (hP : Pairing P [] []) (hQ : Pairing Q [] []) :
    Pairing (par P Q) [] [] :=
  Pairing.ofClosed ((evPar P Q _).trans ((liftRelCongr hP.closed hQ.closed).trans
      (evPar P Q _).symm))
    (by
      rintro ⟨b | b, hb⟩
      · exact hP.closed_entry ⟨b, hb⟩
      · exact hQ.closed_entry ⟨b, hb⟩)
    (by
      rintro ⟨b | b, hb⟩
      · exact hP.closed_lt ⟨b, hb⟩
      · exact hQ.closed_lt ⟨b, hb⟩)

theorem eq_unbuffer_of_entry {a b : Act Loc Val} (ha : a.IsWrite) (hb : b.IsBufWrite)
    (h : entry a = entry b) : a = b.unbuffer := by
  cases a <;> cases b <;> simp_all [entry, Act.unbuffer, Act.IsWrite, Act.IsBufWrite]

/-- A closed pairing is Lemma 4.1's `ω`. -/
def Pairing.balancing {P : TPomset Loc Val} (h : Pairing P [] []) : Balancing P where
  toIso :=
    { toEquiv := h.closed.toEquiv
      lt_iff := fun _ _ => h.closed.map_rel_iff
      label_eq := fun b =>
        eq_unbuffer_of_entry (h.closed b).2 b.2 (h.closed_entry b) }
  lt_apply := h.closed_lt

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer

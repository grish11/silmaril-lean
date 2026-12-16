module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Defs
import Silmaril.SSA.IndexedProducts.Thms

/-! # Compatibility of the lower-tier expansions with the native inclusions -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers

open Silmaril.SSA.IndexedLambdaSSA Silmaril.SSA.IndexedLambdaSSA.Tiers
open Silmaril.SSA.IndexedProducts Silmaril.Isotope
open Morphism

variable {p : Profile} {ν Φ Ψ : Type*} {n k : Nat}

theorem fits_map (s : Bool) (g : Φ → Ψ) (a : Iter p ν Φ n) :
    Fits s (a.mapInstr g) ↔ Fits s a := by
  induction a <;> simp only [Fits, Iter.mapInstr, *]

theorem seq_quote (p : Profile) (a : LetSeq.LocallyNameless.Tm ν Φ n) :
    Fits false (Iter.quote p (Seq.embed a)) := by
  unfold Seq.embed
  induction a <;> simp [SeqCase.embed, CaseIter.embed, Iter.quote, Fits, Fin.forall_fin_succ, *]

theorem case_quote (p : Profile) (a : LetCase.LocallyNameless.Tm ν Φ n) :
    Fits true (Iter.quote p (CaseIter.embed a)) := by
  induction a <;> simp [CaseIter.embed, Iter.quote, Fits, Fin.forall_fin_succ, *]

private theorem project_embed {X : Type*} (e : X → LetIter.LocallyNameless.Tm ν Φ n)
    (l r : X → X) (hl : ∀ a, e (l a) = .let₂ (e a) (.bv 1))
    (hr : ∀ a, e (r a) = .let₂ (e a) (.bv 0)) (i : Fin k) (a : X) :
    e (field l r i a) = Iter.project i (e a) := by
  induction k generalizing a with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases (hl a) (fun j => (ih j (r a)).trans (congrArg (Iter.project j) (hr a))) i

private theorem tag_embed (i : Fin k) (a : LetCase.LocallyNameless.Tm ν Φ n) :
    CaseIter.embed (tag .inl .inr i a) = tag .inl .inr i (CaseIter.embed a) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.cases rfl (fun j => congrArg LetIter.LocallyNameless.Tm.inr (ih j)) i

private theorem dispatch_embed (a : LetCase.LocallyNameless.Tm ν Φ n)
    (b : Fin k → LetCase.LocallyNameless.Tm ν Φ (n + 1)) :
    CaseIter.embed (Case.dispatch a b) = Iter.dispatch (CaseIter.embed a) (fun i => CaseIter.embed (b i)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => simp only [Case.dispatch, Iter.dispatch, CaseIter.embed, ih, CaseIter.embed_underBinder]

theorem seq_expand (a : Iter p ν Φ n) (h : Fits false a) :
    Seq.embed (Seq.expand a h) = a.expand := by
  induction a with
  | fv | bv => rfl
  | op f a ih => exact congrArg (LetIter.LocallyNameless.Tm.op f) (ih h)
  | let₁ a b ha hb => exact congrArg₂ LetIter.LocallyNameless.Tm.let₁ (ha h.1) (hb h.2)
  | split s a b ha hb => exact congrArg₂ LetIter.LocallyNameless.Tm.let₂ (ha h.1) (hb h.2)
  | tuple s a ih =>
    exact (fold_map Seq.embed _ _ LetIter.LocallyNameless.Tm.pair (fun _ _ => rfl) _).trans
      (congrArg (fold .unit .pair) (funext fun i => ih i (h i)))
  | get s i a ih =>
    exact (project_embed Seq.embed _ _ (fun _ => rfl) (fun _ => rfl) i _).trans
      (congrArg (Iter.project i) (ih h))
  | inj | matchSum => cases h.1
  | iter => exact False.elim h

theorem case_expand (a : Iter p ν Φ n) (h : Fits true a) :
    CaseIter.embed (Case.expand a h) = a.expand := by
  induction a with
  | fv | bv => rfl
  | op f a ih => exact congrArg (LetIter.LocallyNameless.Tm.op f) (ih h)
  | let₁ a b ha hb => exact congrArg₂ LetIter.LocallyNameless.Tm.let₁ (ha h.1) (hb h.2)
  | split s a b ha hb => exact congrArg₂ LetIter.LocallyNameless.Tm.let₂ (ha h.1) (hb h.2)
  | tuple s a ih =>
    exact (fold_map CaseIter.embed _ _ LetIter.LocallyNameless.Tm.pair (fun _ _ => rfl) _).trans
      (congrArg (fold .unit .pair) (funext fun i => ih i (h i)))
  | get s i a ih =>
    exact (project_embed CaseIter.embed _ _ (fun _ => rfl) (fun _ => rfl) i _).trans
      (congrArg (Iter.project i) (ih h))
  | inj s i a ih => exact (tag_embed i _).trans (congrArg (tag .inl .inr i) (ih h.2))
  | matchSum s a b ha hb =>
    exact (dispatch_embed _ _).trans
      (congrArg₂ Iter.dispatch (ha h.2.1) (funext fun i => hb i (h.2.2 i)))
  | iter => exact False.elim h

theorem case_map (g : Φ → Ψ) (a : LetCase.LocallyNameless.Tm ν Φ n) :
    CaseIter.embed (a.mapInstr g) = (CaseIter.embed a).mapInstr g := by
  induction a <;> simp [CaseIter.embed, *]

theorem seq_map (g : Φ → Ψ) (a : LetSeq.LocallyNameless.Tm ν Φ n) :
    Seq.embed (a.mapInstr g) = (Seq.embed a).mapInstr g := by
  unfold Seq.embed
  induction a <;> simp [CaseIter.embed, SeqCase.embed, *]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers

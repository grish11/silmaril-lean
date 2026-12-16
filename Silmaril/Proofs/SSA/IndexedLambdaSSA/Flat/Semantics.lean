module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Semantics.Defs

/-! # Adequacy of compact switches and finite table execution -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat

open Silmaril.SSA.IndexedLambdaSSA Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)
open Morphism
open LetCase.LocallyNameless (Tm)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {n m l k b e : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env : Env α}
  {s t : σ} {v : Value α} {out : Nat}

private theorem erase_rename (ρ : Fin n → Fin m) (f : Nat → Nat)
    (h : ∀ i, (ρ i).val = f i.val) (r : LambdaSSA.Flat Φ l n) :
    (Flat.renameNative ρ r).erase = r.erase.renameVars f := by
  induction r generalizing m f with
  | br i a => exact congrArg (LambdaSSA.Region.br i.val) (CaseSSA.erase_rename ρ f h a)
  | let₁ a r ih =>
    exact congrArg₂ LambdaSSA.Region.let₁ (CaseSSA.erase_rename ρ f h a)
      (ih _ _ (CaseSSA.up_ren_related h))
  | let₂ a r ih =>
    exact congrArg₂ LambdaSSA.Region.let₂ (CaseSSA.erase_rename ρ f h a)
      (ih _ _ (CaseSSA.up_ren_related (CaseSSA.up_ren_related h)))
  | case a r q hr hq =>
    simp only [Flat.renameNative, LambdaSSA.Flat.erase, LambdaSSA.Region.renameVars,
      CaseSSA.erase_rename ρ f h, hr _ _ (CaseSSA.up_ren_related h), hq _ _ (CaseSSA.up_ren_related h)]

/-- Nonempty switches agree with the existing tree dispatcher even as raw code. -/
theorem erase_dispatch (target : Fin l) (a : Tm Empty Φ n)
    (r : Fin (k + 1) → LambdaSSA.Flat Φ l (n + 1)) :
    (Flat.dispatch target a r).erase = Region.dispatch (CaseSSA.erase a) (fun i => (r i).erase) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Flat.dispatch, LambdaSSA.Flat.erase, Region.dispatch, ih, CaseSSA.erase,
        Fin.val_zero, erase_rename (Tm.up Fin.succ) (DeBruijn.lift Nat.succ)
          (CaseSSA.up_ren_related (fun _ => rfl))]

private theorem dispatch_iff (target : Fin l) (f : Spelling p k) (a : Operand p Φ n)
    (r : Fin k → LambdaSSA.Flat Φ l (n + 1)) :
    LambdaSSA.Semantics.Region.Eval instr env (Flat.dispatch target a.expand r).erase s out v t ↔
      ∃ (j : Fin k) (x : Value α) (z : σ), Operand.Eval instr env a s (variant j x) z ∧
        LambdaSSA.Semantics.Region.Eval instr (extend env x) (r j).erase z out v t := by
  cases k with
  | zero =>
    constructor
    · intro h
      cases h with | br ha => cases ha
    · rintro ⟨j, _⟩
      exact j.elim0
  | succ k =>
    rw [erase_dispatch, Operand.erase_expand]
    simpa only [Region.Eval, Region.expand, Region.expand_quote] using
      (Region.eval_match (instr := instr) (env := env) (s := s) (l := out) (v := v) (t := t)
        f a.erase (fun i => Region.quote p (r i).erase))

theorem step_iff (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    LambdaSSA.Semantics.Region.Eval instr env (r.expandTo ι target).erase s out v t ↔
      ∃ i, out = (ι i).val ∧ Flat.Step instr env r s i v t := by
  induction r generalizing s env with
  | br i a =>
    simp only [Flat.expandTo, LambdaSSA.Flat.erase, Operand.erase_expand]
    constructor
    · intro h
      cases h with | br ha => exact ⟨i, rfl, .br ha⟩
    · rintro ⟨i', rfl, h⟩
      cases h with | br ha => exact .br ha
  | let₁ a r ih =>
    simp only [Flat.expandTo, LambdaSSA.Flat.erase, Operand.erase_expand]
    constructor
    · intro h
      cases h with
      | let₁ ha hr =>
        obtain ⟨i, h, hi⟩ := ih.mp hr
        exact ⟨i, h, .let₁ ha hi⟩
    · rintro ⟨i, h, hi⟩
      cases hi with | let₁ ha hr => exact .let₁ ha (ih.mpr ⟨i, h, hr⟩)
  | split f a r ih =>
    simp only [Flat.expandTo, LambdaSSA.Flat.erase, Operand.erase_expand]
    constructor
    · intro h
      cases h with
      | let₂ ha hr =>
        obtain ⟨i, h, hi⟩ := ih.mp hr
        exact ⟨i, h, .split ha hi⟩
    · rintro ⟨i, h, hi⟩
      cases hi with | split ha hr => exact .let₂ ha (ih.mpr ⟨i, h, hr⟩)
  | switch f a arms ih =>
    rw [Flat.expandTo, dispatch_iff target f]
    constructor
    · rintro ⟨j, x, z, ha, hr⟩
      obtain ⟨i, h, hi⟩ := (ih j).mp hr
      exact ⟨i, h, .switch j ha hi⟩
    · rintro ⟨i, h, hi⟩
      cases hi with | switch j ha hr => exact ⟨j, _, _, ha, (ih j).mpr ⟨i, h, hr⟩⟩

private theorem path_follow {g : FiniteCFG p Φ b e n} (target : Fin (b + e))
    {first : Fin (b + e)} {x : Value α} {i : Fin e}
    (h : FiniteCFG.Path instr env g first x s i v t) :
    LambdaSSA.Semantics.Region.Follow instr env (fun j => ((g.block j).expand target).erase)
      first.val x s i.val v t := by
  induction h with
  | exit i x s =>
    have h := LambdaSSA.Semantics.Region.Follow.exit (instr := instr) (env := env)
      (blocks := fun j => ((g.block j).expand target).erase) (value := x) (s := s)
      (Nat.le_add_right b i.val)
    simpa using h
  | step j hj _ ih =>
    exact .step j.isLt ((step_iff id target _).mpr ⟨_, rfl, hj⟩) ih

private theorem follow_path {blocks : Fin b → LambdaSSA.Region Φ} {first : Nat} {x : Value α}
    (h : LambdaSSA.Semantics.Region.Follow instr env blocks first x s out v t) :
    ∀ (g : FiniteCFG p Φ b e n) (target : Fin (b + e)),
      blocks = (fun j => ((g.block j).expand target).erase) →
      ∀ (j : Fin (b + e)), first = j.val →
        ∃ i, out = i.val ∧ FiniteCFG.Path instr env g j x s i v t := by
  induction h using LambdaSSA.Semantics.Region.Follow.rec
      (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | @exit env b label blocks x s outside =>
    intro g target _ j hj
    let i : Fin e := ⟨label - b, by have := j.isLt; omega⟩
    have hj' : j = i.natAdd b := Fin.ext (by simp only [Fin.val_natAdd]; dsimp [i]; omega)
    exact ⟨i, rfl, hj' ▸ .exit i x s⟩
  | @step env b label next out blocks x y v s m t inside jump _ _ ih =>
    intro g target hg j hj
    let block : Fin b := ⟨label, inside⟩
    have hj' : j = block.castAdd e := Fin.ext hj.symm
    rw [hg] at jump
    obtain ⟨k, hk, head⟩ := (step_iff id target _).mp jump
    obtain ⟨i, hi, tail⟩ := ih g target hg k hk
    exact ⟨i, hi, hj' ▸ .step block head tail⟩
  | _ => trivial

theorem eval_iff (g : FiniteCFG p Φ b e n) (target : Fin (b + e)) :
    LambdaSSA.Semantics.Region.Eval instr env (g.expand target).erase s out v t ↔
      ∃ i, out = i.val ∧ FiniteCFG.Eval instr env g s i v t := by
  constructor
  · intro h
    cases h with
    | cfg entry follow =>
      obtain ⟨j, hj, start⟩ := (step_iff id target _).mp entry
      obtain ⟨i, hi, path⟩ := follow_path follow g target rfl j hj
      exact ⟨i, hi, j, _, _, start, path⟩
  · rintro ⟨i, rfl, j, x, m, start, path⟩
    exact .cfg ((step_iff id target _).mpr ⟨j, rfl, start⟩) (path_follow target path)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat

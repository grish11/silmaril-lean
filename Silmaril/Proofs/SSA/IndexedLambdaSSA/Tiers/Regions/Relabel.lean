module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Defs

/-! # Functoriality of λSSA witness relabelling -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions

open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
open CategoryTheory Silmaril.Isotope Silmaril.Logic.Institution
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational.LetCase (Program)
open Morphism.CaseSSA

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A : τ}

private theorem translate_id (x : Program P (Ctx.nil (ν := Empty)) ⟨n, β, A⟩) :
    Program.translate (𝟙 P) x = x := by
  let I := Isotope.Institution.LetCase.inst (ε := ε) (Ctx.nil : Ctx Empty τ)
  have h := congrFun (congrArg Corridor.sen (I.map_id P)) ⟨⟨n, β, A⟩, x, x⟩
  exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)

private theorem translate_comp (f : P ⟶ Q) (g : Q ⟶ S) (x : Program P (Ctx.nil (ν := Empty)) ⟨n, β, A⟩) :
    Program.translate (f ≫ g) x = Program.translate g (Program.translate f x) := by
  let I := Isotope.Institution.LetCase.inst (ε := ε) (Ctx.nil : Ctx Empty τ)
  have h := congrFun (congrArg Corridor.sen (I.map_comp f g)) ⟨⟨n, β, A⟩, x, x⟩
  exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)

private theorem erase_map {Φ Ψ : Type} (g : Φ → Ψ) (t : LetCase.LocallyNameless.Tm Empty Φ n) :
    erase (t.mapInstr g) = (erase t).mapInstr g := by
  induction t <;> simp_all [erase, LambdaSSA.Tm.mapInstr]
  case fv x => exact x.elim

theorem arg_id (x : Argument P β A) : x.map (𝟙 P) = x := by
  simp only [Argument.map, translate_id, Equiv.symm_apply_apply]

theorem arg_comp (f : P ⟶ Q) (g : Q ⟶ S) (x : Argument P β A) :
    x.map (f ≫ g) = (x.map f).map g := by
  simp only [Argument.map, translate_comp, Equiv.apply_symm_apply]

theorem arg_code (g : P ⟶ Q) (x : Argument P β A) : (x.map g).1.val = x.1.val.mapInstr g.instr := by
  change erase (Program.translate g (Argument.positional P β A x)).1 = _
  rw [Isotope.Institution.LetCase.translate_fst, erase_map]
  exact congrArg (LambdaSSA.Tm.mapInstr g.instr) (erase_ofScoped _ _)

open Binary

theorem map_id (a : Binary P β L) : a.map (𝟙 P) = a := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (br i) (arg_id ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ let₁ (arg_id ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ let₂ (arg_id ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ Binary.case (arg_id ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (cfg R) ie (funext ib)

theorem map_comp (f : P ⟶ Q) (g : Q ⟶ S) (a : Binary P β L) :
    a.map (f ≫ g) = (a.map f).map g := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (br i) (arg_comp f g ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ let₁ (arg_comp f g ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ let₂ (arg_comp f g ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ Binary.case (arg_comp f g ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (cfg R) ie (funext ib)

theorem map_code (g : P ⟶ Q) (a : Binary P β L) :
    (a.map g).1 = a.1.mapInstr g.instr := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (LambdaSSA.Region.br i) (arg_code g ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ LambdaSSA.Region.let₁ (arg_code g ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ LambdaSSA.Region.let₂ (arg_code g ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ LambdaSSA.Region.case (arg_code g ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (fun x y => LambdaSSA.Region.cfg x _ y) ie (funext ib)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions

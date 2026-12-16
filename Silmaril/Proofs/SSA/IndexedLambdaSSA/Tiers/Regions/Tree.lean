module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Tree

/-! # The naturality and faithfulness of the structural reading -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural
open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig PresSig)
open LetCase.LocallyNameless.Models (syntaxIsInitial)

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A : τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

private theorem operand_reduct (g : P ⟶ Q) (M : Model Q) (x : Argument P β A) :
    operand M (x.map g) = operand ((reduct g).obj M) x := by
  unfold operand Argument.map
  rw [Equiv.apply_symm_apply]
  let f := (Isotope.Institution.LetCase.pres Γ₀).map g
  exact (Silmaril.Logic.Metatheory.TheoryModel.reindex_fold_map (PresSig.toHom f)
    (syntaxIsInitial P.Instr Γ₀) (syntaxIsInitial Q.Instr Γ₀) (PresSig.translate f) M _).symm

private theorem operand_hom {M N : Model P} (f : M ⟶ N) (x : Argument P β A) :
    f.map (operand M x) = operand N x :=
  congrArg (fun h : initial P ⟶ N => h.map (Argument.positional P β A x))
    ((syntaxIsInitial P.Instr Γ₀).hom_ext ((syntaxIsInitial P.Instr Γ₀).to M ≫ f) _)

private theorem operand_read (x : Argument P β A) :
    (Argument.positional P β A).symm (operand (initial P) x) = x := by
  unfold operand initial
  rw [Limits.IsInitial.to_self]
  exact (Argument.positional P β A).symm_apply_apply x

theorem observe_reduct (g : P ⟶ Q) (M : Model Q) (a : Binary P β L) :
    observe M (a.map g) = observe ((reduct g).obj M) a := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (Tree.br i) (operand_reduct g M ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ Tree.let₁ (operand_reduct g M ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ Tree.let₂ (operand_reduct g M ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ Tree.case (operand_reduct g M ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (Tree.cfg R) ie (funext ib)

theorem observe_hom {M N : Model P} (f : M ⟶ N) (a : Binary P β L) :
    (observe M a).map f.map = observe N a := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (Tree.br i) (operand_hom f ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ Tree.let₁ (operand_hom f ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ Tree.let₂ (operand_hom f ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ Tree.case (operand_hom f ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (Tree.cfg R) ie (funext ib)

theorem read_observe (a : Binary P β L) : read (observe (initial P) a) = a := by
  rcases a with ⟨r, d⟩
  induction d with
  | br i h d => exact congrArg (Binary.br i) (operand_read ⟨⟨_, h⟩, d⟩)
  | let₁ h d b ih => exact congrArg₂ Binary.let₁ (operand_read ⟨⟨_, h⟩, d⟩) ih
  | let₂ h d b ih => exact congrArg₂ Binary.let₂ (operand_read ⟨⟨_, h⟩, d⟩) ih
  | case h d l r il ir => exact congr (congrArg₂ Binary.case (operand_read ⟨⟨_, h⟩, d⟩) il) ir
  | cfg R e b ie ib => exact congrArg₂ (Binary.cfg R) ie (funext ib)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

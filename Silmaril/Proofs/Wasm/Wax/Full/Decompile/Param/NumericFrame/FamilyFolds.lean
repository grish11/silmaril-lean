module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyRows
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile

variable {α β γ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]

/-- Evaluate a prefix of a production loop without assuming anything about its suffix. -/
theorem loop (xs : List α) (f : α → β) (g : γ → α → γ) (step : β → γ → M (ForInStep γ))
    (h : ∀ x ∈ xs, ∀ b, step (f x) b = pure (.yield (g b x))) (b : γ) (tail : List β) :
    forIn (xs.map f ++ tail) b step = forIn tail (xs.foldl g b) step := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, List.forIn_cons, h x (by simp), pure_bind,
      List.foldl_cons]
    exact ih (fun y hy => h y (by simp [hy])) _

theorem loops (xs : List α) (f k : α → β) (g l : γ → α → γ) (step : β → γ → M (ForInStep γ))
    (b : γ) (hf : ∀ x ∈ xs, ∀ b, step (f x) b = pure (.yield (g b x)))
    (hk : ∀ x ∈ xs, ∀ b, step (k x) b = pure (.yield (l b x))) :
    forIn (xs.map f ++ xs.map k) b step = pure (xs.foldl l (xs.foldl g b)) := by
  rw [loop xs f g _ hf, ← List.append_nil (xs.map k), loop xs k l _ hk, List.forIn_nil]

theorem keep (xs : List α) (b : β) : xs.foldl (fun b _ => b) b = b := by
  induction xs <;> simp_all

theorem singles (xs : List α) (g : α → β) : xs.flatMap (fun x => [g x]) = xs.map g := by
  induction xs <;> simp_all

theorem typeName_inj : Function.Injective Convert.typeName := by
  intro i j h
  have a := congrArg String.toList h
  simp only [Convert.typeName, String.toList_append] at a
  have b : (toString i).toList = (toString j).toList := by simpa using a
  apply Param.funcName_inj
  simp only [Convert.funcName, String.toList_inj.mp b]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

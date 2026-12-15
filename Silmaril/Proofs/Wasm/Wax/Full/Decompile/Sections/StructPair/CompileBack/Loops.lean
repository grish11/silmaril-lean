module

public section

/-! Traversal laws for type declarations that leave all other sections untouched. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

variable {α β : Type} {M : Type → Type} [Monad M] [LawfulMonad M]

theorem fold (xs : List α) (z : β) (f : α → β → M (ForInStep β)) (g : β → α → β)
    (h : ∀ x ∈ xs, ∀ a, f x a = pure (.yield (g a x))) :
    forIn xs z f = pure (xs.foldl g z) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, h x (by simp), pure_bind, List.foldl_cons]
    exact ih _ (fun y hy => h y (by simp [hy]))

theorem skip (xs : List α) (z : β) (f : α → β → M (ForInStep β))
    (h : ∀ x ∈ xs, ∀ a, f x a = pure (.yield a)) : forIn xs z f = pure z := by
  rw [fold xs z f (fun a _ => a) h]
  clear h; induction xs <;> simp_all

theorem emptyMap (xs : List α) : xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs <;> simp_all

theorem okBind (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

module

public import Silmaril.SSA.IndexedParallel.Lower.Values

/-! # Direct evaluation with lower-tier control -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower

open Silmaril.Isotope Semantics
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (Model)

universe u v w

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {ν : Type w} [DecidableEq ν]
  {t : Tier} [CaseTypes t τ] {P : InstrSig τ ε} {Γ : Ctx ν τ} {p : IndexedProducts.Profile}
  {D : τ → Type v} [ProductModel D] [UnitModel D]

/-- Run indexed terms without quoting or expanding them. Products sequence in
index order, forks use the supplied operation, and switches run just one arm. -/
def Term.eval (C : Control t D Id) (M : Model D P) (γ : FreeEnv D Γ) :
    {n : Nat} → {β : BoundCtx τ n} → {A : τ} → Term t p P Γ β A → BoundEnv D β → M.M (D A)
  | _, _, _, .fv h, _ => pure (γ _ _ h)
  | _, _, _, .bv i, ρ => pure (ρ i)
  | _, _, _, .op f a, ρ => a.eval C M γ ρ >>= M.instr.eval f
  | _, _, _, .let₁ a b, ρ => a.eval C M γ ρ >>= fun x => b.eval C M γ (ρ.snoc x)
  | _, _, _, .tuple _ X e, ρ =>
      (fields D X).symm <$> IndexedProducts.sequence (fun i => (e i).eval C M γ ρ)
  | _, β, _, .letTuple _ X a b, ρ =>
      a.eval C M γ ρ >>= fun x => b.eval C M γ (frame D β X (ρ, x))
  | _, _, _, .tag h _ X i a, ρ =>
      a.eval C M γ ρ >>= fun v => pure ((variants C h X).symm ⟨i, v⟩)
  | _, _, _, .switch h _ X a b, ρ =>
      a.eval C M γ ρ >>= fun v =>
        let x := variants C h X v
        (b x.1).eval C M γ (ρ.snoc x.2)
  | _, _, _, .par _ X e, ρ => fork D M.par X (fun i => (e i).eval C M γ ρ)
  | _, β, _, .bindPar _ X e b, ρ =>
      fork D M.par X (fun i => (e i).eval C M γ ρ) >>= fun v => b.eval C M γ (frame D β X (ρ, v))
termination_by structural _ _ _ a _ => a

end Silmaril.SSA.IndexedParallel.Lower

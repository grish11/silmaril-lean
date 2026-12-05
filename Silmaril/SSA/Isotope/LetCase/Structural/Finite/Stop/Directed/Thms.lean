module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedConservative

/-! # Ordered readback and Elgot conservativity for one directed inequality

Scope:
- closed syntax, all primitives effectful, purity test `false`;
- the signature `DirSig Ψ S T`: any signature `Ψ` over `Ty α` with two added
  primitives `lo, hi : S → T` of the same type;
- the single directed theory `op lo t ⊑ op hi t` (`dirTheory`), with abort
  sequencing;
- **atomic** bound contexts, where every slot is an atom. The empty context
  is one.

The separator is the directed pending-request trace model (`drun`):
- each exchange records its primitive, operand and reply;
- a request may stay pending, and is then reported with its tag at the
  current log;
- `hi` may also behave as `lo` at the same operand.

Results:
- `refine_of_drun_atomic` (**readback**): at an atomic context, inclusion of
  directed runs at the canonical environment implies native refinement over
  `lo ⊑ hi`. The proof normalizes both sides to request heads (#6781), then
  argues per head:
  - the pending tag at the empty log identifies the left head, and forces the
    right head to be the same primitive at the same operand, or `hi` against
    a left `lo`;
  - the left head's own labelled exchange cancels against the right
    continuation at every reply. `hi`'s `lo` alternative keeps `hi`'s
    continuation, and own labels are unambiguous;
  - empty replies have no shape, and their continuations are equal;
  - continuations are compared shape by shape with fresh atoms, and closed by
    shape extensionality for refinement.
- `drun_le_of_refinement`: conversely, refinement includes runs at every
  environment.
- **`refinement_iff_valid_atomic`**: at an atomic context, native refinement
  over `lo ⊑ hi` is exactly validity in the locally small ordered strong
  Elgot class of models of the theory. This is conservativity of that class
  over LetCase for this theory at atomic contexts.

Not covered:
- non-atomic bound contexts. That needs refinement versions of #6781's
  slot-exchange reduction;
- arbitrary directed theories: several inequalities, inequalities between
  non-primitive terms, or primitives of different types.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirTheory)
open scoped LetSeq.StraightLine.Structural

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Σ'" => DirSig Ψ S T
local notation "Q" => Ordered.caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))

/-- **Ordered readback**: at an atomic context, inclusion of directed runs at the
canonical environment reflects into refinement over `lo ⊑ hi`. -/
theorem refine_of_drun_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Tagged.outcomes (drun d (atomEnv hΔ)) ⊆ Tagged.outcomes (drun e (atomEnv hΔ))) :
    Refinement false Γ₀ Q Δ t u A :=
  refine_atomic hΔ d e h

/-- Refinement over `lo ⊑ hi` includes directed runs at every environment. -/
theorem drun_le_of_refinement {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : Refinement false Γ₀ Q β t u A) (ρ : BoundEnv (Val α) β) :
    Tagged.outcomes (drun d ρ) ⊆ Tagged.outcomes (drun e ρ) :=
  Stop.drun_le_of_refinement_proof d e h ρ

/-- At an atomic context, refinement over `lo ⊑ hi` is inclusion of directed
runs at the canonical environment. -/
theorem refinement_iff_drun_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement false Γ₀ Q Δ t u A ↔
      Tagged.outcomes (drun d (atomEnv hΔ)) ⊆ Tagged.outcomes (drun e (atomEnv hΔ)) :=
  ⟨fun h => drun_le_of_refinement d e h _, refine_atomic hΔ d e⟩

/-- **Ordered strong Elgot conservativity for `lo ⊑ hi` at atomic contexts.** -/
theorem refinement_iff_valid_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement false Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity false (Ordered.embedTheory (dirTheory (Ψ := Ψ) (S := S) (T := T)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement false h d e, refinement_of_valid_atomic hΔ d e⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop

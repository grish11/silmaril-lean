module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree

/-! # Tests on symbolic pure-generator results

Test keys are typed symbolic atoms `e : Free Σ false Γ (base a₀)`: input slots
and atom-result leaf projections of pure generator applications, nested
applications included (`KTree`). There are no equations between pure
generators.

**Insertion and pruning** (derivable equalities, no runs):
- `KTree.key_insert`: any term is a case on `test(e)` with itself in both
  branches (the test and the key are pure at `TEff.pure`);
- `KTree.test_prune`: **repeated keys share a test answer**: below `test(e)`,
  every test keyed by the same symbolic `e` resolves to the branch;
- `KTree.split_equiv`: insertion followed by pruning.

**Semantics.** `KTree.trun_test`: a test answers from the code of its key at
the current valuation. `KTree.trun_prune`: at **every** valuation (aliased
codes included), pruning a key is exact wherever the model answers at that
key's code. `KTree.key_code_ne`: at the canonical input codes, distinct
symbolic keys (a different operand, a different generator, a slot against a
generator result, …) have distinct codes, so they are never identified.

**Readback** (`ktree_iff`, `ktree_iff_all`, `ktree_iff_valid`): at an atomic
input context, for keyed trees with test-free leaves, refinement is exactly
inclusion of the runs of every test model at the canonical input codes,
equivalently at every valuation, and exactly ordered strong Elgot validity.
Canonical code separation is used only in the readback (`←`) direction.

Scope: keyed trees have no requests (generic requests, opaque leaves exposed
against requests, and composite input contexts are covered for slot keys by
`BTree`); keys are given symbolic values, so computed arguments are not
evaluated here.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

namespace KTree

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α}

/-- **Key insertion.** -/
theorem key_insert (e : Free Σ' false Γ (.base a₀)) {M : Tm Empty Σ' n}
    (hM : HasType Σ' Γ₀ Γ M A) :
    Equiv TEff.pure Γ₀ Γ M (.case (.op TSig.test e.term) M.lift M.lift) A :=
  PreTestProofs.key_insert e hM

/-- **Repeated keys share a test answer**, derivably. -/
theorem test_prune (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ (KTree.test e L R).term
      (KTree.test e (L.prune e true) (R.prune e false)).term A :=
  PreTestProofs.test_pruneK e L R

/-- **Splitting on a key**, derivably. -/
theorem split_equiv (e : Free Σ' false Γ (.base a₀)) (T : KT Γ A) :
    Equiv TEff.pure Γ₀ Γ T.term (KTree.test e (T.prune e true) (T.prune e false)).term A :=
  PreTestProofs.split_equivK e T

/-- At the canonical input codes, distinct symbolic keys have distinct codes. -/
theorem key_code_ne (hΓ : Atomic Γ) {e e' : Free Σ' false Γ (.base a₀)} (h : e ≠ e') :
    e.eval (codeEnv hΓ) ≠ e'.eval (codeEnv hΓ) := fun hc =>
  h (MixedProofs.eval_injective_of (MixedProofs.codeEnv_separated hΓ)
    (MixedProofs.codeEnv_bounded hΓ) hc)

variable [∀ k, Preorder (P k)]

/-- **A keyed test answers from the code of its key.** -/
theorem trun_test (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (L R : KT Γ A)
    (ρ : BoundEnv (CVal α Σ') Γ) :
    trun δ (KTree.test e L R).termDer ρ =
      if δ (e.eval ρ) then trun δ L.termDer ρ else trun δ R.termDer ρ :=
  PreTestProofs.trun_testK δ e L R ρ

/-- **Pruning is exact at every valuation** where the model answers `b` at the
key's code. -/
theorem trun_prune (δ : Code Σ' → Bool) (e : Free Σ' false Γ (.base a₀)) (b : Bool)
    (ρ : BoundEnv (CVal α Σ') Γ) (hb : δ (e.eval ρ) = b) (T : KT Γ A) :
    trun δ (T.prune e b).termDer ρ = trun δ T.termDer ρ :=
  PreTestProofs.trun_prune δ e b ρ hb T

end KTree

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Keyed test trees, by runs at the canonical input codes.** -/
theorem ktree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : KT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ U.termDer (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.ktree_refine hΓ T U hT hU⟩

/-- **Keyed test trees, by runs at every valuation** (aliased codes included). -/
theorem ktree_iff_all {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : KT Γ A) (hT : T.TLeaves) (hU : U.TLeaves) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
        Tagged.outcomes (trun δ T.termDer ρ) ⊆ Tagged.outcomes (trun δ U.termDer ρ) :=
  ⟨fun h δ ρ => trun_le_of_refinement δ _ _ h ρ,
    fun h => PreTestProofs.ktree_refine hΓ T U hT hU (fun δ => h δ _)⟩

/-- **Ordered strong Elgot conservativity for keyed test trees.** -/
theorem ktree_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : KT Γ A) (hT : T.TLeaves) (hU : U.TLeaves) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation T.termDer) (Morphism.CaseIter.derivation U.termDer) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.ktree_refine hΓ T U hT hU
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

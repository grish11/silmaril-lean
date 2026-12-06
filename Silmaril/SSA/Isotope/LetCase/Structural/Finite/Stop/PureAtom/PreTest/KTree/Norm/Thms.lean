module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeNorm

/-! # Normalizing mixed syntax into keyed trees: symbolic generator test keys

`ktree_iff_valid` compares given `KTree`s. Here the trees, and their symbolic
generator test keys, are **computed** from typed terms of the syntactic
fragment `FragK` by `KTree.knorm`, and the comparison is stated about the
original terms.

**Recognized syntax.** `isFreeV`: variables, unit, pairs and injections of
free values, and pure generator applications `g(v)` of free values (nested
applications included). `isCompK`: free values, `test(v)` and `r_p(v)` on free
values, and `let`, `let₂` and `case` built from recognized computations. So a
generator result may be **let-bound** (`let z = g(a) in … test(z) …`, the slot
`z` then denotes the symbolic `g(a)`), bound inside a bound computation, read
from a reply (`g(y)` for a reply atom `y`), and passed to a request
(`r_p(g(a))`, the request node's operand is the symbolic `g(a)`, as a slot
operand is). The fragment `FragK` is as `Frag` with these computations: every
other subterm is test-free and becomes a leaf; every test-free term is in it
(`fragK_of_tfree`).

**Results.**
- `KTree.knorm_equiv`: for **every** derivation and assignment of symbolic
  values, the substituted term is derivably equal (`AbortEquiv` at
  `TEff.pure`) to the term of its keyed normal form. The proof is syntactic,
  as `BTree.norm_equiv`, plus: free-value syntax is derivably its symbolic
  value, a generator application being the tuple of its leaf projections
  (`PreProd` decoding roundtrip); a test is the test node keyed by the
  symbolic atom of its operand, and a request the request node on the
  symbolic operand (shape extensionality against the built body). It does not
  use runs;
- `KTree.knorm_tleaves`: on the fragment, the normal form has test-free
  leaves (a syntax criterion, no supplied tree); `KTree.knorm_spec` combines
  both at an atomic context under the identity assignment;
- **`kfrag_iff`** / **`kfrag_iff_valid`**: at an atomic context, refinement of
  two fragment terms is exactly inclusion of their runs in every test model at
  the canonical codes, and exactly ordered strong Elgot validity of the
  **original** typed terms;
- `kfrag_iff_norm` / `kfrag_iff_norm_valid`: refinement is refinement of the
  computed normal forms (under the identity assignment `FAssign.ofAtomic`, the
  normal forms of concrete terms compute), and, by `ktree_iff_valid`, validity
  of the computed trees.

**Not covered** (outside `FragK` unless the subterm is test-free):
- equations between generators (distinct symbolic keys stay distinct; a
  generator application is never identified with a slot or another
  application);
- operands built from effectful results other than bound slots (requests or
  tests inside arguments), `abort` and free names inside bound computations;
- input contexts other than atomic ones here; `KTree.Ctx` extends these
  results to every finite input context, with generated plans.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (AbortEquiv Derivation HasType Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **The keyed normal form is derivably equal to the substituted term.** -/
theorem KTree.knorm_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (FAssign.terms σ)) (KTree.knorm d σ).term A :=
  PreTestProofs.knorm_equiv d σ

/-- **On the fragment, the keyed normal form has test-free leaves.** -/
theorem KTree.knorm_tleaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (hF : FragK t) {m : Nat} {Δ : BoundCtx (Ty α) m}
    (σ : FAssign Σ' Γ Δ) : (KTree.knorm d σ).TLeaves :=
  PreTestProofs.knorm_tleaves d hF σ

/-- Test-free terms are in the fragment. -/
theorem fragK_of_tfree {n : Nat} {t : Tm Empty Σ' n} (h : TFree t) : FragK t :=
  PreTestProofs.fragK_of_tfree t h

/-- **Free-value syntax is derivably its symbolic value**; a generator
application is the tuple of its leaf projections. -/
theorem evalFree_equiv {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    (σ : FAssign Σ' Γ Δ) {v : Tm Empty Σ' n} {C : Ty α} (d : Derivation Σ' Γ₀ Γ v C)
    (h : isFreeV v = true) :
    LocallyNameless.Equiv TEff.pure Γ₀ Δ (v.bsubst (FAssign.terms σ)) (evalFree σ d h).term C :=
  PreTestProofs.evalFree_equiv σ d h

/-- **At an atomic context, the keyed normal form of a fragment term** (under
the identity assignment) has test-free leaves and is derivably the term. -/
theorem KTree.knorm_spec {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (hF : FragK t) :
    (KTree.knorm d (FAssign.ofAtomic hΓ)).TLeaves ∧
      AbortEquiv TEff.pure Γ₀ Γ t (KTree.knorm d (FAssign.ofAtomic hΓ)).term A :=
  PreTestProofs.knorm_spec hΓ d hF

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "V" => OrderedLocallySmallValidity TEff.pure
  (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
    (src := src) (trg := trg) (a₀ := a₀)))

/-- **Fragment terms are compared through their keyed normal forms.** -/
theorem kfrag_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      Refinement TEff.pure Γ₀ Q Γ (KTree.knorm d (FAssign.ofAtomic hΓ)).term
        (KTree.knorm e (FAssign.ofAtomic hΓ)).term A :=
  PreTestProofs.kfrag_iff_norm hΓ d e

/-- **Fragment terms, by ordered strong Elgot validity of their computed keyed
trees** (`ktree_iff_valid` at the normal forms). -/
theorem kfrag_iff_norm_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : FragK t)
    (he : FragK u) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation (KTree.knorm d (FAssign.ofAtomic hΓ)).termDer)
        (Morphism.CaseIter.derivation (KTree.knorm e (FAssign.ofAtomic hΓ)).termDer) :=
  (kfrag_iff_norm hΓ d e).trans
    (ktree_iff_valid hΓ _ _ (KTree.knorm_tleaves d hd _) (KTree.knorm_tleaves e he _))

/-- **Keyed fragment terms at an atomic context, by runs at the canonical
codes.** -/
theorem kfrag_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : FragK t)
    (he : FragK u) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ e (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ d e h _, PreTestProofs.kfrag_refine hΓ d e hd he⟩

/-- **Ordered strong Elgot conservativity for keyed fragment terms**, of the
original typed terms. -/
theorem kfrag_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : FragK t)
    (he : FragK u) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => PreTestProofs.kfrag_refine hΓ d e hd he
      (fun δ => PreTestProofs.trun_le_of_valid δ d e hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

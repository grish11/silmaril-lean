module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay

/-! # Native ordered replay on written structured λSSA

For the test signature `TSig` at `TEff.pure` (pure generators and the test are
value maps; no equations between generators) and single-exit written code
(`Code`, compiled as `Code.endpoint` with exit layout `[A]`):

**Soundness** (no extra hypotheses).
- `OpLe.refine`: the native operand order is compiled refinement (each step
  an instance of the label law, in a LetCase context);
- `CodeLe.refine`: native ordered replay is compiled refinement. The native
  equational step (`ReplayEqv` of the guarded embeddings) is sound by
  `ReplayEqv.sound` in every model; the other rules map to LetCase
  congruences;
- **`CodeLe.sound`**: native ordered replay gives **native ordered validity**
  (`OrderedRegionValidity`) of the written endpoints.

**Replay of LetCase refinement constructors** onto native renderings
(`Code.ofLetCase`):
- primitive label law (`codeLe_of_label`): one native operand step;
- `let` (`codeLe_of_let₁`), `case` branches (`codeLe_of_case_branches`),
  `let₂` body (`codeLe_of_let₂_body`): native congruences; `trans`: `CodeLe.trans`;
- under the native pure let-β obligation `PureLetBetaReplay TEff.pure`
  (the existing root obligation of `reify_equiv_of_pureLetBeta`):
  equations (`codeLe_of_equiv`, via the existing native reifier replay), and
  the operand-position congruences `op` (`codeLe_of_op`), `inl`, `inr`,
  `case` scrutinee and `let₂` scrutinee, each by its A-normal equation
  (`f(a) = let x = a in f(x)`, `inl a = let x = a in inl x`, `bindCase`,
  `bindPair`) and a native `join` congruence.

**Remaining obligations** for completeness (`OrderedRegionValidity` of the
written endpoints ⇒ `CodeLe`), in addition to the replays above:
1. `PureLetBetaReplay TEff.pure` for `TSig`: native let-β of a pure generator
   application or test whose erasure is not an SSA branch value. It carries
   equational test insertion and pruning and generator sharing; it is
   discharged in the repository only without pure instructions
   (`PureLetBetaReplay.of_noPureInstructions`, at `α = Empty`).
2. The `pair` congruence in the second component: its A-normal form binds the
   second component under the first, so the replay needs closure of `CodeLe`
   under typed renaming of renderings.
3. The `abort` congruence and the empty-sequencing primitives
   (`AbortSequence`, part of `caseTheory`): native replay of
   `abort a = let x = a in abort x` is not in `ReplayEqv`.
4. The round trip from written code to the rendering of its compiled term
   (`c` against `Code.ofLetCase c.toLetCase.2`) inside `ReplayEqv`
   (`syntactic_roundTrip` covers admitted code in another seed).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open LetCase.LocallyNameless (Derivation Equiv HasType Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "LTm" => LetCase.LocallyNameless.Tm Empty
local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "Beta" => Positional.Capture.PureLetBetaReplay (Ψ := Σ') (α := α) TEff.pure

/-! ## Soundness -/

theorem OpLe.refine {n : Nat} {β : BoundCtx (Ty α) n} {a a' : LTm Σ' n} {A : Ty α} (h : OpLe a a')
    (ha : HasType Σ' Γ₀ β a A) : Refinement TEff.pure Γ₀ Q β a a' A :=
  opLe_refine h ha

theorem CodeLe.refine {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) : Refinement TEff.pure Γ₀ Q β c.toLetCase.1 d.toLetCase.1 A :=
  codeLe_refine h

/-- **Native ordered replay gives native ordered validity** of the written
endpoints. -/
theorem CodeLe.sound {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
    (h : CodeLe c d) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => A) c.endpoint.typed
      d.endpoint.typed :=
  (Code.endpoint_orderedRegionValidity_iff_refine c d).mpr (codeLe_refine h)

/-! ## Replay of refinement constructors -/

variable {n : Nat} {β : BoundCtx (Ty α) n}

theorem CodeLe.of_label {k : K} {p q : P k} (hpq : p ≤ q) {t : LTm Σ' n} {A : Ty α}
    (d₁ : Derivation Σ' Γ₀ β (.op (TSig.eprim k p) t) A) (d₂ : Derivation Σ' Γ₀ β (.op (TSig.eprim k q) t) A) :
    CodeLe (Code.ofLetCase d₁) (Code.ofLetCase d₂) :=
  codeLe_of_label hpq d₁ d₂

theorem CodeLe.of_let₁ {a a' : LTm Σ' n} {b b' : LTm Σ' (n + 1)} {X A : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (db : Derivation Σ' Γ₀ (β.snoc X) b A) (db' : Derivation Σ' Γ₀ (β.snoc X) b' A)
    (ha : CodeLe (Code.ofLetCase da) (Code.ofLetCase da'))
    (hb : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.let₁ da db)) (Code.ofLetCase (.let₁ da' db')) :=
  codeLe_of_let₁ da da' db db' ha hb

theorem CodeLe.of_case_branches {e : LTm Σ' n} {l l' r r' : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dl' : Derivation Σ' Γ₀ (β.snoc X) l' A)
    (dr : Derivation Σ' Γ₀ (β.snoc Y) r A) (dr' : Derivation Σ' Γ₀ (β.snoc Y) r' A)
    (hl : CodeLe (Code.ofLetCase dl) (Code.ofLetCase dl'))
    (hr : CodeLe (Code.ofLetCase dr) (Code.ofLetCase dr')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de dl' dr')) :=
  codeLe_of_case_branches de dl dl' dr dr' hl hr

theorem CodeLe.of_let₂_body {e : LTm Σ' n} {c c' : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A) (dc' : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c' A)
    (hc : CodeLe (Code.ofLetCase dc) (Code.ofLetCase dc')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de dc')) :=
  codeLe_of_let₂_body de dc dc' hc

/-- **Equations replay natively**, under the native pure let-β obligation. -/
theorem CodeLe.of_equiv (beta : Beta) {a b : LTm Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A) (h : Equiv TEff.pure Γ₀ β a b A) :
    CodeLe (Code.ofLetCase da) (Code.ofLetCase db) :=
  codeLe_of_equiv beta da db h

theorem CodeLe.of_op (beta : Beta) (f : Σ') {a a' : LTm Σ' n}
    (da : Derivation Σ' Γ₀ β a (instrSrc (τ := Ty α) f)) (da' : Derivation Σ' Γ₀ β a' (instrSrc (τ := Ty α) f))
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.op (f := f) da)) (Code.ofLetCase (.op (f := f) da')) :=
  codeLe_of_op beta f da da' h

theorem CodeLe.of_inl (beta : Beta) {a a' : LTm Σ' n} {X Y : Ty α}
    (da : Derivation Σ' Γ₀ β a X) (da' : Derivation Σ' Γ₀ β a' X)
    (h : CodeLe (Code.ofLetCase da) (Code.ofLetCase da')) :
    CodeLe (Code.ofLetCase (.inl (B := Y) da)) (Code.ofLetCase (.inl (B := Y) da')) :=
  codeLe_of_inl beta da da' h

theorem CodeLe.of_inr (beta : Beta) {b b' : LTm Σ' n} {X Y : Ty α}
    (db : Derivation Σ' Γ₀ β b Y) (db' : Derivation Σ' Γ₀ β b' Y)
    (h : CodeLe (Code.ofLetCase db) (Code.ofLetCase db')) :
    CodeLe (Code.ofLetCase (.inr (A := X) db)) (Code.ofLetCase (.inr (A := X) db')) :=
  codeLe_of_inr beta db db' h

theorem CodeLe.of_case_scrutinee (beta : Beta) {e e' : LTm Σ' n} {l r : LTm Σ' (n + 1)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.coprod X Y)) (de' : Derivation Σ' Γ₀ β e' (.coprod X Y))
    (dl : Derivation Σ' Γ₀ (β.snoc X) l A) (dr : Derivation Σ' Γ₀ (β.snoc Y) r A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.case de dl dr)) (Code.ofLetCase (.case de' dl dr)) :=
  codeLe_of_case_scrutinee beta de de' dl dr h

theorem CodeLe.of_let₂_scrutinee (beta : Beta) {e e' : LTm Σ' n} {c : LTm Σ' (n + 2)} {X Y A : Ty α}
    (de : Derivation Σ' Γ₀ β e (.product X Y)) (de' : Derivation Σ' Γ₀ β e' (.product X Y))
    (dc : Derivation Σ' Γ₀ ((β.snoc X).snoc Y) c A)
    (h : CodeLe (Code.ofLetCase de) (Code.ofLetCase de')) :
    CodeLe (Code.ofLetCase (.let₂ de dc)) (Code.ofLetCase (.let₂ de' dc)) :=
  codeLe_of_let₂_scrutinee beta de de' dc h

end Silmaril.Isotope.LambdaSSA.Acyclic.Native

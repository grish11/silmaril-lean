module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Formulas stored in thread and lock tokens

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.6 and 3.11. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {P Q : FmlIn T Γ}

/-- A handle detects the closed formula, even by one-way entailment. -/
theorem handle_iff (v : Tm S .pure Γ (.base T.tid)) :
    (handle v P).Entails (handle v Q) ↔ ∀ γ, P.at γ = Q.at γ := by
  constructor
  · intro h γ
    let a := T.tidN.nm (I.val v γ)
    have x : (hdl W a (P.at γ), Obs.none) ∈ (handle v P).sat γ := ⟨rfl, rfl⟩
    have eq : hdl W a (P.at γ) = hdl W a (Q.at γ) := (h γ x).1
    have e := congrArg (fun p : Part 𝔸 W T.Fml => p.2.1.val a) eq
    simp only [hdl, FMap.val_single_self, Option.some.injEq] at e
    exact congrArg Excl.val e
  · rintro eq γ w ⟨h, k⟩
    exact ⟨by rw [← eq]; exact h, k⟩

/-- Every positive share, plain or held, also detects the closed formula. -/
theorem cell_iff (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (held : Bool) (v : Tm S .pure Γ (.base T.lck)) :
    (cellA q hq hq' held v P).Entails (cellA q hq hq' held v Q) ↔ ∀ γ, P.at γ = Q.at γ := by
  constructor
  · intro h γ
    let a := T.lckN.nm (I.val v γ)
    let p := cellAt q hq hq' held v P γ
    have x : (p, Obs.none) ∈ (cellA q hq hq' held v P).sat γ := ⟨rfl, rfl⟩
    have e := congrArg (fun p : Part 𝔸 W T.Fml => p.2.2.1.val a) (h γ x).1
    simp only [p, a, cellAt, cell, FMap.val_single_self, Option.some.injEq] at e
    exact congrArg LCell.fml e
  · rintro eq γ w ⟨h, k⟩
    exact ⟨by simpa only [cellAt, eq] using h, k⟩

/-- Two standard formulas at the same level with the same meaning.
Replacing one by the other fails for both kinds of token. -/
theorem equivalent_bodies {Δ : Ctx Std.sig} (n : ℕ) (γ : (Std.model 𝔸).env Δ)
    (x : Tm Std.sig .pure Δ (.base .tid)) (y : Tm Std.sig .pure Δ (.base .lck)) :
    let U := Std.BodyIn.emp (𝔸 := 𝔸) (Γ := Δ)
    let A := U.fml n
    let B := (U.star U).fml n
    A.lv = B.lv ∧ A.assn = B.assn ∧ ¬ (handle x A).Entails (handle x B) ∧
      ∀ (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (held : Bool),
        ¬ (cellA q hq hq' held y A).Entails (cellA q hq hq' held y B) := by
  let U := Std.BodyIn.emp (𝔸 := 𝔸) (Γ := Δ)
  have ne : (U.fml n).at γ ≠ ((U.star U).fml n).at γ := by
    intro eq
    cases eq
  refine ⟨rfl, ?_, fun h => ne ((handle_iff x).mp h γ), fun q a b s h => ne ((cell_iff q a b s y).mp h γ)⟩
  rw [Std.fml_star_assn _ _ n n n, Std.fml_emp_assn, Std.star_emp]

end SSA.RuleCorrespondence.Proofs

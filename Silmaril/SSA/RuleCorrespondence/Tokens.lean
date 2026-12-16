module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
import Silmaril.Proofs.SSA.RuleCorrespondence.Tokens

/-!
# Formulas stored in thread and lock tokens

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.6 and 3.11. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RuleCorrespondence

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {P Q : FmlIn T Γ}

/-- A handle detects the closed formula, even by one-way entailment. -/
theorem handle_iff (v : Tm S .pure Γ (.base T.tid)) :
    (handle v P).Entails (handle v Q) ↔ ∀ γ, P.at γ = Q.at γ :=
  Proofs.handle_iff v

/-- Every positive share, plain or held, also detects the closed formula. -/
theorem cell_iff (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (held : Bool) (v : Tm S .pure Γ (.base T.lck)) :
    (cellA q hq hq' held v P).Entails (cellA q hq hq' held v Q) ↔ ∀ γ, P.at γ = Q.at γ :=
  Proofs.cell_iff q hq hq' held v

/-- Two standard formulas at the same level with the same meaning.
Replacing one by the other fails for both kinds of token. -/
theorem equivalent_bodies {Δ : Ctx Std.sig} (n : ℕ) (γ : (Std.model 𝔸).env Δ)
    (x : Tm Std.sig .pure Δ (.base .tid)) (y : Tm Std.sig .pure Δ (.base .lck)) :
    let U := Std.BodyIn.emp (𝔸 := 𝔸) (Γ := Δ)
    let A := U.fml n
    let B := (U.star U).fml n
    A.lv = B.lv ∧ A.assn = B.assn ∧ ¬ (handle x A).Entails (handle x B) ∧
      ∀ (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (held : Bool),
        ¬ (cellA q hq hq' held y A).Entails (cellA q hq hq' held y B) :=
  Proofs.equivalent_bodies n γ x y

end SSA.RuleCorrespondence

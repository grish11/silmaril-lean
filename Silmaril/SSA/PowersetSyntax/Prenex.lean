module

public import Silmaril.SSA.PowersetSyntax.PrenexDefs
import Silmaril.Proofs.SSA.PowersetSyntax.Prenex
import Silmaril.Proofs.SSA.PowersetSyntax.PrenexLimit

/-!
# Which order of disjunction and quantification is possible in S6?

Krishnaswami's historical powerset note allows additional logical sorts
and imposes no inhabitance condition. `op_inversion` gives each disjunct
its own parameters. Requiring one common outer list is sufficient but
in general too strong for E1–E5. This distinction and the proof are
new. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {A : Sequents D} {C : Contracts D}
    {Γ : Ctx S} {L : S.LTy} {Δ : List D.Kind} {ρ : Names D Γ Δ}
    {U V : Form D Δ} {Q : Label D Δ L}

/-- The common-prefix condition implies the exact finite typing. -/
theorem typing_of_prenex {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : Reg S (S.etrg f :: Γ) L} (h : Entails A U V)
    (k : Prenex (OpStep (C f) v (Typing A C r)) Δ ρ V Q) :
    Typing A C (.op f v r) Δ ρ U Q :=
  .conseq (Proofs.prenex_expand k) h (fun _ => .refl _)

namespace PrenexExample

variable {B : Base} (E : Existing B)

/-- Use the constant ghost on one branch and a function of a fresh
parameter on the other. The second instruction accepts either post. -/
theorem normal :
    Normal (bare B.lang) (contracts E) (code B) [] (names B) (allowed .entry) (fun _ => .top) :=
  Proofs.prenex_example E

/-- Even allowing arbitrary ghosts, separately quantified frames,
and unnormalized continuation typings, no common prefix suffices.
The original signature and all its contracts are arbitrary. -/
theorem no_prenex (Q : Label B.lang [] (.arr .unit)) :
    ¬ ∃ V, Entails (bare B.lang) (allowed .entry) V ∧ Prenex (step E) [] (names B) V Q :=
  Proofs.PrenexLimit.no_prenex E Q

end PrenexExample
end Silmaril.SSA.PowersetSyntax

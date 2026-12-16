module

public import Silmaril.SSA.ExecGhost.Closed.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms

/-!
# S12 for regions of Neel Krishnaswami's pinned calculus

The original syntax permits live ghost binders and additional formers.
This bridge requires structural erasure of the denotation at the given
environment. It does not presume that the old judgement implies separation.
-/

public section

namespace SSA.ExecGhost.Proofs

open Nom Pool Ref SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r : CTm T Γ l .reg} {exec : (actSigOf S I.base).Kind → Prop}
  {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} {m : 𝔸} {D : Finset 𝔸}
  {frame : Part 𝔸 W T.Fml} {w : W} {tokens : Tok 𝔸 T.Fml} {u : Thread 𝔸 I.sig (I.lab l)}

/-- Pinned semantic validity discharges the observation and ownership
premises. A region can be run at any supplied environment. -/
theorem region_erasure (hE : I.mach.Equivariant) (valid : CValidReg L r P)
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Erases (kinds exec) (Tree.forget (r.den γ)) u) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) u w := by
  have hs := valid γ q pre D env part
  have eqv := Model.mt_equivariant hE
  have hn := no_scheduler_fault eqv (Pool.Rel.init hs fit known main)
  exact closed_runs eqv hs fit known main hu he (valid_of_no_fault exec hn)

/-- Use the standard partial soundness theorem with its two excluded
effect-equality rules. -/
theorem derivation_erasure {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {ε : 𝓔.E Γ}
    (der : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Erases (kinds exec) (Tree.forget (r.den γ)) u) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) u w := by
  exact region_erasure hE (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' der).1
    pre env part fit known main hu he

end SSA.ExecGhost.Proofs

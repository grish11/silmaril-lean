module

public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms

/-!
# Threaded typing rules by former

New classification for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3 and `proofs-syntax.md` (S6). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.RuleCorrespondence

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Nonstructural rule tags by the root syntax and mode of a typing leaf.
Membership records a possible rule name and does not assert its premises. -/
def tags (μ : Mode) : {Γ : Ctx S} → {k : S.LTy} → {P : S.CTy} → CTm T Γ k P → List CRule
  | _, _, _, .stoup => [.stoup]
  | _, _, _, .fst _ => [.fst]
  | _, _, _, .snd _ => [.snd]
  | _, _, _, .pair _ _ => [.pair]
  | _, _, _, .top => [.top]
  | _, _, _, .lam _ => [.lam]
  | _, _, _, .fix _ _ => match μ with | .part => [.fix] | .tot => [.fixTotal]
  | _, _, .lab _, .slet _ _ => [.sletLab]
  | _, _, .reg, .slet _ _ => [.sletReg]
  | _, _, _, .app _ _ => [.app]
  | _, _, _, .let_ _ _ => [.let_]
  | _, _, _, .letpair _ _ => [.letpair]
  | _, _, _, .case _ _ _ => [.case]
  | _, _, _, .abort _ => [.abort]
  | _, _, _, .op _ _ _ => [.op, .opFresh]
  | _, _, _, .inhale _ _ _ => match μ with | .part => [.inhale] | .tot => [.inhaleTotal]
  | _, _, _, .exhale _ _ _ => [.exhale]
  | _, _, _, .observe _ _ _ => [.observe]
  | _, _, _, .new _ => [.new]
  | _, _, _, .fork _ _ _ _ => match μ with | .part => [.fork] | .tot => [.forkTotal]
  | _, _, _, .join _ _ => match μ with | .part => [.join] | .tot => [.joinTotal]
  | _, _, _, .detach _ _ => [.detach]
  | _, _, _, .newlock _ _ => [.newlock]
  | _, _, _, .acquire _ _ => [.acquire, .acquire1]
  | _, _, _, .release _ _ => [.release]
  | _, _, _, .destroy _ _ => [.destroy]

end SSA.RuleCorrespondence

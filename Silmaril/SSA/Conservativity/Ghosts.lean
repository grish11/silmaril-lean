module

public import Silmaril.SSA.Conservativity.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms

@[expose] public section

namespace SSA.Conservativity

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

/-- A real, immediate return with no assumptions on its input. -/
def done : Reg S Γ (.arr .unit) := .app .stoup .unit

/-- Inhale followed by the matching exhale, before returning. -/
noncomputable def probe (T : ThrModel I) {A : S.Ty} (Q : Assn I (A :: Γ)) :
    CTm T Γ (.arr .unit) .reg :=
  .inhale A Q (.exhale .unit Q.wk (done.emb T).wk.wk)

end SSA.Conservativity

module

public import Silmaril.SSA.HavocDerivations.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Removal

/-! # A second reset of one cell absorbs the first across any independent primitive -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

/-- Removal of a named cell exchanges with any independent standard
primitive. The suffix retains the primitive response. -/
theorem cell_exhale (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt v e)).star F.wk) ε)) :
    D (.eqReg b L (.exhale .unit Q.wk (CTm.op f v r).wk)
      (.op f v (.exhale .unit Q.wk.wk r.wk)) (input Q ((spec f).preAt v e) F)) :=
  Proofs.cell_exhale cell h

/-- Havoc-past for every standard primitive on a separate footprint,
including nondeterministic choice, changing writes and free. -/
theorem cell_past (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r)))
      (.op f v (CTm.havoc Q.wk r)) (input Q ((spec f).preAt v e) F)) :=
  Proofs.cell_past cell h

/-- Concurrent §4.11. When the suffix ignores the cell, exchange is
derivable even for free. Without this premise use cell_past. -/
theorem cell_commute_of_ignores (cell : Q.Entails (ptAny l))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε))
    (ig : D (.eqReg b L.wk r (CTm.havoc Q.wk r) (input Q.wk ((spec f).postAt v e) F.wk))) :
    D (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt v e) F)) :=
  Proofs.cell_commute_of_ignores cell h ig

end SSA.HavocDerivations

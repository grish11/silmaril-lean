module

public import Silmaril.SSA.StoupRead.Path.Defs
import Silmaril.Proofs.SSA.StoupRead.Path.Trace
import Silmaril.Proofs.SSA.StoupRead.Path.Rebuild

/-! # Syntactic substitution through paths of standard reads -/

public section

namespace Silmaril.SSA.StoupRead

open _root_.SSA Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx Std.sig} {l : Std.sig.LTy} {A B : Std.sig.Ty}
variable {Ax : CAx (Std.thr 𝔸)} {μ ν : Mode} {n m : Nat} {φ ε δ : Fx} {b : Bool}
variable {Q : CAssn (Std.thr 𝔸) Γ} {L : LTyR (Std.thr 𝔸).parts Γ l}
variable {Z : CAssn (Std.thr 𝔸) (A :: Γ)} {H : CAssn (Std.thr 𝔸) (B :: Γ)}
variable {r s : CTm (Std.thr 𝔸) Γ (.arr A) .reg}
variable {u v : CTm (Std.thr 𝔸) (B :: Γ) (.arr A) .reg}
variable {t t' : CTm (Std.thr 𝔸) Γ l (.lab (.arr A))}

/-- This direction accepts all rules and arbitrary effect algebras. -/
theorem reaches {𝓔 : CEffAlg (Std.thr 𝔸)} {e : 𝓔.E Γ} {z : CTm (Std.thr 𝔸) Γ l .reg}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.reg μ L z Q e)) : Reaches L z Q :=
  Proofs.reaches d

/-- Equations certify both paths even when separate typings are unavailable. -/
theorem reaches_eq_reg {𝓔 : CEffAlg (Std.thr 𝔸)} {x y : CTm (Std.thr 𝔸) Γ l .reg}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.eqReg b L x y Q)) : Reaches L x Q ∧ Reaches L y Q :=
  Proofs.reaches_eq_reg d

theorem reaches_eq_lam {𝓔 : CEffAlg (Std.thr 𝔸)} {x y : CTm (Std.thr 𝔸) (B :: Γ) l .reg}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.eqLab b L (.lam x) (.lam y) (.arr B H ε))) :
    Reaches L.wk x H ∧ Reaches L.wk y H :=
  Proofs.reaches_eq_lam d

/-- Sufficient in either mode, with only a bound on the exit effect. -/
theorem rebuild (path : Path r n) (reach : Reaches (.arr A Z φ) r Q) (bound : φ.le ε) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.reg μ (.arr A Z φ) r Q ε) :=
  Proofs.rebuild path reach bound

/-- Reconstruct at the requested mode and bound, independently of the input annotation. -/
theorem eliminate (path : Path r n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr A Z φ) r Q δ)) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.reg ν (.arr A Z φ) r Q ε) :=
  rebuild path (reaches d) bound

theorem eliminate_lam (path : Path u n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab μ (.arr A Z φ) (.lam u) (.arr B H δ))) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv)
      (.lab ν (.arr A Z φ) (.lam u) (.arr B H ε)) :=
  .lam (by decide) ν (rebuild path (Proofs.reaches_lam d) bound)

variable (laws : CLaw.SubstClosed (Std.eff 𝔸) Ax)
include laws

theorem subst_region (path : Path r n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr A Z φ) r Q δ))
    (rep : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L t (.arr A Z φ))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg ν L (r.ssubst t) Q ε) :=
  (eliminate (ν := ν) path bound d).ssubst_reg_of_noRoInv laws (fun _ h => h) id rep

theorem subst_label (path : Path u n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab μ (.arr A Z φ) (.lam u) (.arr B H δ)))
    (rep : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L t (.arr A Z φ))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L ((CTm.lam u).ssubst t) (.arr B H ε)) :=
  (eliminate_lam (ν := ν) path bound d).ssubst_lab_of_noRoInv laws (fun _ h => h) id rep

theorem subst_eq_region (pr : Path r n) (ps : Path s m)
    (dt : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t (.arr A Z φ)))
    (dt' : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t' (.arr A Z φ)))
    (et : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b L t t' (.arr A Z φ)))
    (er : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqReg b (.arr A Z φ) r s Q)) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqReg b L (r.ssubst t) (s.ssubst t') Q) :=
  CDerOn.ssubst_eqReg_of_noRoInv laws (fun _ h => h) dt dt'
    (rebuild pr (reaches_eq_reg er).1 (Fx.le_refl φ))
    (rebuild ps (reaches_eq_reg er).2 (Fx.le_refl φ)) et er

theorem subst_eq_label (pu : Path u n) (pv : Path v m)
    (dt : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t (.arr A Z φ)))
    (dt' : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t' (.arr A Z φ)))
    (et : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b L t t' (.arr A Z φ)))
    (eu : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b (.arr A Z φ) (.lam u) (.lam v) (.arr B H ε))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax
      (.eqLab b L ((CTm.lam u).ssubst t) ((CTm.lam v).ssubst t') (.arr B H ε)) :=
  Proofs.subst_eq_label laws pu pv dt dt' et eu

open RefinedConcurrent

/-- The two reads share one cell and return it intact. -/
theorem read_twice
    (v : Tm Std.sig .pure Γ (.base .loc)) :
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let M := LTyR.arr (I := (Std.thr 𝔸).parts) .unit Q.wk Fx.one
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg .tot M (r.ssubst t) Q Fx.one) :=
  Proofs.read_twice laws v

end Silmaril.SSA.StoupRead

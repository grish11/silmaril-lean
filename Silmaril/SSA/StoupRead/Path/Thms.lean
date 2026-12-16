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
variable {Ax : CAx (Std.thr 𝔸)} {μ ν : Mode} {n m : Nat} {φ ε δ : Fx}
variable {Q : CAssn (Std.thr 𝔸) Γ} {L : LTyR (Std.thr 𝔸).parts Γ l}
variable {Z : CAssn (Std.thr 𝔸) (A :: Γ)} {H : CAssn (Std.thr 𝔸) (B :: Γ)}
variable {r s : CTm (Std.thr 𝔸) Γ (.arr A) .reg}
variable {u v : CTm (Std.thr 𝔸) (B :: Γ) (.arr A) .reg}
variable {t t' : CTm (Std.thr 𝔸) Γ l (.lab (.arr A))}

/-- This direction accepts all rules and arbitrary effect algebras. -/
theorem reaches {𝓔 : CEffAlg (Std.thr 𝔸)} {e : 𝓔.E Γ} {z : CTm (Std.thr 𝔸) Γ l .reg}
    (d : CDer (Std.specs 𝔸) 𝓔 Ax (.reg μ L z Q e)) : Reaches L z Q :=
  Proofs.reaches d

/-- Sufficient in either mode, with only a bound on the exit effect. -/
theorem rebuild (path : Path r n) (reach : Reaches (.arr A Z φ) r Q) (bound : φ.le ε) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.reg μ (.arr A Z φ) r Q ε) :=
  Proofs.rebuild path reach bound

theorem eliminate (path : Path r n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr A Z φ) r Q ε)) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv) (.reg μ (.arr A Z φ) r Q ε) :=
  rebuild path (reaches d) bound

theorem eliminate_lam (path : Path u n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab μ (.arr A Z φ) (.lam u) (.arr B H ε))) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) Ax (· ≠ .roInv)
      (.lab μ (.arr A Z φ) (.lam u) (.arr B H ε)) :=
  .lam (by decide) μ (rebuild path (Proofs.reaches_lam d) bound)

variable (laws : CLaw.SubstClosed (Std.eff 𝔸) Ax)
include laws

theorem subst_region (path : Path r n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg μ (.arr A Z φ) r Q ε))
    (mode : Mode.Below ν μ)
    (rep : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L t (.arr A Z φ))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg ν L (r.ssubst t) Q ε) :=
  (eliminate path bound d).ssubst_reg_of_noRoInv laws (fun _ h => h) mode rep

theorem subst_label (path : Path u n) (bound : φ.le ε)
    (d : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab μ (.arr A Z φ) (.lam u) (.arr B H ε)))
    (mode : Mode.Below ν μ)
    (rep : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L t (.arr A Z φ))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab ν L ((CTm.lam u).ssubst t) (.arr B H ε)) :=
  (eliminate_lam path bound d).ssubst_lab_of_noRoInv laws (fun _ h => h) mode rep

variable {b : Bool}

theorem subst_eq_region (pr : Path r n) (ps : Path s m) (br : φ.le ε) (bs : φ.le δ)
    (dr : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg .part (.arr A Z φ) r Q ε))
    (ds : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.reg .part (.arr A Z φ) s Q δ))
    (dt : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t (.arr A Z φ)))
    (dt' : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t' (.arr A Z φ)))
    (et : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b L t t' (.arr A Z φ)))
    (er : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqReg b (.arr A Z φ) r s Q)) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqReg b L (r.ssubst t) (s.ssubst t') Q) :=
  CDerOn.ssubst_eqReg_of_noRoInv laws (fun _ h => h) dt dt'
    (eliminate pr br dr) (eliminate ps bs ds) et er

theorem subst_eq_label (pu : Path u n) (pv : Path v m) (bound : φ.le ε)
    (du : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part (.arr A Z φ) (.lam u) (.arr B H ε)))
    (dv : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part (.arr A Z φ) (.lam v) (.arr B H ε)))
    (dt : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t (.arr A Z φ)))
    (dt' : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.lab .part L t' (.arr A Z φ)))
    (et : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b L t t' (.arr A Z φ)))
    (eu : CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax (.eqLab b (.arr A Z φ) (.lam u) (.lam v) (.arr B H ε))) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) Ax
      (.eqLab b L ((CTm.lam u).ssubst t) ((CTm.lam v).ssubst t') (.arr B H ε)) :=
  CDerOn.ssubst_eqLab_of_noRoInv laws (fun _ h => h) dt dt'
    (eliminate_lam pu bound du) (eliminate_lam pv bound dv) et eu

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

module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Read

/-!
# Stoup substitution in the concurrent calculus

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

/-! ## S4. Failure of unrestricted syntactic stoup substitution -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem weakRead_valid (f : Std.SEOp) : ((weakRead 𝔸).sp f).Valid ((weakRead 𝔸).fresh f) :=
  Proofs.weakRead_valid f

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}

variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

/-- A typing at a state requires enough cells for each consecutive read. -/
theorem read_bound {r : CTm (Std.thr 𝔸) Γ l .reg} {μ : Mode} {Q : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ l} {ε : 𝓔.E Γ}
    (h : CDer (weakRead 𝔸) 𝓔 Ax (.reg μ L r Q ε))
    {γ : (Std.model 𝔸).env Γ} {z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (hz : z ∈ Q.sat γ) :
    reads r ≤ z.1.1.dom.card :=
  Proofs.read_bound h hz

/-- With valid triples and no custom equations, unrestricted (S4) fails
    even from two total typings. The result cannot be typed at any effect. -/
theorem stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) :=
  Proofs.stoup_fails 𝔸

end

end SSA.RefinedConcurrent

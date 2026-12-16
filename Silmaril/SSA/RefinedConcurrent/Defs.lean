module

public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Refined concurrent SSA

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

@[expose] public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Keep all of Krishnaswami's standard specifications except the postcondition
    of read. It now guarantees nothing about the value or the resource. -/
noncomputable def weakRead (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (Std.model 𝔸) :=
  { Std.specs 𝔸 with
    sp
      | .read => { Std.readSpec with post := fun _ _ _ => Set.univ, post_smul := fun _ _ _ _ _ _ => trivial }
      | f => (Std.specs 𝔸).sp f }

/-- Count consecutive reads, looking through jumps to abstractions.
    Other constructors end the count. -/
def reads : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    CTm (Std.thr 𝔸) Γ l P → Nat
  | _, _, _, .lam r => reads r
  | _, _, _, .app t _ => reads t
  | _, _, _, .op .read _ r => reads r + 1
  | _, _, _, _ => 0

variable {Γ : Ctx Std.sig}

/-- Read a cell and jump to the stoup with unit. -/
def readJump (v : Tm Std.sig .pure Γ (.base .loc)) : CTm (Std.thr 𝔸) Γ (.arr .unit) .reg :=
  .op Std.SEOp.read v (.app .stoup .unit)

/-- The owned heap cell containing zero. -/
noncomputable def owned (v : Tm Std.sig .pure Γ (.base .loc)) : CAssn (Std.thr 𝔸) Γ :=
  liftA (Std.thr 𝔸) (Std.pt v (Std.numT 0))

end

end SSA.RefinedConcurrent

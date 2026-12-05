module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Examples

/-!
# SPARC TSO: laws of pomset footprints

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, Def. 3.4.

* Only nonempty pomsets have footsteps (`FP.nonempty`). In particular
  `⟦∅⟧_Λ = ∅`, so the trivial splits `P = P;∅` and `P = P ∥ ∅` add nothing.
* Every footstep consists of finite states (`FP.finite`), i.e. lies in `Σ × Σ`.
* For a one-event pomset `{λ}`, `Act` is the only rule that applies
  (`FP.single_iff`). This gives the paper's equation
  `⟦{λ}⟧_{Λ₁;{λ};Λ₂} = ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*` (`pomsetFp_single`).
* Regressions: a buffered write and its flush, by `Seq`, and `δ ∥ δ`, by `Par`.

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem FP.nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : Nonempty P.E :=
  Proofs.Semantics.SparcTso.PomsetFootprint.nonempty h

theorem FP.finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : s.Finite :=
  Proofs.Semantics.SparcTso.PomsetFootprint.finite h

theorem FP.single_iff {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP P Λ s ↔ ∃ L₁ L₂ : List (Loc × Val), Λ = L₁.map .inr ++ .inl e :: L₂.map .inr ∧
      s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.single_iff e he Λ s

/-- The `Act` rule as an equation: `⟦{λ}⟧_{Λ₁;{λ};Λ₂} = ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*`. -/
theorem pomsetFp_single {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (L₁ L₂ : List (Loc × Val)) :
    pomsetFp P (L₁.map .inr ++ .inl e :: L₂.map .inr) =
      seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.single_eq e he L₁ L₂

namespace PomsetFootprintExamples

/-- `[x̄:=1, x:=1] ∈ Γ(x̄:=1 → x:=1)`. -/
theorem flush_gamma : Gamma flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)] :=
  Proofs.Semantics.SparcTso.PomsetFootprint.flush_gamma

/-- `([x:0, x̄:v₀], [x:1, x̄:v₀]) ∈ ⟦x̄:=1 → x:=1⟧_{[x̄:=1, x:=1]}`. -/
theorem flush_mem :
    FP flushPomset [.inl (0 : Fin 2), .inl (1 : Fin 2)]
      (union (gl () 0) (bf () .zero), union (gl () 1) (bf () .zero)) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.flush_mem

/-- `([ ], [ ]) ∈ ⟦δ ∥ δ⟧_{[δ, δ]}`: the `Par` rule deletes the other component's `δ`. -/
theorem skipPar_mem : FP skipPar [.inl false, .inl true] (BState.empty, BState.empty) :=
  Proofs.Semantics.SparcTso.PomsetFootprint.skipPar_mem

end PomsetFootprintExamples

end Silmaril.Semantics.SparcTso

module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Basic
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Examples
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Iso
import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Shape
public import Silmaril.Semantics.Pomset.Split.Thms
public import Silmaril.Semantics.Pomset.Thms

/-!
# SPARC TSO: laws of pomset footprints

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4, Def. 3.4.

* Only nonempty pomsets have footsteps (`FP.nonempty`). In particular
  `⟦∅⟧_Λ = ∅`, so the trivial splits `P = P;∅` and `P = P ∥ ∅` add nothing.
* Every footstep consists of finite states (`FP.finite`), i.e. lies in `Σ × Σ`.
* For a one-event pomset `{λ}`, `Act` is the only rule that applies
  (`FP.single_iff`). This gives the paper's equation
  `⟦{λ}⟧_{Λ₁;{λ};Λ₂} = ⟦Λ₁⟧* ◁ ⟦λ⟧ ◁ ⟦Λ₂⟧*` (`pomsetFp_single`).
* `⟦P⟧_Λ` and `Γ(P)` are invariant under isomorphism (`FP.iso_iff`,
  `pomsetFp_iso`, `Gamma.iso_iff`), with `Λ` transported along the isomorphism.
  In particular `⟦(P₁;P₂);P₃⟧_Λ = ⟦P₁;(P₂;P₃)⟧_Λ` and
  `⟦(P₁∥P₂)∥P₃⟧_Λ = ⟦P₁∥(P₂∥P₃)⟧_Λ` (`pomsetFp_seq_assoc`, `pomsetFp_par_assoc`).
* Prop. 3.5: a pomset with a footstep is series-parallel (`SP.of_pomsetFp_nonempty`),
  and finite (`FP.finite_events`).
* Regressions: a buffered write and its flush, by `Seq`, and `δ ∥ δ`, by `Par`.

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open Pomset BState Footstep

universe u u' v w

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

omit [DecidableEq Loc] in
theorem Slot.label_map {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (x : Slot P) : (Slot.map e x).label = x.label :=
  Proofs.Semantics.SparcTso.PomsetFootprint.slot_label_map e x

omit [DecidableEq Loc] in
/-- `Γ` is invariant under isomorphism. -/
theorem Gamma.iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : Gamma Q (Λ.map (Slot.map e)) ↔ Gamma P Λ :=
  Proofs.Semantics.SparcTso.PomsetFootprint.gamma_iso_iff e Λ

/-- Footsteps are invariant under isomorphism ("`⟦P⟧_Λ` is well-defined with
regards to our identification of pomsets up-to-isomorphism"). -/
theorem FP.iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP Q (Λ.map (Slot.map e)) s ↔ FP P Λ s :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_iso_iff e Λ s

theorem pomsetFp_iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : pomsetFp Q (Λ.map (Slot.map e)) = pomsetFp P Λ :=
  Set.ext fun s => FP.iso_iff e Λ s

/-- `⟦(P₁;P₂);P₃⟧_Λ = ⟦P₁;(P₂;P₃)⟧_Λ`. -/
theorem pomsetFp_seq_assoc (P₁ P₂ P₃ : Pomset.{u} (Act Loc Val))
    (Λ : List (Slot (Pomset.seq (Pomset.seq P₁ P₂) P₃))) :
    pomsetFp (Pomset.seq P₁ (Pomset.seq P₂ P₃)) (Λ.map (Slot.map (seqAssoc P₁ P₂ P₃))) =
      pomsetFp (Pomset.seq (Pomset.seq P₁ P₂) P₃) Λ :=
  pomsetFp_iso _ Λ

/-- `⟦(P₁∥P₂)∥P₃⟧_Λ = ⟦P₁∥(P₂∥P₃)⟧_Λ`. -/
theorem pomsetFp_par_assoc (P₁ P₂ P₃ : Pomset.{u} (Act Loc Val))
    (Λ : List (Slot (Pomset.par (Pomset.par P₁ P₂) P₃))) :
    pomsetFp (Pomset.par P₁ (Pomset.par P₂ P₃)) (Λ.map (Slot.map (parAssoc P₁ P₂ P₃))) =
      pomsetFp (Pomset.par (Pomset.par P₁ P₂) P₃) Λ :=
  pomsetFp_iso _ Λ

/-- A pomset with a footstep is finite. -/
theorem FP.finite_events {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    {s : Footstep Loc Val} (h : FP P Λ s) : Finite P.E :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_finite_events h

theorem FP.sp {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : SP P :=
  Proofs.Semantics.SparcTso.PomsetFootprint.fp_sp h

/-- Prop. 3.5: if `⟦P⟧_Λ ≠ ∅`, then `P` is SP. -/
theorem SP.of_pomsetFp_nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)}
    (h : (pomsetFp P Λ).Nonempty) : SP P :=
  h.elim fun _ hs => FP.sp hs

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

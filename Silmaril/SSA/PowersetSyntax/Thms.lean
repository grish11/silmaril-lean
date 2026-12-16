module

public import Silmaril.SSA.PowersetSyntax.Typing
import Silmaril.Proofs.SSA.PowersetSyntax.Normalize
import Silmaril.Proofs.SSA.PowersetSyntax.Structural

/-!
# Finite inversion with syntactic assertions

New proofs of the typing part of S5 and of S6 in Neel Krishnaswami's
`notes/lab-assertions-powerset.md` §7.1. See NOTICES/KrishnaswamiSSA.
In particular take `A := bare D`. Neither contract validity nor a
semantic test for inclusion is assumed.
-/

public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {A : Sequents D} {C : Contracts D}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t : LTm S Γ L P}
    {Δ : List D.Kind} {ρ : Names D Γ Δ} {U V : Refine D Δ P} {Q R : Label D Δ L}

/-- The structural argument also applies to other head rules whenever
a framed head can be derived by an ordered block. -/
theorem closure_iff_block {H : Relation D Γ L P}
    (hf : ∀ Δ ρ U Q F, H Δ ρ U Q → Block A H Δ ρ (frame P U F) (frame (.lab L) Q F)) :
    Closure A H Δ ρ U Q ↔ Block A H Δ ρ U Q :=
  ⟨Proofs.order_blocks hf, Proofs.expand⟩

theorem Normal.of_head (h : Head C (Block A) t Δ ρ U Q) : Normal A C t Δ ρ U Q :=
  Proofs.head h

theorem Normal.conseq (h : Normal A C t Δ ρ V Q) (sub : Below A P U V) :
    Normal A C t Δ ρ U Q := Proofs.strengthen h sub

theorem Normal.narrow (h : Normal A C t Δ ρ U Q) (sub : Below A (.lab L) Q R) :
    Normal A C t Δ ρ U R := Proofs.narrow h sub

/-- S5 for typing. Recursively push the frame into pre/post instances,
invariants, and the stoup. No standalone frame survives. -/
theorem Normal.frame (h : Normal A C t Δ ρ U Q) (F : Form D Δ) :
    Normal A C t Δ ρ (frame P U F) (frame (.lab L) Q F) :=
  Proofs.normal_frame h F

/-- S6. At every node the order is head, stoup narrowing, existential
closure, finite join, input consequence. The empty join is region-only. -/
theorem typing_iff_normal : Typing A C t Δ ρ U Q ↔ Normal A C t Δ ρ U Q := by
  rw [Proofs.normalize]

theorem Typing.normalize (h : Typing A C t Δ ρ U Q) : Normal A C t Δ ρ U Q :=
  typing_iff_normal.mp h

theorem Normal.typing (h : Normal A C t Δ ρ U Q) : Typing A C t Δ ρ U Q :=
  typing_iff_normal.mpr h

/-- A finite disjunction of existential clauses. Each leaf supplies an
actual ghost expression `e`, a frame `F`, and a normal continuation at
`Post[v,e,x] ∗ F` with the requested exits. Neither `e` nor `F` can
mention `x`. Each clause may bind different fresh parameters. -/
theorem op_inversion {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : Reg S (S.etrg f :: Γ) L} {U : Form D Δ} :
    Typing A C (.op f v r) Δ ρ U Q ↔
      ∃ V, Entails A U V ∧ Cover (OpStep (C f) v (Normal A C r)) ρ Q V :=
  Proofs.op_inversion

end Silmaril.SSA.PowersetSyntax

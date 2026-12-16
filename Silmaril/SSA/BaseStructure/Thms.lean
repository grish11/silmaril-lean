module

public import Silmaril.SSA.BaseStructure.Defs
public import Silmaril.SSA.HeapTypicality.Blocks.Thms
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then
import Silmaril.Proofs.SSA.BaseStructure.Model
import Silmaril.Proofs.SSA.BaseStructure.Frame

/-!
# Base structural metatheory

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-! ## Restricting the rules of the base judgment -/

/-- Enlarge the set of available rules. -/
theorem mono {R R' : Rule → Prop} {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) (hR : ∀ c, R c → R' c) : On Sg 𝓔 R' j :=
  Proofs.mono h hR

/-- Forget the rule restriction. -/
theorem toDer {R : Rule → Prop} {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Der Sg 𝓔 j :=
  Proofs.toDer h

/-- Lift any base derivation, including equations and axiom instances. -/
theorem toOn {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : On Sg 𝓔 (fun _ => True) j :=
  Proofs.toOn h

/-- A step with derivable premises makes a derivation. -/
theorem stepOn {R : Rule → Prop} {c : Rule} {j : Judg I 𝓔} (hc : R c)
    (h : Step Sg 𝓔 (On Sg 𝓔 R) c j) : On Sg 𝓔 R j :=
  Proofs.stepOn hc h

/-! ## S13 for base derivations -/

/-- The first half of what (S13) says of a judgement. -/
theorem original {R : Rule → Prop} {j : Judg I 𝓔} (h : ThenOK Sg R j) :
    On Sg 𝓔 R j :=
  Proofs.original h

/-- (S13), in the form of the induction. -/
theorem thenOK {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : ThenOK Sg (Rule.NoThen R) j :=
  Proofs.thenOK f rep h

/-- Eliminate both then rules throughout a base derivation. -/
theorem noThen {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoThen R) j :=
  Proofs.noThen f rep h

/-- S13 for the unrestricted base judgment. -/
theorem der_iff_noThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  Proofs.der_iff_noThen f rep

/-! ## The heap effect table -/

/-- The standard heap algebra represents all three-predicate meanings. -/
theorem heap_represents (N : Type) [DecidableEq N] [Infinite N] :
    Represents (HeapTypicality.effects N) :=
  Proofs.heap_represents N

/-- S13 applies to the standard heap effect table. -/
theorem heap_then (N : Type) [DecidableEq N] [Infinite N] :
    ThenLaws (HeapTypicality.effects N) :=
  Proofs.heap_then N

theorem heap_frame (N : Type) [DecidableEq N] [Infinite N] :
    FrameLaw (HeapTypicality.effects N) :=
  Proofs.heap_frame N

/-! ## S5 and simultaneous elimination -/

/-- (S5), in the form of the induction. -/
theorem frameOK {R : Rule → Prop} {j : Judg I 𝓔}
    (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : FrameOK Sg (Rule.NoFrame R) j :=
  Proofs.frameOK f h

/-- S5 preserves every other rule restriction exactly. -/
theorem noFrame {R : Rule → Prop} {j : Judg I 𝓔} (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoFrame R) j :=
  Proofs.noFrame f h

/-- All four base frame rules can be removed at once. -/
theorem der_iff_noFrame (f : FrameLaw 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun _ => True)) j :=
  Proofs.der_iff_noFrame f

/-- Neither elimination reintroduces the other's excluded rules. -/
theorem der_iff_noThen_noFrame (f : ThenLaws 𝓔) (rep : Represents 𝓔) (g : FrameLaw 𝓔)
    {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)) j :=
  Proofs.der_iff_noThen_noFrame f rep g

end SSA.BaseStructure

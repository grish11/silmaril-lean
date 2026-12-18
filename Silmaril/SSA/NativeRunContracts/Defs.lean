module

public import Silmaril.SSA.StandardClosedRuns.Institution.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Defs

/-!
# Native contracts for Neel Krishnaswami's concurrent SSA judgments

This independent Silmaril interpretation retains the term, input, part and exit
of each judgment. See the [guide](../../../docs/ssa/guides/native-run-contracts.md).
-/

@[expose] public section

namespace SSA.NativeRunContracts

open Nom Designated
open Designated.Ref hiding CJudg CEffAlg
open Designated.SC
open Vff77e904.Ref (CJudg CEffAlg)
open Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {N : S.ThrDes} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {G C : Type}

/-- Apply two interpretations to the same triple. -/
def together {U X : Type} (J K : Native.Meaning G U X C) : Native.Meaning G U X C :=
  fun g t p q => J g t p q ∧ K g t p q

/-- Check the two terms of an equation independently at the same input. -/
def both {U X : Type} (J : Native.Meaning G U X C) : Native.Meaning G U X (C × C) :=
  fun g ts p q => J g ts.1 p q ∧ J g ts.2 p q

section Safety

variable {I : Interpretation A B W} {T : ThrModel I N} {F : CEffAlg T}

/-- The institution interprets assertions on erased parts, including obligation tokens. -/
abbrev Owned (T : ThrModel I N) := LPart A W T.Fml

/-- A single native triple. The input, result and code types vary with the judgment. -/
structure Contract (T : ThrModel I N) where
  {Input Exit Code : Type}
  meaning : Native.Meaning Input (Owned T) Exit Code
  pre : Input → Set (Owned T)
  term : Code
  post : Input → Exit → Set (Owned T)

/-- Consequence from no premises at the identity link. -/
abbrev Contract.Valid (c : Contract T) : Prop :=
  Native.Valid c.meaning (Native.contract c.pre c.term c.post)

/-- Check all holdings admitted by erasure and knowledge at every larger reservation. -/
def safety (R : Designated.Ref.SafeRel T) (known : G → Finset A) (eval : C → G → T.Tr (I.lab l)) :
    Native.Meaning G (Owned T) (I.lab l) C :=
  fun g t p q => R.ValidAt q (known g) (eval t g) p

def regionSafety (R : Designated.Ref.SafeRel T) :
    Native.Meaning (I.env Γ) (Owned T) (I.lab l) (CTm T Γ ξ l .reg) :=
  safety R (fun γ => supp γ) (fun r γ => r.den γ)

/-- Reserve the names of both the environment and the incoming value. -/
def labelSafety (R : Designated.Ref.SafeRel T) :
    Native.Meaning (I.env Γ × I.lab k) (Owned T) (I.lab l) (CTm T Γ ξ l (.lab k)) :=
  safety R (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

/-- The program name can be a single region or a pair. -/
def region (J : Native.Meaning (I.env Γ) (Owned T) (I.lab l) C)
    (L : LTyR T.parts Γ l) (r : C) (P : CAssn T Γ) : Contract T :=
  ⟨J, P.sat, r, L.at⟩

/-- The precondition can depend on the incoming value. -/
def label (J : Native.Meaning (I.env Γ × I.lab k) (Owned T) (I.lab l) C)
    (L : LTyR T.parts Γ l) (t : C) (K : LTyR T.parts Γ k) : Contract T :=
  ⟨J, fun g => K.at g.1 g.2, t, fun g => L.at g.1⟩

/-- Equations require safety of both sides in partial mode, independently of their flag. -/
def safeContract (R : Mode → Designated.Ref.SafeRel T) : CJudg T F → Contract T
  | .reg m L r P _ => region (regionSafety (R m)) L r P
  | .lab m L t K => label (labelSafety (R m)) L t K
  | .eqReg _ L r u P => region (both (regionSafety (R .part))) L (r, u) P
  | .eqLab _ L t u K => label (both (labelSafety (R .part))) L (t, u) K

/-- At each relevant reservation, the known holdings admitted by the precondition
are exactly the image of the known holdings under the map. -/
def KnownImage (R : Designated.Ref.SafeRel T) {Y : Type} (f : Y → R.Rs)
    (K : Finset A → Y → Prop) (s : Finset A) (p : Set (Owned T)) : Prop :=
  ∀ D, s ⊆ D → ∀ ρ, R.er ρ ∈ p → (R.Kn D ρ ↔ ∃ y, K D y ∧ f y = ρ)

end Safety

variable {I : Model A B W} {T : ThrModel I.toInterpretation N} {F : CEffAlg T}

/-- The current SC readings are validity on runs and guarded hereditary totality. -/
def sc (T : ThrModel I.toInterpretation N) : Mode → Designated.Ref.SafeRel T
  | .part => scRuns T
  | .tot => V5f8fd950.Ref.scTotCl T

/-- Effects constrain exit tags and the order on runs. The safety reading checks
the resource postcondition. The effect reading quantifies over parts directly. -/
def effects (known : G → Finset A) (eval : C → G → T.Tr (I.lab l))
    (entry : G → Fx) (exit : I.lab l → Fx) : Native.Meaning G (Owned T) (I.lab l) C :=
  fun g t p _ => ∀ π, (entry g).has π → ∀ a ∈ p, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
    Pool.ValidRuns I.Mt T.sem (fun _ => {y | (exit y.1).has π}) (fun _ => ∅) D (eval t g) a.1 ∧
    V4b3f8f5b.SC.Pool.UnitR I.Mt T.sem π D (eval t g) a.1

def regionEffects (δ : Fx) (L : LTyR T.parts Γ l) :
    Native.Meaning (I.env Γ) (Owned T) (I.lab l) (CTm T Γ ξ l .reg) :=
  effects (fun γ => supp γ) (fun r γ => r.den γ) (fun _ => δ) L.fx

def labelEffects (K : LTyR T.parts Γ k) (L : LTyR T.parts Γ l) :
    Native.Meaning (I.env Γ × I.lab k) (Owned T) (I.lab l) (CTm T Γ ξ l (.lab k)) :=
  effects (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2) (fun g => K.fx g.2) L.fx

/-- Only typings promise effects. A valid equation checks safety of both terms. -/
def validContract (R : Mode → Designated.Ref.SafeRel T) : CJudg T F → Contract T
  | .reg m L r P ε => region (together (regionSafety (R m)) (regionEffects (F.fx ε) L)) L r P
  | .lab m L t K => label (together (labelSafety (R m)) (labelEffects K L)) L t K
  | j@(.eqReg ..) => safeContract R j
  | j@(.eqLab ..) => safeContract R j

/-- Use the caller's equality at the equation's own flag. Typings retain both readings. -/
def semContract (R : Mode → Designated.Ref.SafeRel T) (E : Bool → EqSemRuns T) : CJudg T F → Contract T
  | .eqReg b L r u P => region (StandardClosedRuns.Institution.regions (E b)) L (r, u) P
  | .eqLab b L t u K => label (StandardClosedRuns.Institution.labels (E b)) L (t, u) K
  | j@(.reg ..) => validContract R j
  | j@(.lab ..) => validContract R j

end SSA.NativeRunContracts

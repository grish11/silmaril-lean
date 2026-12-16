module

public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms

/-!
# Presenting Neel Krishnaswami's concurrent judgments

The source separates safety from effects. Here both are interpretations
of the same assertion/term/exit sentence. The resource includes the
obligation token. The kernel acts on parts without this token, hence the
three different projections of the postcondition.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}

abbrev Owned (T : ThrModel I) := LPart 𝔸 W T.Fml

/-- Entry effects can differ at different inputs to a label term. -/
inductive Reading (T : ThrModel I) (l : S.LTy) (G : Type) where
  | safety (mode : Mode)
  | effects (E : EffSem I) (entry : G → Fx) (exit : I.lab l → Fx)

/-- Decode an exit relation under the entry obligation. This factors the
source's postD, postT and postE through the interpreted postcondition. -/
def interpret {G N : Type} (read : Reading T l G) (known : G → Finset 𝔸)
    (eval : N → G → T.Tr (I.lab l)) : Native.Meaning G (Owned T) (I.lab l) N :=
  fun g t p q =>
    match read with
    | .safety .part =>
      ∀ a ∈ p, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
        I.Mt.SafeD T.sem (fun _ => {y | ∃ O, (y.2, a.2.set O) ∈ q y.1})
          (fun _ => ∅) D (eval t g) a.1
    | .safety .tot =>
      ∀ a ∈ p, ∀ D, known g ⊆ D → supp a.1 ⊆ D → ∀ m O, a.2.Allows m O →
        I.Mt.SafeDTot True T.sem T.lvl
          (fun O' _ => {y | (y.2, a.2.set O') ∈ q y.1 ∧ (a.2 = Obs.none → O' = O)})
          (fun _ _ => ∅) D (eval t g) a.1 m O
    | .effects E entry exit =>
      ∀ π, (entry g).has π → ∀ a ∈ p, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
        I.Mt.PiSafe T.sem (E.Ψ π) (thrGen π)
          (fun _ => {y | (∃ O, (y.2, a.2.set O) ∈ q y.1 ∧ (π = .ro → a.2.set O = a.2)) ∧
            (exit y.1).has π})
          (fun _ => ∅) D (eval t g) a.1

def regions (read : Reading T l (I.env Γ)) :
    Native.Meaning (I.env Γ) (Owned T) (I.lab l) (CTm T Γ l .reg) :=
  interpret read (fun γ => supp γ) (fun r γ => r.den γ)

def labels (read : Reading T l (I.env Γ × I.lab k)) :
    Native.Meaning (I.env Γ × I.lab k) (Owned T) (I.lab l) (CTm T Γ l (.lab k)) :=
  interpret read (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

def Region (m : Mode) (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  Native.Valid (regions (.safety m)) (Native.contract P.sat r L.at)

def Label (m : Mode) (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (K : LTyR T.parts Γ k) : Prop :=
  Native.Valid (labels (.safety m))
    (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

def RegionEffects (E : EffSem I) (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg)
    (P : CAssn T Γ) (ε : Fx) : Prop :=
  Native.Valid (regions (.effects E (fun _ => ε) L.fx)) (Native.contract P.sat r L.at)

def LabelEffects (E : EffSem I) (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (K : LTyR T.parts Γ k) : Prop :=
  Native.Valid (labels (.effects E (fun g => K.fx g.2) L.fx))
    (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

/-- Corresponds to CJudg.Valid. Equation judgments here assert safety of
both sides. An equation's actual equality semantics is a separate matter. -/
def Valid {E : CEffAlg T} (Es : EffSem I) : CJudg T E → Prop
  | .reg m L r P ε => Region m L r P ∧ RegionEffects Es L r P (E.fx ε)
  | .lab m L t K => Label m L t K ∧ LabelEffects Es L t K
  | .eqReg _ L r r' P => Region .part L r P ∧ Region .part L r' P
  | .eqLab _ L t t' K => Label .part L t K ∧ Label .part L t' K

end Silmaril.SSA.SeparationInstitution.Concurrent

module

public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! # λ_lab with assertions, ghost operations and exit effects -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Native.Refined

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

/-- The effect on entry and the effects on exit belong to the
interpretation. Assertions are translated independently. -/
def regions (m : Mode) (ε : Fx) (φ : I.lab l → Fx) :
    Meaning (I.env Γ) W (I.lab l) (RTm I Γ l .reg) :=
  fun γ r p q => I.M.HoldsL m ε (supp γ) (r.den γ) p (post q) φ

def labels (m : Mode) (ε : I.lab k → Fx) (φ : I.lab l → Fx) :
    Meaning (I.env Γ × I.lab k) W (I.lab l) (RTm I Γ l (.lab k)) :=
  fun g t p q => I.M.HoldsL m (ε g.2) (supp g.1 ∪ supp g.2) (t.den g.1 g.2) p (post q) φ

def Region (m : Mode) (L : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ) (ε : Fx) : Prop :=
  Valid (regions m ε L.fx) (contract P.sat r L.at)

def Label (m : Mode) (L : LTyR I Γ l) (t : RTm I Γ l (.lab k)) (K : LTyR I Γ k) : Prop :=
  Valid (labels m K.fx L.fx) (contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

theorem region_iff (m : Mode) (L : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ) (ε : Fx) :
    Region m L r P ε ↔ ValidReg m L r P ε :=
  contract_iff _ _ _ _

theorem label_iff (m : Mode) (L : LTyR I Γ l) (t : RTm I Γ l (.lab k)) (K : LTyR I Γ k) :
    Label m L t K ↔ ValidLab m L t K :=
  (contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

/-- The agreement part of a refinement equation is a base entailment.
Its consequent tests all whole states extending the current part. -/
def agreeing {G X N : Type} [Nominal 𝔸 X]
    (p : G → Set W) (c d : G → Tree I.sig.R X) : Sentence (signature G W X N) :=
  .entails ⟨.atom p, .atom (fun g => {h | ∀ f w, SepAlg.Join h f w →
    I.M.out (c g) w = I.M.out (d g) w})⟩

def Holds {E : EffAlg I} : Judg I E → Prop
  | .reg m L r P ε => Region m L r P (E.fx ε)
  | .lab m L t K => Label m L t K
  | .eqReg L r r' P => Region .part L r P Fx.none ∧ Region .part L r' P Fx.none ∧
    Valid (regions .part Fx.none L.fx) (agreeing P.sat r.den r'.den)
  | .eqLab L t t' K => Label .part L t (K.set Fx.none) ∧ Label .part L t' (K.set Fx.none) ∧
    Valid (labels .part K.fx L.fx)
      (agreeing (fun g => K.at g.1 g.2) (fun g => t.den g.1 g.2) (fun g => t'.den g.1 g.2))

theorem holds_iff {E : EffAlg I} (j : Judg I E) : Holds j ↔ j.Valid := by
  cases j <;> simp only [Holds, Judg.Valid, region_iff, label_iff, EqReg, EqLab, valid_iff]
  · rfl
  · exact and_congr_right' (and_congr_right' ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩)

/-- Framing by a formula of the institution agrees with the native rule,
including the continuation effects. -/
theorem region_frame {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
    {P : Assn I Γ} {ε : Fx} (hw : NomSepAlg.W1 𝔸 W) (h : Region m L r P ε) (F : Assn I Γ) :
    Valid (regions m ε L.fx) (framed P.sat r L.at F.sat) := by
  apply (framed_iff ..).mpr
  intro γ
  exact ((region_iff ..).mp h γ).frame hw (L.supports_post γ) (F.supports γ) L.fx_inv

variable {Sg : Specs I} {E : EffAlg I} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (ha : ∀ {Δ : Ctx S} {j : S.LTy} (L : LTyR I Δ j) (r r' : RTm I Δ j .reg)
    (P : Assn I Δ), Sg.ax L r r' P → EqReg L r r' P)
include he hi hw hw' hs ha

theorem sound {j : Judg I E} (d : Der Sg E j) : Holds j :=
  (holds_iff j).mpr (Der.sound he hi hw hw' hs ha d)

end Silmaril.SSA.SeparationInstitution.Native.Refined

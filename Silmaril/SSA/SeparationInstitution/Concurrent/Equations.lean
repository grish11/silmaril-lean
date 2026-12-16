module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Thms

/-!
# Equations of annotated concurrent terms

A relational contract names a pair of terms and interprets the exit
formula with the same bound on the support of the final part as the direct logic. The
caller chooses the upstream equality for each flag.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {E : CEffAlg T}

def comparison {G N : Type} (eq : EqSem T) (known : G → Finset 𝔸)
    (eval : N → G → T.Tr (I.lab l)) : Native.Meaning G (Owned T) (I.lab l) (N × N) :=
  fun g pair p q => ∀ a ∈ p, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
    eq.Rel (Machine.namesPost {y | ∃ O, (y.2, a.2.set O) ∈ q y.1})
      (fun _ => ∅) D (eval pair.1 g) (eval pair.2 g) a.1

def RegionEq (eq : EqSem T) (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg)
    (P : CAssn T Γ) : Prop :=
  Native.Valid (comparison eq (fun γ => supp γ) (fun t γ => t.den γ))
    (Native.contract P.sat (r, r') L.at)

def LabelEq (eq : EqSem T) (L : LTyR T.parts Γ l) (t t' : CTm T Γ l (.lab k))
    (K : LTyR T.parts Γ k) : Prop :=
  Native.Valid (comparison eq (fun g => supp g.1 ∪ supp g.2) (fun u g => u.den g.1 g.2))
    (Native.contract (fun g : I.env Γ × I.lab k => K.at g.1 g.2) (t, t') (fun g => L.at g.1))

theorem regionEq_iff (eq : EqSem T) (L : LTyR T.parts Γ l) (r r' : CTm T Γ l .reg) (P : CAssn T Γ) :
    RegionEq eq L r r' P ↔ CEqReg eq L r r' P :=
  Native.contract_iff _ _ _ _

theorem labelEq_iff (eq : EqSem T) (L : LTyR T.parts Γ l) (t t' : CTm T Γ l (.lab k))
    (K : LTyR T.parts Γ k) : LabelEq eq L t t' K ↔ CEqLab eq L t t' K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

/-- The full judgment. The equality clauses depend on the given semantics. -/
def Sem (eqs : Bool → EqSem T) (Es : EffSem I) : CJudg T E → Prop
  | .eqReg b L r r' P => RegionEq (eqs b) L r r' P
  | .eqLab b L t t' K => LabelEq (eqs b) L t t' K
  | j => Valid Es j

theorem sem_iff (eqs : Bool → EqSem T) (Es : EffSem I) (j : CJudg T E) :
    Sem eqs Es j ↔ j.Sem eqs Es := by
  cases j <;> simp only [Sem, CJudg.Sem, valid_iff, regionEq_iff, labelEq_iff]

theorem Sem.valid {eqs : Bool → EqSem T} {Es : EffSem I} {j : CJudg T E} (h : Sem eqs Es j) :
    Valid Es j :=
  (valid_iff Es j).mpr ((sem_iff eqs Es j).mp h).valid

/-- Any permitted subset of the source rules, including the full calculus.
Equality laws and preservation of effects are required only where enabled. -/
theorem soundOn {Es : EffSem I} {Sg : Specs I} {Ax : CAx T} {R : CRule → Prop}
    {j : CJudg T E} (eqs : Bool → EqSem T)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hg : EffGens Es Sg E)
    (laws : R .law → ∀ b, (eqs b).Sat Es E Ax b)
    (keep : R .eqEffectReg ∨ R .eqEffectLab → (eqs false).KeepsEff Es)
    (d : CDerOn Sg E Ax R j) : Sem eqs Es j :=
  (sem_iff eqs Es j).mpr (CDerOn.sound eqs he hi hw hw' hl hs hg laws keep d)

end Silmaril.SSA.SeparationInstitution.Concurrent

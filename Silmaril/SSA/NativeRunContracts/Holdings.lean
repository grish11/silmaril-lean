module

public import Silmaril.SSA.NativeRunContracts.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Thms
import Silmaril.Proofs.SSA.NativeRunContracts.Holdings

/-! Local change of holdings for Neel Krishnaswami’s safety interface. -/

public section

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

variable {I : Interpretation A B W} {T : ThrModel I N} {R : Designated.Ref.SafeRel T}
  {Y : Type} {f : Y → R.Rs} {K : Finset A → Y → Prop}
  {p : Set (Owned T)} {s : Finset A} {q : PostL T l} {c : T.Tr (I.lab l)}

/-- Every knowledge-preserving section suffices at every reservation and precondition. -/
theorem knownImage_of_sect (σ : R.Sect f K) : KnownImage R f K s p :=
  Proofs.knownImage_of_sect σ

/-- Local coverage suffices. There is no global section or monotonicity hypothesis. -/
theorem comap_validAt_iff (h : KnownImage R f K s p) :
    (R.comap f K).ValidAt q s c p ↔ R.ValidAt q s c p :=
  Proofs.comap_validAt_iff h

/-- Coverage is also necessary for equivalence uniformly over all holding tests.
The test may inspect the enlarged reservation. -/
theorem knownImage_iff (q : PostL T l) (c : T.Tr (I.lab l)) :
    KnownImage R f K s p ↔
      ∀ test : Finset A → R.Rs → Prop,
        let R' := { R with safe := fun _ D _ ρ => test D ρ }
        (R'.comap f K).ValidAt q s c p ↔ R'.ValidAt q s c p :=
  Proofs.knownImage_iff q c

/-- The admitted holdings may vary with the input and the enlarged reservation. -/
theorem comap_contract_iff (known : G → Finset A) (eval : C → G → T.Tr (I.lab l))
    (pre : G → Set (Owned T)) (t : C) (post : G → PostL T l)
    (h : ∀ g, KnownImage R f K (known g) (pre g)) :
    Native.Valid (safety (R.comap f K) known eval) (Native.contract pre t post) ↔
      Native.Valid (safety R known eval) (Native.contract pre t post) :=
  Proofs.comap_contract_iff known eval pre t post h

end SSA.NativeRunContracts

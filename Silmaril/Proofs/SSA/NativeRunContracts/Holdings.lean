module

public import Silmaril.SSA.NativeRunContracts.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Thms

/-! Local change of holdings for Neel Krishnaswami’s safety interface. -/

public section

namespace SSA.NativeRunContracts.Proofs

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

theorem knownImage_of_sect (σ : R.Sect f K) : KnownImage R f K s p := by
  intro D _ ρ _
  refine ⟨fun h => ⟨σ.g ρ, σ.gkn h, σ.fg ρ⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact σ.kn hy

theorem comap_validAt_iff (h : KnownImage R f K s p) :
    (R.comap f K).ValidAt q s c p ↔ R.ValidAt q s c p := by
  constructor
  · intro hc ρ hρ D hD hK
    obtain ⟨y, hy, rfl⟩ := (h D hD ρ hρ).1 hK
    exact hc y hρ D hD hy
  · intro hc y hy D hD hK
    exact hc (f y) hy D hD ((h D hD (f y) hy).2 ⟨y, hK, rfl⟩)

theorem knownImage_iff (q : PostL T l) (c : T.Tr (I.lab l)) :
    KnownImage R f K s p ↔
      ∀ test : Finset A → R.Rs → Prop,
        let R' := { R with safe := fun _ D _ ρ => test D ρ }
        (R'.comap f K).ValidAt q s c p ↔ R'.ValidAt q s c p := by
  constructor
  · intro h test
    exact comap_validAt_iff (R := { R with safe := fun _ D _ ρ => test D ρ }) h
  · intro h D hD ρ hp
    constructor
    · intro hK
      exact (h fun D' ρ' => ∃ y, K D' y ∧ f y = ρ').1
        (fun y _ _ _ hy => ⟨y, hy, rfl⟩) ρ hp D hD hK
    · rintro ⟨y, hy, rfl⟩
      exact (h R.Kn).2 (fun _ _ _ _ hz => hz) y hp D hD hy

theorem comap_contract_iff (known : G → Finset A) (eval : C → G → T.Tr (I.lab l))
    (pre : G → Set (Owned T)) (t : C) (post : G → PostL T l)
    (h : ∀ g, KnownImage R f K (known g) (pre g)) :
    Native.Valid (safety (R.comap f K) known eval) (Native.contract pre t post) ↔
      Native.Valid (safety R known eval) (Native.contract pre t post) := by
  rw [Native.contract_iff, Native.contract_iff]
  exact forall_congr' fun g => comap_validAt_iff (h g)

end SSA.NativeRunContracts.Proofs

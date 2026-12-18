module

public import Silmaril.SSA.NativeRunContracts.RA
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Thms

/-!
# Checks on Neel Krishnaswami's standard SSA model

The mixed label promises all three tags only on the right. Two safe jumps
to different exits separate the two supplied run equalities.
-/

public section

namespace SSA.NativeRunContracts.Regression

open Nom Designated Designated.Ref Designated.SC
open Designated.SC.Std (thr poolEqRuns specs_valid)
open scoped ProdAlg

noncomputable section

abbrev T := thr ℕ
abbrev F := Vff77e904.SC.Std.eff ℕ
abbrev J := Vff77e904.Ref.CJudg T F
abbrev U : SSA.Std.sigD16.LTy := .arr .unit
abbrev single (φ : Fx) : LTyR T.parts [] U := .arr .unit .emp φ
abbrev mixed : LTyR T.parts [] (.prod U U) := .prod (single .none) (single .one)
abbrev quiet : LTyR T.parts [] (.prod U U) := .prod (single .none) (single .none)
abbrev empty {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
    {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation A B W} (R : ThrModel I N) :
    Owned R := SepAlg.emp

abbrev hold := empty T

theorem inhabited :
    hold ∈ mixed.at .unit (.inl .unit) ∧ hold ∈ mixed.at .unit (.inr .unit) ∧
      ¬ (mixed.fx (.inl .unit)).has .ro ∧ (mixed.fx (.inr .unit)).has .ro :=
  ⟨rfl, rfl, id, trivial⟩

theorem fitting (D : Finset ℕ) :
    Pool.HasStart (Designated.SC.Std.model ℕ).sig (PUnit ⊕ PUnit) T.sem D hold.1 :=
  V54a6cc9d.SC.Pool.hasStart_emp _ _ _ D _

theorem ra_known (m : Mode) (D : Finset ℕ) (hD : supp hold.1 ⊆ D) :
    ∃ ρ : (ra (RAV.overT ℕ) T m).Rs,
      (ra (RAV.overT ℕ) T m).er ρ = hold ∧ (ra (RAV.overT ℕ) T m).Kn D ρ := by
  cases m
  · let σ := V63e9a0d7.Ref.raSectRuns (RAV.overT ℕ) T
    exact ⟨σ.g hold, σ.fg hold, σ.gkn hD⟩
  · let σ := V933cfb5a.Ref.raSectTotCl (RAV.overT ℕ) T
    exact ⟨σ.g hold, σ.fg hold, σ.gkn hD⟩

theorem sc_return (m : Mode) : (sc T m).Ret := by
  cases m
  · exact scRuns_ret
  · exact V5f8fd950.Ref.scTotCl_ret

def identityLabel (m : Mode) : J := .lab m mixed (.stoup (ξ := .nil)) mixed

theorem label_valid (m : Mode) : (validContract (sc T) (identityLabel m)).Valid := by
  apply (safety_effects_iff _ _).2
  exact ⟨labelSafety_iff.2 (Designated.Ref.SafeRel.ValidLab.stoup (sc_return m) mixed),
    V4b3f8f5b.SC.CEffLabR.stoup mixed⟩

def jump (m : Mode) : J :=
  .reg m (single .one) (.app (ξ := .nil) .stoup .unit) .emp F.one

theorem region_valid (m : Mode) : (validContract (sc T) (jump m)).Valid := by
  apply (safety_effects_iff _ _).2
  constructor
  · apply regionSafety_iff.2
    exact Designated.Ref.SafeRel.ValidReg.app
      (Designated.Ref.SafeRel.ValidLab.stoup (sc_return m) (single .one)) .unit
  · exact V4b3f8f5b.SC.CEffRegR.app (V4b3f8f5b.SC.CEffLabR.stoup (single .one)) .unit

theorem ra_jump (m : Mode) :
    (jump m).SemIn (V933cfb5a.Ref.raRunsTotClSafety (RAV.overT ℕ) specs_valid)
      (fun _ => poolEqRuns ℕ) :=
  (ra_semIn_iff (RAV.overT ℕ) specs_valid (fun _ => poolEqRuns ℕ) (jump m)).1 (region_valid m)

def lostTag (m : Mode) : J := .lab m quiet (.stoup (ξ := .nil)) mixed

theorem lostTag_safe (m : Mode) : (safeContract (sc T) (lostTag m)).Valid := by
  apply labelSafety_iff.2
  intro γ e ρ hρ D hD hK
  apply sc_return m (Finset.subset_union_right.trans hD) hK
  cases e <;> exact hρ

theorem lostTag_invalid (m : Mode) : ¬ (validContract (sc T) (lostTag m)).Valid := by
  intro h
  have he := ((safety_effects_iff _ _).1 h).2
  have hv := (he .ro .unit (.inr .unit) trivial hold rfl _
    Finset.subset_union_left Finset.subset_union_right).1
  obtain ⟨_, _, hf⟩ := Pool.ValidRuns.ret_mem Heap.w1 hv
  exact hf

def equalities : Bool → EqSemRuns T
  | false => EqSemRuns.ofValid T SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
  | true => poolEqRuns ℕ

abbrev left : CTm T [] .nil (.prod U U) (.lab U) := .fst .stoup
abbrev right : CTm T [] .nil (.prod U U) (.lab U) := .snd .stoup

def compareLabel (b : Bool) : J := .eqLab b quiet left right (single .none)

theorem sides (b : Bool) : (validContract (sc T) (compareLabel b)).Valid := by
  apply (valid_iff _).2
  have h := Designated.Ref.SafeRel.ValidLab.stoup (ξ := .nil) (sc_return .part) quiet
  exact ⟨⟨h.fst, h.snd⟩, trivial⟩

theorem coarse : (semContract (sc T) equalities (compareLabel false)).Valid := by
  apply (sem_iff _ _).2
  have h := ((valid_iff _).1 (sides false)).1
  intro γ e a ha D hD hK
  exact ⟨Pool.ValidRuns.names Heap.w1 (h.1 γ e a ha D hD hK),
    Pool.ValidRuns.names Heap.w1 (h.2 γ e a ha D hD hK)⟩

/-- A fitting return on the right satisfies a post requiring the right exit.
The run order would transfer this post to the left return. -/
theorem fine : ¬ (semContract (sc T) equalities (compareLabel true)).Valid := by
  intro h
  have he := (sem_iff _ _).1 h
  have hp := he .unit .unit hold rfl _ Finset.subset_union_left Finset.subset_union_right
  have hle := hp.2.2.1
  let y : (Designated.SC.Std.model ℕ).lab (.prod U U) := .inr .unit
  have hs : supp (𝔸 := ℕ) y ⊆ (supp (𝔸 := ℕ) PUnit.unit ∪ supp (𝔸 := ℕ) PUnit.unit) ∪ supp hold.1 := by
    rw [show supp (𝔸 := ℕ) y = supp (𝔸 := ℕ) PUnit.unit from supp_inr _]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hv := Pool.LeR.validRuns Heap.w1 (Post := fun _ => {z | z.1 = y})
    (fun _ _ _ _ _ _ hz => hz) hle
    (Pool.ValidRuns.ret (SSA.Ref.supports_ret_of hs) (fun _ _ => rfl))
  obtain ⟨_, _, bad⟩ := Pool.ValidRuns.ret_mem Heap.w1 hv
  exact Sum.inl_ne_inr bad

def compareRegion (b : Bool) : J :=
  .eqReg b quiet (.app left .unit) (.app right .unit) .emp

theorem region_label (b : Bool) :
    (semContract (sc T) equalities (compareRegion b)).Valid ↔
      (semContract (sc T) equalities (compareLabel b)).Valid := by
  rw [sem_iff, sem_iff]
  constructor
  · intro h γ e a ha D hs hp
    cases e
    exact h γ a ha D (Finset.subset_union_left.trans hs) hp
  · intro h γ a ha D hs hp
    cases γ
    exact h .unit .unit a ha D (Finset.union_subset hs hs) hp

/-- Changing only the flag changes semantics for both syntactic forms. -/
theorem region_flags :
    (semContract (sc T) equalities (compareRegion false)).Valid ∧
      ¬ (semContract (sc T) equalities (compareRegion true)).Valid :=
  ⟨(region_label false).2 coarse, fun h => fine ((region_label true).1 h)⟩

/-- Two holdings with identical erasure. The second fails the safety test. -/
@[expose] def guards (admit : Bool) : Designated.Ref.SafeRel T where
  Rs := Bool
  er _ := hold
  Kn _ b := b = false ∨ admit = true
  safe _ _ _ b := b = false

def keepFirst (_ : Unit) : Bool := false

theorem covered (s : Finset ℕ) :
    KnownImage (guards false) keepFirst (fun _ _ => True) s {hold} := by
  intro D _ b _
  constructor
  · rintro (rfl | h)
    · exact ⟨(), trivial, rfl⟩
    · cases h
  · rintro ⟨_, _, rfl⟩
    exact Or.inl rfl

theorem no_section (a : Bool) :
    ¬ Nonempty ((guards a).Sect keepFirst (fun _ _ => True)) := by
  rintro ⟨σ⟩
  cases σ.fg true

theorem reflected_without_section :
    (guards false).ValidAt (l := U) (fun _ => {hold}) ∅ (Tree.ret .unit) {hold} :=
  (comap_validAt_iff (covered ∅)).1 (fun _ _ _ _ _ => rfl)

/-- Covering every admitted erased part can still miss a known holding. -/
theorem missed :
    ((guards true).comap keepFirst (fun _ _ => True)).ValidAt
        (l := U) (fun _ => {hold}) ∅ (Tree.ret .unit) {hold} ∧
      ¬ (guards true).ValidAt (l := U) (fun _ => {hold}) ∅ (Tree.ret .unit) {hold} := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  cases h true rfl ∅ (Finset.Subset.refl _) (Or.inr rfl)

end
end SSA.NativeRunContracts.Regression

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeReplyExample

/-! # Proofs: generator keys before and after a generic request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (R rtrg Δa Γp shp shu Δa_atomic)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-! ## The repeated key after the nested reply -/

/-- The key `g(a)` renamed along the pair reply's weakening is `g(a)` over
`y, z, a`. -/
theorem ga_weaken_proof : ga.rename (shp.weaken Δa) = ga' := rfl

theorem var_ne : (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 0 () rfl) ≠ Free.var 2 () rfl := by
  intro h
  injection h with hi
  exact absurd (congrArg Fin.val hi) (by decide)

/-- `g(y)` is a different symbolic key from `g(a)`. -/
theorem gy_ne : gy ≠ ga' := by
  intro h
  simp only [Free.app.injEq] at h
  have hv := eq_of_heq h.2.2
  injection hv with hi
  exact absurd (congrArg Fin.val hi) (by decide)

/-- **The repeated `g(a)` after the nested reply shares the outer answer**,
derivably (pruning through the request's built body); the distinct key `g(y)`
stays. -/
theorem dup_equiv_proof (l m : Lv) : Equiv TEff.pure Γ₀ Δa (tDup l m).term (tOne l m).term N := by
  have h := KTree.test_prune ga (reqR l (.test ga' (.test gy (sZ m) retY) retY)) retA
  have hp : (reqR l (.test ga' (.test gy (sZ m) retY) retY)).prune ga true =
      reqR l (.test gy (sZ m) retY) := by
    simp only [KTree.prune]
    congr 1
    funext σ
    match σ with
    | .inl (.pair (.atom ()) (.atom ())) =>
      change KTree.prune ga' true (.test ga' (.test gy (sZ m) retY) retY) = .test gy (sZ m) retY
      simp only [KTree.prune, ite_true]
      rw [ite_eq_right gy_ne]
    | .inr .unit => rfl
  have hq : (retA : KT Δa).prune ga false = retA := rfl
  rw [hp, hq] at h
  exact h

/-! ## A distinct reply key is not identified -/

theorem retY_run (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    trun δ (retY : KT Γp).termDer ρ = pure (cast rfl (ρ 0)) :=
  PreTestProofs.trun_var δ 0 rfl ρ

/-- A pure leaf is never a request leaf. -/
theorem retY_not_sZ (δ : Code Sig → Bool) (m : Lv) (ρ : BoundEnv (CVal Unit Sig) Γp) :
    ¬ Tagged.outcomes (trun δ (retY : KT Γp).termDer ρ) ⊆
      Tagged.outcomes (trun δ (sZ m).termDer ρ) := fun h => by
  have hm := h (show (Except.ok (cast rfl (ρ 0)), (1 : FreeMonoid (CEvent Unit Sig))) ∈
    Tagged.outcomes (trun δ (retY : KT Γp).termDer ρ) by rw [retY_run]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  change _ ∈ Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim false m : Sig))
    (Free.var (Φ := Sig) (pe := false) (Δ := Γp) 1 () rfl).derivation) (varDerivation 0 rfl)) ρ) at hm
  rw [PreTestProofs.trun_requestF] at hm
  exact PreTestProofs.ok_not_req (G := Unit) (gsrc := fun _ => N)
    (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
    (trg := rtrg) (a₀ := ()) hm

/-- **A changed reachable branch is rejected**: after the reply, testing the
fresh key `g(y)` is not testing `g(a)`. The test model answers `inl` exactly at
the code `g(input 0)` of `g(a)`; at the canonical fresh reply, `g(y)` has the
code `g(input 2)`, kept apart by the fresh atom. -/
theorem one_swap_not_proof (l l' m m' : Lv) : ¬ Ref (tOne l m).term (tSwap l' m').term N := fun h => by
  let δ : Code Sig → Bool := fun c => match c with
    | .app _ (.input 0) => true
    | _ => false
  let ρ := codeEnv (Φ := Sig) Δa_atomic
  have hs := trun_le_of_refinement δ (tOne l m).termDer (tSwap l' m').termDer h ρ
  rw [KTree.trun_test, KTree.trun_test] at hs
  have hδ : δ (ga.eval ρ) = true := rfl
  rw [hδ] at hs
  simp only [ite_true] at hs
  have hc := PreTestProofs.cancel_reqK δ true l l' va _ _ ρ 1 hs shp
  change Tagged.outcomes (trun δ (KTree.test gy (sZ m) retY).termDer _) ⊆
    Tagged.outcomes (trun δ (KTree.test ga' (sZ m') retY).termDer _) at hc
  rw [KTree.trun_test, KTree.trun_test] at hc
  have h1 : δ (gy.eval (MixedProofs.Shape.cfreshEnv shp ρ 1)) = false := rfl
  have h2 : δ (ga'.eval (MixedProofs.Shape.cfreshEnv shp ρ 1)) = true := rfl
  rw [h1, h2] at hc
  simp only [ite_true, Bool.false_eq_true, ite_false] at hc
  exact retY_not_sZ δ m' _ hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

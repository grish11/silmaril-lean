module

public import Silmaril.SSA.AddressSimulation.Transport.Thms
import Silmaril.Proofs.SSA.AddressSimulation.Insert
import Silmaril.Proofs.SSA.AddressSimulation.Factor

/-! Example of M9 in Neel Krishnaswami's calculus without a
decreasing variant. The original body jumps straight back. -/

public section

namespace SSA.AddressSimulation.Proofs

open Ref BaseStructure ResourceLaws Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab k)}

/-- The original round has a recursive exit on every input. -/
theorem silent_bottom (s : RTm (model N) Γ l (.lab k)) (γ : (model N).env Γ) (x : (model N).ty A) :
    (RTm.fix (M := .arr A) s (.snd .stoup)).den γ x = ⊥ := by
  let c : (model N).ty A → (model N).T ((model N).lab k ⊕ (model N).ty A) :=
    fun y => Tree.ret (.inr y)
  have e : Tree.dagger c x = ⊥ := by
    apply le_antisymm _ bot_le
    exact Tree.dagger_le c (φ := fun _ => ⊥) (fun _ => by simp [Tree.dagF, c, Tree.ret_bind]) x
  change (Tree.dagger c x).bind (s.den γ) = ⊥
  rw [e, Tree.bot_bind]

/-- Idempotence supplies the round equation, even when the argument is
a location. The square is entirely syntactic. -/
theorem silent_square (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (K : LTyR (model N) Γ k) :
    Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) (.snd .stoup)) (hv (ptAny a) (onBack (ptAny a) (.snd .stoup))) (inv P (ptAny a))) := by
  let M := inv P (ptAny a)
  let g := heapSubst N
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
    fun γ => ptAnyF_determinate ((model N).val a γ)
  have d : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (.prod K M) .stoup (.prod K M)) := .stoup (by decide)
  have y := On.snd (by decide) d
  have z := reset_insert g hq y
  have b := On.snd (by decide) (On.pair (by decide) (On.fst (by decide) d) z)
  have e := Der.andBeta2 (toDer b) (toDer z)
  have h := hv_cong g hq (toDer b) (toDer z) (toDer (reset_insert g hq b)) (toDer (reset_insert g hq z)) e
  have j := toDer (call (P := P.star (ptAny a)) g y)
  have j' := toDer (call (P := P.star (ptAny a)) g z)
  have β := contract_of_type j' (havoc_typed g hq j)
  have idem := Der.congLam (φ := Fx.none) ((havoc_cong g hq β).transReg (havoc_idem g hq j))
  exact e.transLab (idem.symmLab.transLab h.symmLab)

/-- Derive the loop equation for a silent back edge. This body
has no entry reset and admits no decreasing variant on live inputs. -/
theorem silent_cell (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K)) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s (.snd .stoup)) (hv (ptAny a) (.fix s (.snd .stoup))) (inv P (ptAny a))) := by
  exact fix_scoped_cell a hA hs (.snd .stoup) (silent_square a P K)

/-- The address can also be passed as the loop argument. -/
theorem silent_address (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (hs : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K)) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s (.snd .stoup)) (hv (ptAny a) (.fix s (.snd .stoup))) (inv P (ptAny a))) := by
  exact fix_address a hs (.snd (by decide) (.stoup (by decide))) (silent_square a P K)

end SSA.AddressSimulation.Proofs

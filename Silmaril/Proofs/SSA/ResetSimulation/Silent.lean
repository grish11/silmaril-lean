module

public import Silmaril.SSA.ResetSimulation.Cut.Thms

/-! Example of M9 in Neel Krishnaswami's calculus without a
decreasing variant. The original body jumps straight back. -/

public section

namespace SSA.ResetSimulation.Proofs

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

/-- Derive the loop equation for a silent back edge. This body
has no entry reset and admits no decreasing variant on live inputs. -/
theorem silent_cell (a : Tm sig .pure (A :: Γ) (.base .loc)) (P : Assn (model N) (A :: Γ))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K)) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s (.snd .stoup)) (hv (ptAny a) (.fix s (.snd .stoup))) (inv P (ptAny a))) := by
  let M := inv P (ptAny a)
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
    fun γ => ptAnyF_determinate ((model N).val a γ)
  have d : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part (.prod K M) .stoup (.prod K M)) := .stoup
  have z := hv_of_typed (heapSubst N) hq hA d.snd
  have b := (Der.pair d.fst z).snd
  have e := Der.andBeta2 b z
  have h := hv_cong (heapSubst N) hq b z
    (hv_of_typed (heapSubst N) hq hA b) (hv_of_typed (heapSubst N) hq hA z) e
  exact fix_scoped_cell a hA hs (.snd .stoup)
    (e.transLab ((hv_idempotent (heapSubst N) hq hA d.snd).symmLab.transLab h.symmLab))

end SSA.ResetSimulation.Proofs

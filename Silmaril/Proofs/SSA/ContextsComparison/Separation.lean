module

public import Silmaril.Proofs.SSA.ContextsComparison.Choice
public import Silmaril.Proofs.SSA.ContextsComparison.Replay

/-!
# Failure of representation at one fixed entry

Interpolate between two syntactic terms by a valid token-sensitive filling.
Replaying the same path on the two possible heaps would make a silent
infinite loop return.
-/

public section

namespace SSA.ContextsComparison.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

abbrev ty := regTy (L Δ) pre
abbrev first : Fill := regFill finish
abbrev last : Fill := regFill repeatForever
private def middle : Fill := fun i z => if z.2 = Obs.none then first i z else last i z

private theorem firstHas : Pool.Fill.Has (model ℤ).Mt T.sem ty ∅ first :=
  ⟨regFill_supports _, fun _ _ _ _ _ _ _ _ => Machine.safeD_ret
    (fun π _ => Tree.smul_ret π ()) ⟨∅, trivial⟩⟩

private theorem middleHas : Pool.Fill.Has (model ℤ).Mt T.sem ty ∅ middle := by
  constructor
  · intro i π hp z
    change π • (if z.2 = Obs.none then first i z else last i z) =
      if z.2 = Obs.none then first i (π • z) else last i (π • z)
    split
    · exact firstHas.1 i π hp z
    · exact regFill_supports repeatForever i π hp z
  · intro i z D p hD hz hp hm
    unfold middle
    split
    · exact firstHas.2 i z D p hD hz hp hm
    · change (model ℤ).Mt.SafeD _ _ _ _ (repeatForever.den _) _
      rw [den_repeat]
      exact Machine.safeD_bot _ _ _ _

private abbrev Test (n : ℕ) (c : T.Tr Unit) :=
  Path (R := (thrSigF ℤ T.Fml (model ℤ).sig).R) act () emp (part n) 1 emp c (part n) ()

/-- The tree sees the response, not the resulting heap. -/
private theorem one {Act W X : Type} {R : Act → Type} {a : Act} {b : R a}
    {s t : W} {c : Tree R X} {x : X} (h : Path a b s t 1 s c t x) :
    ∃ κ, c = Tree.node a κ ∧ κ b = Tree.ret x := by
  cases h with
  | node h => exact ⟨_, rfl, h.of_zero⟩

theorem no_representation {D : Finset ℤ} {Φ : Fill → T.Tr Unit}
    {Q : Finset ℤ → Set (Unit × Part ℤ (Heap ℤ) T.Fml)} {Sp : Finset ℤ → Set (Part ℤ (Heap ℤ) T.Fml)}
    (hc : Pool.Holed (model ℤ).Mt T.sem ty Φ Q Sp D emp)
    (hf : Φ first = (context.plug finish).den arg) :
    Φ last ≠ (context.plug repeatForever).den arg := by
  intro hl
  have h₀ : Test 0 (Φ first) := by
    rw [hf, den]
    exact .node (.ret _ _)
  have hm₀ : Test 0 (Φ middle) := by
    refine replay (s := emp) (t := part 0) (step 0 (.inl rfl)) rfl firstHas ?_ hc (.inl rfl) h₀
    intro u hu i z x y hj hx
    obtain ⟨_, ho⟩ | ⟨bad, _⟩ := token hu hj hx
    · simp only [middle, ho, ↓reduceIte]
    · cases bad
  have hm₁ : Test 1 (Φ middle) := by
    obtain ⟨κ, he, hr⟩ := one hm₀
    rw [he]
    exact .node (hr.symm ▸ .ret _ _)
  have h₁ : Test 1 (Φ last) := by
    refine replay (s := emp) (t := part 1) (step 1 (.inr rfl)) rfl middleHas ?_ hc (.inl rfl) hm₁
    intro u hu i z x y hj hx
    obtain ⟨bad, _⟩ | ⟨_, ho⟩ := token hu hj hx
    · cases bad
    · simp [middle, ho]
  obtain ⟨κ, he, hr⟩ := one h₁
  rw [hl, den] at he
  have e := (congrFun (Tree.node_inj he) ()).trans hr
  exact Tree.bot_ne_ret _ ((den_repeat _).symm.trans e)

end

end SSA.ContextsComparison.Proofs

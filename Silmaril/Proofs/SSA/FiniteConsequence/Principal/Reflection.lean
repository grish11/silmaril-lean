module

public import Silmaril.SSA.FiniteConsequence.Principal.Observation
public import Silmaril.SSA.CalculusInstitution.InlineThms
import Silmaril.Proofs.SSA.FiniteConsequence.Principal.Evaluation

/-! # Reflect computation equality on a sufficiently large principal bound -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence.Principal

open Filter _root_.SSA Silmaril.SSA.CalculusInstitution Freyd.KleisliImage
open Silmaril.SSA.FiniteConsequence Principal

universe u
variable {S : Sig} (I : Interp S ideals.{u}) {Γ : Ctx S} {A : S.Ty} {ε : Eff}

theorem distinguish (a b : Tm S ε Γ A) (h : I.interp a ≠ I.interp b) :
    ∀ᶠ s : Bounds I in atTop, (approx I s).interp a ≠ (approx I s).interp b := by
  obtain ⟨F, f, e⟩ := evaluate I a
  obtain ⟨G, g, k⟩ := evaluate I b
  have transport (s) (p : (approx I s).interp a = (approx I s).interp b) : F s = G s :=
    (eq_iff_of_heq (e s) (k s)).mpr (congrArg Subtype.val p)
  by_cases hr : (Arrow.ret (I.interp a)) = (Arrow.ret (I.interp b))
  · have hn : ¬ ∀ X, Arrow.small (I.interp a) X ↔ Arrow.small (I.interp b) X :=
      fun hs => h (Arrow.ext hr hs)
    obtain ⟨X, hx⟩ := not_forall.mp hn
    refine ((f.sets X).and (g.sets X)).mono fun s hs p => hx ?_
    rw [← hs.1, ← hs.2, transport s p]
  · exact .of_forall fun s p => hr ((f.returns s).symm.trans
      ((congrArg Arrow.ret (transport s p)).trans (g.returns s)))

theorem eventually_refutes (p : Sentence (direct ε) S)
    (h : ¬ (((Freyd.iter ε).categoricalIsos (Type u)).room S).Sat ⟨ideals, I⟩ p) :
    ∀ᶠ s : Bounds I in atTop,
      ¬ (((Freyd.iter ε).monadicIsos (Type u)).room S).Sat (realizeAt I s) p := by
  let a := p.equation.lhs
  let b := p.equation.rhs
  have fail := mt (eq_iff_of_heq (SigMap.interp_tm p.link I a) (SigMap.interp_tm p.link I b)).mpr h
  refine (distinguish I _ _ fail).mono fun s hs t => hs ?_
  let J := approx I s
  exact (eq_iff_of_heq (SigMap.interp_tm p.link J a) (SigMap.interp_tm p.link J b)).mp
    ((sat_realize (iter_invariant (Type u) ε) ⟨model, J⟩ representation p).mp t)

end Silmaril.Proofs.SSA.FiniteConsequence.Principal

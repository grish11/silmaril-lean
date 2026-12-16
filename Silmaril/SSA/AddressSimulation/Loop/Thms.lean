module

public import Silmaril.SSA.AddressSimulation.Factor.Thms

import Silmaril.Proofs.SSA.AddressSimulation.Loop

/-! New M9 derivation for Neel Krishnaswami's λ_lab using deterministic
removal as a simulator. Neither loop has to be deterministic. -/

public section

namespace SSA.AddressSimulation

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

variable (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq hA absorb in
/-- Transfer the original reset premise to the equation with a
removal on the back edge. This uses two contracted typings of t. -/
theorem remove_back
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hr : Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab (.prod K (rest P)) (t.ssubst (back Q)) (hv Q (t.ssubst (back Q))) (inv P Q)) :=
  Proofs.remove_back g hq hA absorb ht hb hr eq

include g hq hA absorb in
/-- Derive M9 using the remainder as the second loop invariant.
Only the exhale simulator needs a deterministic effect. -/
theorem fix_remove (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hr : Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_remove g hq hA absorb det hs ht hb hr eq

end SSA.AddressSimulation

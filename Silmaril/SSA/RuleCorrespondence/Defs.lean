module

public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms

/-!
# Exit predicates and name availability

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §6.6(d).
See `NOTICES/KrishnaswamiSSA`. The implementation of the test
continuation is new. It uses an ordinary base ghost, so no fault action
needs to be added to the signature.
-/

@[expose] public section

namespace SSA.RuleCorrespondence

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Return an exit carrying the predicate. Otherwise exhale an impossible resource. -/
noncomputable def probe (I : Model 𝔸 S W) {X : Type} (e : X → Fx) (p : Pred) (x : X) : I.T X :=
  open Classical in
  if (e x).has p then Tree.ret x
  else Tree.bind (I.exhale .unit ((Assn.bot : Assn I [.unit]).fam PUnit.unit))
    (fun _ => Tree.ret x)

/-- Alternative in Krishnaswami's `notes/lab-assertions-issues.md` §4.
Only a one-step comparison. The pinned machine uses `inhaleSet`.
The alternative exempts names in the entire state from restriction. -/
def stateInhale {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X W) (w : W) : Set (Res 𝔸 (X × W)) :=
  {o | ∃ x p u, p ∈ P.sat x ∧ SepAlg.Join w p u ∧
    o = Res.mk (supp (𝔸 := 𝔸) (x, p) \ (supp P ∪ supp w)) (x, u)}

end SSA.RuleCorrespondence

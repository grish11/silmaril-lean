module

public import Silmaril.SSA.AddressSimulation.Defs

/-! Apply the base substitution theorem to the recursive exits.
See Neel Krishnaswami's theory §§1.6 and 5.5. -/

public section

namespace SSA.AddressSimulation.Proofs

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include g in
private theorem fresh_wk {j : Judg I E} (h : On Sg E WithoutReplaceInv j) (C : S.Ty) :
    On Sg E WithoutReplaceInv (wk C j) := by
  exact weaken g (by decide) (fun _ => by decide)
    (fun h => h.1 rfl) h C

private theorem swap {P Q : Assn I Γ} : (P.star Q).Entails (Q.star P) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

include g in
theorem call {d : RTm I Γ l (.lab (.arr A))}
    (ht : On Sg E WithoutReplaceInv (.lab .part L d (rest P))) :
    On Sg E WithoutReplaceInv (.reg .part L.wk (.app d.wk (.var .z)) P E.inhale) := by
  have h : On Sg E WithoutReplaceInv (.lab .part (L.wk (A := A)) d.wk (rest P).wk) := fresh_wk g ht A
  refine On.conseq (by decide)
    (On.app (by decide) h (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, x⟩ w hp
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hp

include g in
private theorem remove_part {V U : Assn I Γ} (hp : Silmaril.SSA.FixIgnores.Precise U)
    {ε : E.E Γ} {r : RTm I Γ l .reg} (d : On Sg E WithoutReplaceInv (.reg .part L r V ε)) :
    On Sg E WithoutReplaceInv (.reg .part L (.exhale .unit U.wk r.wk) (V.star U) (E.seq E.exhale ε)) := by
  have h : On Sg E WithoutReplaceInv (.reg .part (L.wk (A := .unit)) r.wk V.wk (E.wk ε)) := fresh_wk g d .unit
  refine On.conseq (by decide) (On.exhale (F := V) (by decide)
    .unit hp (On.conseq (by decide) h (fun _ _ hx => hx.1))) swap

private theorem abstract {ε : E.E (A :: Γ)} {r : RTm I (A :: Γ) l .reg}
    (h : On Sg E WithoutReplaceInv (.reg .part L.wk r P ε)) :
    On Sg E WithoutReplaceInv (.lab .part L (.lam r) (rest P)) := by
  exact On.subLab (by decide) (On.lam (by decide) h)
    (.arr (fun _ _ h => h) (Fx.le_none _))

include g hq in
theorem remove_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (rest P))) :
    On Sg E WithoutReplaceInv (.lab .part L (remove Q u) (inv P Q)) := by
  exact abstract (remove_part g hq (call g d))

include g hq in
theorem reset_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    On Sg E WithoutReplaceInv (.lab .part L (hv Q u) (inv P Q)) := by
  have a := On.conseq (by decide) (call (P := P.star Q) g d) swap
  have b := fresh_wk g (fresh_wk g a .unit) .unit
  change On Sg E WithoutReplaceInv (.reg .part (((L.wk (A := A)).wk (A := .unit)).wk (A := .unit))
    (RTm.app u.wk (.var .z)).wk.wk (Q.wk.wk.star P.wk.wk) (E.wk (E.wk E.inhale))) at b
  have c := On.inhale (F := P.wk) (by decide) b
  rw [← wk_inhale_seq g] at c
  exact abstract (On.conseq (by decide) (On.exhale (F := P) (by decide)
    .unit hq (On.conseq (by decide) c (fun _ _ hx => hx.1))) swap)

include g in
theorem refill_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    On Sg E WithoutReplaceInv (.lab .part L (refill Q u) (rest P)) := by
  have a := On.conseq (by decide) (call (P := P.star Q) g d) swap
  have b := fresh_wk g a .unit
  exact abstract (On.inhale (by decide) b)

end General

end SSA.AddressSimulation.Proofs

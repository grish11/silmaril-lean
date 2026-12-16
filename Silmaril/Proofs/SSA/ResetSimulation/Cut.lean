module

public import Silmaril.SSA.ResetSimulation.Cell.Thms

/-! Apply the base substitution theorem to the recursive exits.
See Neel Krishnaswami's theory §§1.6 and 5.5. -/

public section

namespace SSA.ResetSimulation.Proofs

section General

open Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

include g in
private theorem fresh_wk {j : Judg I E} (h : On Sg E NoReplace j) (C : S.Ty) :
    On Sg E NoReplace (wk C j) := by
  exact weaken g (by unfold NoReplace; decide) (fun _ => by unfold NoReplace; decide)
    (fun h => h rfl) h C

private theorem swap {P Q : Assn I Γ} : (P.star Q).Entails (Q.star P) :=
  fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨q, p, hq, hp, join_comm j⟩

include g in
private theorem call {d : RTm I Γ l (.lab (.arr A))}
    (ht : On Sg E NoReplace (.lab .part L d (rest P))) :
    On Sg E NoReplace (.reg .part L.wk (.app d.wk (.var .z)) P E.inhale) := by
  have h : On Sg E NoReplace (.lab .part (L.wk (A := A)) d.wk (rest P).wk) := fresh_wk g ht A
  refine On.conseq (by unfold NoReplace; decide)
    (On.app (by unfold NoReplace; decide) h (.var .z) ⟨E.not_inhale _, E.not_inhale _, E.not_inhale _⟩) ?_
  rintro ⟨γ, x⟩ w hp
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hp

include g in
private theorem remove {V U : Assn I Γ} (hp : Silmaril.SSA.FixIgnores.Precise U)
    {ε : E.E Γ} {r : RTm I Γ l .reg} (d : On Sg E NoReplace (.reg .part L r V ε)) :
    On Sg E NoReplace (.reg .part L (.exhale .unit U.wk r.wk) (V.star U) (E.seq E.exhale ε)) := by
  have h : On Sg E NoReplace (.reg .part (L.wk (A := .unit)) r.wk V.wk (E.wk ε)) := fresh_wk g d .unit
  refine On.conseq (by unfold NoReplace; decide) (On.exhale (F := V) (by unfold NoReplace; decide)
    .unit hp (On.conseq (by unfold NoReplace; decide) h (fun _ _ hx => hx.1))) swap

private theorem abstract {ε : E.E (A :: Γ)} {r : RTm I (A :: Γ) l .reg}
    (h : On Sg E NoReplace (.reg .part L.wk r P ε)) :
    On Sg E NoReplace (.lab .part L (.lam r) (rest P)) := by
  exact On.subLab (by unfold NoReplace; decide) (On.lam (by unfold NoReplace; decide) h)
    (.arr (fun _ _ h => h) (Fx.le_none _))

include g hq in
theorem erase_insert (d : On Sg E NoReplace (.lab .part L u (rest P))) :
    On Sg E NoReplace (.lab .part L (erase Q u) (inv P Q)) := by
  exact abstract (remove g hq (call g d))

include g hq in
theorem reset_insert (d : On Sg E NoReplace (.lab .part L u (inv P Q))) :
    On Sg E NoReplace (.lab .part L (hv Q u) (inv P Q)) := by
  have a := On.conseq (by unfold NoReplace; decide) (call (P := P.star Q) g d) swap
  have b := fresh_wk g (fresh_wk g a .unit) .unit
  change On Sg E NoReplace (.reg .part (((L.wk (A := A)).wk (A := .unit)).wk (A := .unit))
    (RTm.app u.wk (.var .z)).wk.wk (Q.wk.wk.star P.wk.wk) (E.wk (E.wk E.inhale))) at b
  have c := On.inhale (F := P.wk) (by unfold NoReplace; decide) b
  rw [← wk_inhale_seq g] at c
  exact abstract (On.conseq (by unfold NoReplace; decide) (On.exhale (F := P) (by unfold NoReplace; decide)
    .unit hq (On.conseq (by unfold NoReplace; decide) c (fun _ _ hx => hx.1))) swap)

include g hq in
/-- Both back-edge typings follow from substitution on the active stoup.
The loop argument itself can contain names. -/
theorem back_types (f : FrameLaw E) (b : ThenLaws E) (rep : Represents E)
    {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (ht : Scoped Sg E True (.lab .part (.prod K (inv P Q)) t (inv P Q))) :
    Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)) ∧
    Der Sg E (.lab .part (.prod K (rest P)) (onReturn Q t) (inv P Q)) := by
  have st (M : LTyR I Γ (.arr A)) : On Sg E NoReplace (.lab .part (.prod K M) .stoup (.prod K M)) :=
    On.stoup (by unfold NoReplace; decide)
  have ret (M : LTyR I Γ (.arr A)) := On.snd (by unfold NoReplace; decide) (st M)
  have back (M : LTyR I Γ (.arr A)) {v : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
      (d : On Sg E NoReplace (.lab .part (.prod K M) v (inv P Q))) :=
    On.pair (by unfold NoReplace; decide) (On.fst (by unfold NoReplace; decide) (st M)) d
  exact ⟨ssubst_lab g f b rep ht (fun h => h) (back _ (reset_insert g hq (ret _))),
    ssubst_lab g f b rep ht (fun h => h) (back _ (erase_insert g hq (ret _)))⟩

end General

section Heap

open Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

include hA in
/-- M9 for a single mutable cell and a name-free loop argument. The
scoped typing of the original body supplies both back-edge typings. -/
theorem fix_scoped_cell
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Scoped (baseSpecs N) (HeapTypicality.effects N) True
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) := by
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
    fun γ => ptAnyF_determinate ((model N).val a γ)
  obtain ⟨hb, hr⟩ := back_types (heapSubst N) hq (heap_frame N) (heap_then N) (heap_represents N) ht
  exact fix_cell a hA hs (scoped_der ht) hb hr eq

end Heap

end SSA.ResetSimulation.Proofs

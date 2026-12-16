module

public import Silmaril.SSA.AddressSimulation.Cell.Thms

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

include g hq in
/-- Both back-edge typings follow from substitution on the active stoup.
The loop argument itself can contain names. -/
theorem back_types (f : FrameLaw E) (b : ThenLaws E) (rep : Represents E)
    {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (ht : Scoped Sg E True (.lab .part (.prod K (inv P Q)) t (inv P Q))) :
    Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)) ∧
    Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)) := by
  have st (M : LTyR I Γ (.arr A)) : On Sg E WithoutReplaceInv (.lab .part (.prod K M) .stoup (.prod K M)) :=
    On.stoup (by decide)
  have ret (M : LTyR I Γ (.arr A)) := On.snd (by decide) (st M)
  have back (M : LTyR I Γ (.arr A)) {v : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
      (d : On Sg E WithoutReplaceInv (.lab .part (.prod K M) v (inv P Q))) :=
    mono (On.pair (by decide) (On.fst (by decide) (st M)) d) (R' := NoReplace) (fun _ hc => hc.1)
  exact ⟨ssubst_lab g f b rep ht (fun h => h) (back _ (reset_insert g hq (ret _))),
    ssubst_lab g f b rep ht (fun h => h) (back _ (remove_insert g hq (ret _)))⟩

end General

section Heap

open ResetSimulation Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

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
    ResetSimulation.Cell.cell_precise a
  obtain ⟨hb, hr⟩ := back_types (heapSubst N) hq (heap_frame N) (heap_then N) (heap_represents N) ht
  exact fix_cell a hA hs (scoped_der ht) hb hr eq

end Heap

end SSA.AddressSimulation.Proofs

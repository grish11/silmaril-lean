module

public import Silmaril.SSA.AddressSimulation.Cut.Thms
import Silmaril.Proofs.SSA.AddressSimulation.Insert
import Silmaril.Proofs.SSA.AddressSimulation.Factor
import Silmaril.Proofs.SSA.AddressSimulation.Loop

/-! Derive M9 for arguments carrying names. Keep a stoup let in the
simulated body, so its typing can still cross binders after substitution.
New proofs on Neel Krishnaswami's pinned base calculus. -/

public section

namespace SSA.AddressSimulation.Proofs

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

include g hq in
private theorem factor_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    Der Sg E (.eqLab L (remove Q (refill Q u)) (hv Q u) (inv P Q)) := by
  have j := toDer (call g (refill_insert g d))
  have swap : (Q.star P).Entails (P.star Q) :=
    fun _ _ ⟨p, q, hp, hq, e⟩ => ⟨q, p, hq, hp, SepAlg.join_comm e⟩
  have z := (toDer (call (P := P.star Q) g d)).conseq swap
  have h : Der Sg E (.reg .part L.wk (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)
      P (E.seq E.inhale E.inhale)) := Der.inhale (weaken_nameFree g z .unit Std.supp_punit)
  exact factor_of_beta g hq (contract_of_type j h)

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq in
/-- Derive M9 allowing arbitrary argument support. Only the two
original typings must avoid replacement and read-only inversion. -/
theorem fix_transport (f : FrameLaw E) (b : ThenLaws E) (rep : Represents E)
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : On Sg E WithoutReplaceInv (.lab .part L s K))
    (ht : On Sg E WithoutReplaceInv (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  -- The cut theorem concludes in Der. Compute the reset cuts separately,
  -- without assuming unrestricted weakening of either contracted typing.
  have noInv : ¬ WithoutReplaceInv .roInv := fun h => h.2 rfl
  obtain ⟨hb, hr⟩ := back_types g hq f b rep (on_scoped noInv ht)
  have ht' := reset_insert g hq ht
  obtain ⟨hb', hr'⟩ := back_types g hq f b rep (on_scoped noInv ht')
  rw [onBack, hv_cut] at hb'
  rw [hv_cut] at hr'
  have tx := transfer g hq absorb (toDer ht) hb hr (toDer ht') hb' hr' eq
  -- Keep the back edge uncontracted in the simulated loop. The resulting
  -- derivation still admits weakening by arbitrary variables.
  have st : On Sg E WithoutReplaceInv (.lab .part (.prod K (rest P)) .stoup (.prod K (rest P))) :=
    .stoup (by decide)
  have back := On.pair (by decide) (On.fst (by decide) st) (remove_insert g hq (On.snd (by decide) st))
  have raw := On.sletLab (by decide) back ht
  have e := Der.stoupBetaLab (toDer raw) hr
  have changeBody := hv_cong g hq hr (toDer raw) hr' (toDer (reset_insert g hq raw)) e.symmLab
  have sq := tx.transLab (changeBody.transLab (factor_insert g hq raw).symmLab)
  have rd := refill_insert g raw
  have sim := ResetSimulation.simulator (P := P) (Sg := Sg) g hq
  have orig := On.fix (by decide) hs ht
  have aux := On.fix (by decide) hs rd
  have rhs := remove_insert g hq aux
  have result := Der.fixSim (φ := Fx.none) (φ' := Fx.none) (h := remove Q .stoup) (Or.inl det)
    ((toDer ht).narrowLab (SubD.set_one _)) ((toDer rd).narrowLab (SubD.set_one _))
    sim (toDer orig) (toDer rhs) sq
  have keep := toDer (reset_insert g hq rhs)
  have reset := hv_cong g hq (toDer orig) (toDer rhs) (toDer (reset_insert g hq orig)) keep result
  exact result.transLab ((absorption g hq absorb (toDer aux) (toDer rhs) keep).symmLab.transLab reset.symmLab)

end General

section Heap

open ResetSimulation Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

/-- M9 in the validated heap calculus, including an address given
by the loop argument. The equation premise allows all base rules. -/
theorem fix_address
    (hs : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K))
    (ht : On (baseSpecs N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) := by
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
    ResetSimulation.Cell.cell_precise a
  exact fix_transport (heapSubst N) hq (heap_frame N) (heap_then N) (heap_represents N)
    ⟨trivial, trivial⟩ (cell_absorbs a (heapSubst N)) hs ht eq

/-- The same result with only the two restricted free schemas,
including the requirement that their tails type under the empty table. -/
theorem fix_address_free
    (hs : On (Cell.signature N) (HeapTypicality.effects N) WithoutReplaceInv (.lab .part L s K))
    (ht : On (Cell.signature N) (HeapTypicality.effects N) WithoutReplaceInv
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (eq : Der (Cell.signature N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) := by
  have hq : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
    ResetSimulation.Cell.cell_precise a
  exact fix_transport (heapSubst N) hq (heap_frame N) (heap_then N) (heap_represents N)
    ⟨trivial, trivial⟩ (free_absorbs a) hs ht eq

end Heap

end SSA.AddressSimulation.Proofs

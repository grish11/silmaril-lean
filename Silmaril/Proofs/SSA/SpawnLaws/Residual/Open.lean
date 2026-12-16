module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Actions
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Drain
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Bounds

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

theorem all_local {t : STm I Γ l} (n : LocalThreads t) (γ : I.env Γ) :
    Acts (LocalChoice I) (Sched.close (t.den γ)) := by
  induction t with
  | lift =>
    rw [STm.den, Sched.close_lift]
    exact local_of_noInhale n.1 n.2 γ
  | spawn a b ha hb =>
    rw [close_spawn_terms]
    exact (Acts.inter I.sch (Or.inr rfl) (ha n.1 γ) (hb n.2 γ)).bind fun _ => Acts.ret _ _
  | seq a b ha hb =>
    exact acts_seq I.sch (.inr rfl) (ha n.1 γ) (fun x => hb n.2 (γ, x))
  | par a b k ha hb hk =>
    exact acts_seq I.sch (.inr rfl) (acts_join I.sch (.inr rfl) (ha n.1 γ) (hb n.2.1 γ))
      (fun p => hk n.2.2 ((γ, p.1), p.2))
  | case v a b ha hb =>
    simp only [STm.den]
    cases I.val v γ with
    | inl x => exact ha n.1 (γ, x)
    | inr y => exact hb n.2 (γ, y)
  | iter v a ha =>
    refine acts_iter I.sch (.inr rfl) (fun x => ha n (γ, x)) _ ?_
    rw [fs_ret_val]
    exact Acts.ret _ _

variable {X : Type} [Nominal 𝔸 X] {c : I.T (X × I.Th)} {Q : Set (X × W)} {v : W} {D : Finset 𝔸}

theorem safe_residual (hE : I.mach.Equivariant)
    (loc : ∀ π : FinPerm 𝔸, Acts (LocalChoice I) (Sched.close (π • c)))
    (h : I.M.Safe {emp} D c v (spawnPost I.M {emp} fun _ => Q)) :
    I.M.Safe {emp} D c v (fun _ => residualPost I Q) := by
  let J := fun D c v => I.M.Safe {emp} D c v (spawnPost I.M {emp} fun _ => Q) ∧
    ∀ π : FinPerm 𝔸, Bounds (LocalChoice I) (fun p => Acts (LocalChoice I) p.2.1) (π • c)
  refine ⟨J, ⟨h, fun π => bounds_close.mp (loc π)⟩, ?_⟩
  rintro D c v ⟨s, b⟩
  obtain ⟨sp, ret, step⟩ := s.unfold
  refine ⟨sp, fun x e => ?_, fun a u f w ha j j' => ?_⟩
  · obtain ⟨k, r, split, q, safe⟩ := ret x e
    refine ⟨k, r, split, q, drains_iff.mpr ?_, fun π => ?_⟩
    · refine Safe.triple₀ (Machine.withGhost_equivariant hE) empty_support ?_
      rintro _ rfl
      exact ⟨D, safe⟩
    · have l := b π
      rw [e, Tree.smul_ret] at l
      have hx := bounds_leaf l
      exact hx
  · obtain ⟨nf, next⟩ := step _ _ _ _ ha j j'
    refine ⟨nf, fun B N c' w' run dis => ?_⟩
    obtain ⟨_, _, _, ha', j₁, j₂, safe⟩ := next B N c' w' run dis
    refine ⟨_, _, _, ha', j₁, j₂, safe, fun π => ?_⟩
    obtain ⟨a, κ, _, y, e, _, _, _, _, _, rfl, _⟩ := run
    have l := b π
    rw [e, Tree.smul_node] at l
    simpa only [inv_smul_smul] using (bounds_node l).2 (π • y : I.sig.Ret a.kind)

theorem open_thread (hE : I.mach.Equivariant) {t : STm I Γ l} {P : Assn I Γ} {L : LTyR I Γ l}
    (n : LocalThreads t) (v : ValidS L t P) (γ : I.env Γ) :
    I.M.Thread I.TAct (t.den γ) (P.sat γ) (residualPost I (L.post γ)) := by
  have sp := residual_support hE (L.supports_post γ)
  refine ⟨(bounds_acts (bounds_close.mp (all_local n γ))).mono (fun _ h => h.imp_left GAct.loc),
    Safe.triple₀ (Machine.withGhost_equivariant hE) sp ?_, ⟨_, t.supports_den γ⟩, ⟨_, sp⟩⟩
  intro v' hv
  refine ⟨_, safe_residual hE ?_ (v γ v' hv _ Finset.Subset.rfl)⟩
  intro π
  rw [STm.den_smul]
  exact all_local n _

end Silmaril.SSA.SpawnLaws.Proofs

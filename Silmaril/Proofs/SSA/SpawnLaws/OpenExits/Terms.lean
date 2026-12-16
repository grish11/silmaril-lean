module

public import Silmaril.SSA.SpawnLaws.OpenExits.Defs
import Silmaril.Proofs.SSA.SpawnLaws.OpenExits.Criterion

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

attribute [local instance] Machine.instNominalPUnit

variable {s : STm I Γ l} {P : Assn I Γ}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (progress : Progress I)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx in
theorem serial_open_iff (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) (γ : I.env Γ) :
    I.M.Agree (s.den γ) (Sched.lift 𝔸 ((serialS s).den γ)) (P.sat γ) ↔
      FinishedExits I.M (s.den γ) (P.sat γ) := by
  have v := d.sound hE hI hW hW2 hSg hAx
  have t := open_thread hE n v γ
  have a := serial_spawn hE hI hW progress hW2 hSg hAx d n γ
  have eq := open_iff (withGhost_equivariant hE) (withGhost_noInvent hI hW)
    t.sup ⟨_, (serialS s).supports_den γ⟩ t.triple
  exact ⟨fun h => (eq.mp h).2, fun f => eq.mpr ⟨a, f⟩⟩

include hE in
theorem finished_of_effect (z : maySpawn s = false) (γ : I.env Γ) :
    FinishedExits I.M (s.den γ) (P.sat γ) := by
  rw [collapse_eq s z γ]
  exact lift_finished (withGhost_equivariant hE) ⟨_, (collapse s).supports_den γ⟩

private theorem idle :
    DerS Sg 𝓔 (.arr .unit .emp Fx.one) (.lift (.exit .unit) : STm I Γ _) .emp := by
  apply DerS.lift (m := .part) (ε := 𝓔.one)
  · exact Der.app Der.stoup .unit (Fx.one_le _)
  · exact fun _ => Acts.ret _ _

theorem escape_typed : DerS Sg 𝓔 (.arr .unit .emp Fx.one) (escapeLoop I Γ) .emp :=
  DerS.conseq (DerS.spawn (forever_typed _ idle) idle) fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩

theorem escape_local : LocalThreads (escapeLoop I Γ) := by
  have ret : ∀ (Δ : Ctx S), LocalThreads (.lift (.exit .unit) : STm I Δ (.arr .unit)) :=
    fun _ => ⟨trivial, fun _ => Acts.ret _ _⟩
  exact ⟨⟨ret _, trivial, fun _ => Acts.ret _ _⟩, ret _⟩

variable (γ : I.env Γ)

theorem escape_open : (escapeLoop I Γ).den γ =
    Tree.ret (PUnit.unit, Tree.fs 𝔸 (⊥ : I.T PUnit)) := by
  simp only [escapeLoop, STm.den, RTm.den, Model.val]
  let b : STm I (.unit :: Γ) (.arr .unit) := .lift (.exit .unit)
  exact (I.sch.seqS_ret_lift _).trans (congrArg (Sched.spawnR 𝔸) (forever_bot b γ))

private theorem fs_bottom : (Tree.fs 𝔸 (⊥ : I.T PUnit)).1 = ⊥ :=
  Tree.fs_val (s := ∅) fun π _ => Tree.smul_bot π

theorem escape_closed : Sched.close ((escapeLoop I Γ).den γ) = ⊥ := by
  rw [escape_open, Sched.close, Tree.ret_bind, fs_bottom, Tree.bot_bind]

theorem escape_not_finished : ¬ FinishedExits I.M ((escapeLoop I Γ).den γ) {emp} := by
  rw [escape_open]
  intro h
  have eq := h emp rfl emp emp (join_emp emp) ∅ _ emp (.ret _ _)
  exact Tree.bot_ne_ret _ (fs_bottom.symm.trans eq)

theorem escape_image : (serialS (escapeLoop I Γ)).den γ = ⊥ := by
  simp only [escapeLoop, spawnForever, serialS, serial, RTm.wk, RTm.ren, Tm.ren, RTm.den, Model.val,
    Tree.ret_bind, Tree.bind_ret]
  let body : Unit → I.T (Unit ⊕ Unit) := fun _ => Tree.ret (.inr ())
  have h : Tree.dagger body () = ⊥ := by
    by_contra n
    obtain ⟨q, _, no, _⟩ := Tree.dagger_ne_bot n
    exact no () rfl
  change ((Tree.dagger body ()).bind fun _ => Tree.ret ()) = ⊥
  rw [h, Tree.bot_bind]

theorem escape_out_ne (w : W) :
    I.M.out ((escapeLoop I Γ).den γ) w ≠
      I.M.out (Sched.lift 𝔸 ((serialS (escapeLoop I Γ)).den γ)) w := by
  rw [escape_open, escape_image, Sched.lift, Tree.bot_bind, Machine.out_ret, Machine.out_bot]
  exact fun eq => Option.some_ne_none _ (Set.singleton_injective (Option.some.inj eq))

theorem finished_spawn :
    ∃ s : STm I Γ (.arr .unit), maySpawn s = true ∧
      s.den γ = Sched.lift 𝔸 ((serialS s).den γ) := by
  let ret : STm I Γ (.arr .unit) := .lift (.exit .unit)
  refine ⟨.spawn ret ret, rfl, ?_⟩
  simp only [ret, STm.den, Sched.close_lift, RTm.den, Model.val, serialS, serial,
    RTm.wk, RTm.ren, Tm.ren, Tree.ret_bind]
  exact (I.sch.seqS_ret_lift _).trans (by rw [Sched.lift, Tree.ret_bind]; rfl)

end Silmaril.SSA.SpawnLaws.Proofs

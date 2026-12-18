module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryCore
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vcf4d4394.SC.Pool (Move.take_frame roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_scc_join_cell (π : FinPerm 𝔸) {ℓ : 𝔸} {cl : LCell Fml} {x y : Part 𝔸 W Fml}
    (h : Join x (cell W ℓ cl) y) : Join (π • x) (cell W (π ℓ) (π • cl)) (π • y) := by
  have := NomSepAlg.join_smul π h
  rwa [smul_cell] at this

theorem proof_scc_acquire {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {X' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] [Nominal 𝔸 X']
    (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {m : 𝔸}
    {q : Part 𝔸 W Fml} (hm : Move sem σ g (.node (.acquire m q)) σ' g')
    (σl : Cfg 𝔸 S W Fml X')
    (hl : ∀ R : Fml, σ.lk.val m = some (R, .free q) →
      σl.lk.val (π m) = some (π • R, .free (π • q))) :
    (∃ R : Fml, σ.lk.val m = some (R, .free q)) ∧
    ∃ (σl' : Cfg 𝔸 S W Fml X') (gl' : Part 𝔸 W Fml),
      Move sem σl (π • g) (.node (.acquire (π m) (π • q))) σl' gl' := by
  cases hm with
  | node hact _ =>
    have ht := hact.tact_of_plain trivial
    cases ht with
    | acquire _ cl _ hh hj ht hj₁ hj' =>
      have ht' : σl.toTbl.lk.val (π m) = some ((π • cl).fml, .free (π • q)) := hl _ ht
      exact ⟨⟨_, ht⟩, σl.withTbl (σl.toTbl.lkIns (π m) ((π • cl).fml, .held)), _,
        Move.node (EAct.node trivial (TAct.acquire (π m) (π • cl) (π • q) hh
          (proof_scc_join_cell π hj) ht' (proof_scc_join_cell π hj₁) (NomSepAlg.join_smul π hj')))
          (Finset.disjoint_empty_left _)⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4CarryCoreOk (hL : S4LibShownOk (Y := Y) M sem own)
    (hC : S4CarryChainOk (Y := Y) M sem own) (hS : S4TakeSideOk S sem) :
    S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr pi hpi hNE σ g hT hg m q hget hside k hk hNG
  have hO := hFr.i1 pi hpi
  have hW := hO.fwd.toFwdAtW
  obtain ⟨σ₂, σ₃, g₂, g₃, hch, hmv⟩ := hget

  obtain ⟨σl, hlch, hfree⟩ := hC hW hNE σ σ₂ g g₂ hT hg hch

  have hent : ∀ R : Fml, σ₂.lk.val m = some (R, .free q) →
      σl.lk.val (pi.2.θ m) = some (pi.2.θ • R, .free (pi.2.θ • q)) := by
    intro R hR
    obtain ⟨h0, hl⟩ := hfree m R q hR
    rw [hl, hside.2, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
      show pi.2.r.2.1.lk = σ.lk from congrArg Tbl.lk hT.symm, h0]
    rfl
  obtain ⟨⟨R, hR⟩, σl₃, gl₃, hlmv⟩ := proof_scc_acquire pi.2.θ hmv σl hent

  have hsub : Sub (pi.2.θ • g) (shown pi.2.x) := by
    have h1 := hL hW hNE
    have h2 : (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env =
        pi.2.θ • (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
          pi.2.r.2.2.2.2 :=
      (congrArg _ hW.env).trans (lib_part_smul _ _)
    rw [h2] at h1
    obtain ⟨f, hf⟩ := hg
    obtain ⟨f', hf'⟩ := h1
    exact Sub.trans ⟨_, NomSepAlg.join_smul pi.2.θ hf⟩ ⟨f', hf'⟩
  obtain ⟨f, hf⟩ := hsub
  obtain ⟨gf, PL', PT', hj', htc, hfit'⟩ :=
    hlch.frame (join_comm hf) hW.fitL pi.2.PL pi.2.PT
  obtain ⟨gf₃, -, hmv', hfit₃⟩ := Move.take_frame (l := .node (.acquire (pi.2.θ m) (pi.2.θ • q)))
    (Or.inl trivial) hlmv hj' hfit'

  have hPL' : pi.2.θ m ∈ PL' := hS htc (pi.2.θ m) _ _ hside.1 (hent R hR)
  have hshown : (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F)).part pi.2.l.2.2 = (shown pi.2.x) := by
    rw [hW.st]; rfl
  rw [← hshown] at htc
  have hng := s4GivenOk H t ot u Ls r hFr pi hpi (pi.2.θ k) hNG _ _ _ _ _ _ _ htc hmv' hfit₃
    hPL'
  exact hng (mem_supp_smul.2 (by rwa [FinPerm.inv_apply_self]))

end

end SSA.V7f394f5c.SC.Pool

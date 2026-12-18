module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHyp.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KSideGive
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL mh_eact_join mh_move_cases)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain.nil)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn TakesPool)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_ssg_step_tbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hne : σ'.out ≠ σ.out) : σ'.toTbl = σ.toTbl := by
  cases h <;> first | rfl | exact absurd rfl hne

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_ssg_tbl {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls.head?) : p.2.r.2.1.toTbl = r.2.1.toTbl := by
  obtain ⟨p₀, hp₀, v, hv, -, hrv⟩ := hFr.head
  obtain rfl : p₀ = p := Option.mem_unique hp₀ hp
  have hpm : p₀ ∈ Ls := List.mem_of_mem_head? hp₀
  obtain ⟨ρ, B, gB, -, -, -, hpool, -⟩ := (hFr.i1 p₀ hpm).real
  have hσ : r.2.1 = v.2.1 := congrArg Prod.fst hrv
  rw [hpool, hσ]
  rcases hv with rfl | ⟨-, hout, hst⟩
  · rfl
  ·
    have hR := hFr.rounds.rounds p₀.1 (List.mem_map_of_mem hpm)
    obtain ⟨ρ₁, hP, -⟩ := hR.rel
    have h0 : p₀.1.2.2.1.out = FMap.empty := by
      refine FMap.ext_val (funext fun a => ?_)
      cases ho : p₀.1.2.2.1.out.val a with
      | none => rfl
      | some e =>
        obtain ⟨y, -, hr⟩ := hP.out.left ho
        exact hr.1.elim
    have key : ∀ a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q,
        (sys M sem (Env.goOn M sem E F (Tree.go c))).step a b → a.2.1.out = FMap.empty →
        b.2.1.out ≠ FMap.empty → b.2.1.toTbl = a.2.1.toTbl := by
      rintro _ _ ⟨-, hs, -⟩ ha hb
      exact proof_ssg_step_tbl hs (fun e => hb (e.trans ha))
    exact (key _ _ hst h0 (by rw [← hσ]; exact hout)).symm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_ssg_acquire {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g z p₀ : Part 𝔸 W Fml} {m : 𝔸} {cm : LCell Fml}
    {Rm : Fml} {rm : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) (hh : cm.held = false)
    (hj : Join p₀ (cell W m cm) g) (hl : σ.lk.val m = some (Rm, .free rm)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.acquire m rm)) σ' g' ∧ Fits sem σ' g' := by
  obtain ⟨E, hE, hpE⟩ := hF.prod.take Cfg.env_mem_slots
  have hpE' : Join g E z := hpE
  have hjs : Slot.lock m ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_lock_of hl] at hje
  have hz : z.2.2.1.val m = some (LCell.full false Rm) := by
    rw [hF.agree.cells, hl]; rfl
  obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE'
  obtain rfl : Rm = cm.fml := (cell_sub_fml ⟨x, hxc⟩ hz).1
  obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
  obtain ⟨w, hw, -⟩ := join_assoc' hyE hje
  have hT : TAct sem σ.toTbl g (.acquire m rm) (σ.toTbl.lkIns m (cm.fml, .held)) w :=
    TAct.acquire m cm rm hh hj hl hy hw
  obtain ⟨z', hz'⟩ := hT.fitsAt_env trivial hF
  exact ⟨_, _, Move.node (EAct.node trivial hT) (Finset.disjoint_empty_left _), z', hz'⟩

theorem proof_ssg_destroy {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g z p₀ : Part 𝔸 W Fml} {m : 𝔸} {R Rm : Fml}
    {rm : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (hj : Join p₀ (cell W m (LCell.full false R)) g) (hl : σ.lk.val m = some (Rm, .free rm)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.destroy m rm)) σ' g' ∧ Fits sem σ' g' := by
  obtain ⟨E, hE, hpE⟩ := hF.prod.take Cfg.env_mem_slots
  have hpE' : Join g E z := hpE
  have hjs : Slot.lock m ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_lock_of hl] at hje
  have hz : z.2.2.1.val m = some (LCell.full false Rm) := by
    rw [hF.agree.cells, hl]; rfl
  have hR : Rm = R := (cell_sub_fml (Sub.trans ⟨p₀, hj⟩ ⟨E, join_comm hpE'⟩) hz).1
  subst hR
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE'
  obtain ⟨w, hw, -⟩ := join_assoc' hy hje
  have hT : TAct sem σ.toTbl g (.destroy m rm) (σ.toTbl.lkDel m) w :=
    TAct.destroy m Rm rm hj hl hw
  obtain ⟨z', hz'⟩ := hT.fitsAt_env trivial hF
  exact ⟨_, _, Move.node (EAct.node trivial hT) (Finset.disjoint_empty_left _), z', hz'⟩

theorem proof_ssg_join {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g z p₀ pq : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml}
    (hF : FitsAt sem σ g z) (hj : Join p₀ (hdl W a Q) g)
    (ha : σ.th.val a = some (Q', .stopped pq)) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (g' : Part 𝔸 W Fml),
      Move sem σ g (.node (.join a pq)) σ' g' ∧ Fits sem σ' g' := by
  obtain ⟨E, hE, hpE⟩ := hF.prod.take Cfg.env_mem_slots
  have hpE' : Join g E z := hpE
  have hjs : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨by simp, hjs⟩)
  rw [Cfg.part_ent_of ha] at hje
  have hz : z.2.1.val a = some ⟨Q'⟩ := by rw [hF.agree.hdls, ha]; rfl
  have hz' : z.2.1.val a = some ⟨Q⟩ := hdl_sub (Sub.trans ⟨p₀, hj⟩ ⟨E, join_comm hpE'⟩)
  obtain rfl : Q' = Q := Excl.mk.inj (Option.some.inj (hz.symm.trans hz'))
  obtain ⟨y, hy, -⟩ := join_xchg hj hpE'
  obtain ⟨w, hw, -⟩ := join_assoc' hy hje
  have hT : TAct sem σ.toTbl g (.join a pq) (σ.toTbl.thDel a) w := .join a Q' pq hj ha hw
  obtain ⟨z', hz'⟩ := hT.fitsAt_env trivial hF
  exact ⟨_, _, Move.node (EAct.node trivial hT) (Finset.disjoint_empty_left _), z', hz'⟩

theorem proof_ssg_disj {r : Part 𝔸 W Fml} {θ θp : FinPerm 𝔸} {V : Finset 𝔸}
    (hng : ∀ m, θ m ∈ V → θp m ∉ supp (𝔸 := 𝔸) (θp • r)) :
    Disjoint (supp (𝔸 := 𝔸) (θ • r)) V := by
  rw [Finset.disjoint_left]
  intro k hk hkV
  have hk' : θ⁻¹ k ∈ supp (𝔸 := 𝔸) r := mem_supp_smul.1 hk
  refine hng (θ⁻¹ k) (by rwa [FinPerm.apply_inv_self]) (mem_supp_smul.2 ?_)
  rwa [FinPerm.inv_apply_self]

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4SideGiveOk_of (hT : S4SideTokOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr σr' q g' l p lab hat hI hp hMv hfit' hs
  have htok := hT H t ot u Ls θ pre gh x D σr σr' q g' l p lab hat hI hp hMv hfit' hs
  have hpm : p ∈ Ls := List.mem_of_mem_head? hp
  have hO := hI.i1 p hpm
  have htbl : p.2.r.2.1.toTbl = σr.toTbl := proof_ssg_tbl hI.toS4Fr hp
  obtain ⟨zl, hzl⟩ := hO.fwd.fitL
  have hzl' : FitsAt sem p.2.l.2.1
      ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
        (roundF M sem E F)).part p.2.l.2.2) zl := by
    rw [hO.fwd.st]; exact hzl

  have probe : ∀ (r : Part 𝔸 W Fml) (lb : MvLbl 𝔸 W Fml (Y ⊕ A')),
      lb.given = supp (𝔸 := 𝔸) (p.2.θ • r) → TakesPool p.2.PL p.2.PT lb →
      (∃ (σ₃ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₃ : Part 𝔸 W Fml),
        Move sem p.2.l.2.1 ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
          (roundF M sem E F)).part p.2.l.2.2) lb σ₃ g₃ ∧ Fits sem σ₃ g₃) →
      Disjoint (supp (𝔸 := 𝔸) (θ • r)) x.env.free := by
    intro r lb hgiv htk ⟨σ₃, g₃, hmv, hfit⟩
    refine proof_ssg_disj (θp := p.2.θ) fun m hm => ?_
    have hNG := hI.i3 p hpm m hm
    have := s4GivenOk H t ot u Ls (D, σr, q) hI.toS4Fr p hpm (p.2.θ m) hNG _ σ₃ _ g₃ _ _ lb
      TakeChain.nil hmv hfit htk
    rwa [hgiv] at this
  rcases mh_move_cases hMv with ⟨h, -⟩ | ⟨lab', T', h, -, hE⟩ | ⟨_, _, _, _, h⟩
  · cases h
  · obtain rfl : lab = lab' := MvLbl.node.inj h
    cases lab with
    | acquire n r =>
      obtain ⟨-, R, hlk⟩ := mh_eact_acquire hE
      obtain ⟨cl, p₀, hh, hj⟩ := htok
      obtain ⟨hPL, hside⟩ := hs
      have hl : p.2.l.2.1.lk.val (p.2.θ n) = some (p.2.θ • R, .free (p.2.θ • r)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
          show p.2.r.2.1.lk = σr.lk from congrArg Tbl.lk htbl, hlk]
        rfl
      delta MvLbl.given; delta Lbl.given; simp only [MvLbl.smul_node, Lbl.smul_acquire]
      exact probe r (.node (.acquire (p.2.θ n) (p.2.θ • r))) rfl hPL (proof_ssg_acquire hzl' hh hj hl)
    | destroy n r =>
      obtain ⟨-, R, hlk⟩ := mh_eact_destroy hE
      obtain ⟨R', p₀, hj⟩ := htok
      obtain ⟨hPL, hside⟩ := hs
      have hl : p.2.l.2.1.lk.val (p.2.θ n) = some (p.2.θ • R, .free (p.2.θ • r)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
          show p.2.r.2.1.lk = σr.lk from congrArg Tbl.lk htbl, hlk]
        rfl
      delta MvLbl.given; delta Lbl.given; simp only [MvLbl.smul_node, Lbl.smul_destroy]
      exact probe r (.node (.destroy (p.2.θ n) (p.2.θ • r))) rfl hPL (proof_ssg_destroy hzl' hj hl)
    | join a pq =>
      obtain ⟨-, Q, hth⟩ := mh_eact_join hE
      obtain ⟨Q', p₀, hj⟩ := htok
      obtain ⟨hPT, hside⟩ := hs
      have hl : p.2.l.2.1.th.val (p.2.θ a) = some (p.2.θ • Q, .stopped (p.2.θ • pq)) := by
        rw [hside, Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply,
          show p.2.r.2.1.th = σr.th from congrArg Tbl.th htbl, hth]
        rfl
      delta MvLbl.given; delta Lbl.given; simp only [MvLbl.smul_node, Lbl.smul_join]
      exact probe pq (.node (.join (p.2.θ a) (p.2.θ • pq))) rfl hPT (proof_ssg_join hzl' hj hl)
    | fork => exact hs.elim
    | stop => exact hs.elim
    | detach => exact hs.elim
    | newlock => exact hs.elim
    | release => exact hs.elim
  · cases h

end

end SSA.V7f394f5c.SC.Pool

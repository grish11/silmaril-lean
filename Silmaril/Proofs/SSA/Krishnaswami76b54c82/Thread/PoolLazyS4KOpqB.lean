module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpqB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start)
open _root_.SSA.V15c66f83.SC.Pool (bigJoin_cfg0 bigJoin_cfg0_eq)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem proof_liberal_move_start {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {q : E.Q} {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    {x' : LibSt 𝔸 S W Fml X E.Q}
    (h : (Env.liberal M sem E F).move (LibSt.start S X g q) B N l acc x') :
    ∃ q', x' = LibSt.start S X (E.part q') q' ∧ E.move q B N l acc q' ∧
      MvOk sem (E.part q) l (E.part q') := by
  rcases h with ⟨hb, -⟩ | ⟨hm, hfree, hpriv⟩
  · exfalso
    generalize hx : LibSt.start S X g q = x at hb
    cases hb with
    | out hbs _ _ _ =>
      simp only [LibSt.start, LibSt.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      cases hbs <;> simp_all [FMap.empty]
    | own hst _ _ _ =>
      simp only [LibSt.start, LibSt.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      have := hst.mem_pool
      simp [FMap.empty] at this
  · obtain ⟨σ', g', q', V, P⟩ := x'
    simp only [LibSt.start] at hm hfree hpriv
    subst hfree hpriv
    generalize hx : ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X), g, q) = a at hm
    generalize hy : (σ', g', q') = b at hm
    cases hm with
    | env hmE hnew hok hprod =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hx |>.imp id Prod.mk.inj |> fun ⟨a, b, c⟩ => (⟨a, b, c⟩ : _ ∧ _ ∧ _)
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hy |>.imp id Prod.mk.inj |> fun ⟨a, b, c⟩ => (⟨a, b, c⟩ : _ ∧ _ ∧ _)
      have := bigJoin_cfg0_eq (S := S) (X := X) hprod
      subst this
      exact ⟨_, rfl, hmE, hok⟩
    | take hmE ho _ _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hx |>.imp id Prod.mk.inj |> fun ⟨a, b, c⟩ => (⟨a, b, c⟩ : _ ∧ _ ∧ _)
      simp [FMap.empty] at ho

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem MvOk.proof_frame' {X : Type u} {g g' f gf g'f : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : MvOk sem g l g') (hgf : Join g f gf) (hgf' : Join g' f g'f) : MvOk sem gf l g'f := by
  cases l with
  | quiet =>
    show g'f.2 = gf.2
    have h1 := hgf.2
    rw [← (show g'.2 = g.2 from h)] at h1
    exact join_func hgf'.2 h1
  | node l =>
    obtain ⟨T, T', hact⟩ := h
    exact ⟨T, T', hact.frame hgf hgf'⟩
  | cont t x p o =>
    obtain ⟨p', h1, h2⟩ := h
    obtain ⟨y, hy, hyp⟩ := join_xchg h2 hgf'
    obtain rfl := join_func hgf hy
    exact ⟨p', h1, hyp⟩

theorem proof_opqEnvOk (F : E.Q → Prop) : OpqEnvOk M sem E F := by
  intro σ₂ ρ B σ₂' gB g₁ g₁' o o' Bn N l₀ acc hsp hbj hg₁ hbs
  obtain ⟨R, hR, hgR⟩ := Cfg.take_env hbj
  cases hbs with
  | env hmE hnew hok hg₁' =>
    obtain ⟨gB', hgB'⟩ := hsp.side_exists hg₁'
    have hρ' : BigJoin (ρ.part gB') ρ.slots g₁' := (hsp.prod_iff hgB').1 hg₁'
    obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hgB'
    obtain rfl := (Cfg.env_others (g' := (Env.liberal M sem E F).part o) hR').func hR
    have hokB : MvOk sem gB l₀ gB' := MvOk.proof_frame' hok hgR hgR'
    refine ⟨ρ, B, gB', hsp, hgB', ?_⟩
    have hrm : (Env.roundEnv M sem E F).move (B, gB, o) Bn Bn l₀ acc (B, gB', o') :=
      ⟨rfl, N, Or.inr (BsEnv.env hmE (fun l₁ e => (hnew l₁ e).mono_right
        (Finset.union_subset_union hsp.pool_sub_right hsp.out_sub_right)) hok hgB')⟩
    refine BsEnv.env (Or.inr ⟨BsEnv.env hrm (fun _ _ => Finset.disjoint_empty_right _) hokB
      (bigJoin_cfg0 gB'), rfl, rfl⟩) (fun l₁ e => (hnew l₁ e).mono_right
        (Finset.union_subset_union hsp.pool_sub_left hsp.out_sub_left)) ?_ ?_
    · rw [roundEnv_liberal_part_start, roundEnv_liberal_part_start]
      exact hokB
    · rw [roundEnv_liberal_part_start]
      exact hρ'
  | @take _ _ _ _ _ _ _ s x r r' hmE ho hr hj hside' =>
    rcases hsp.out.cases ho with ⟨ho₁, ho₂⟩ | ⟨ho₂, ho₁⟩
    · have hsm₁ : s ∈ ρ.out.dom := FMap.mem_dom_of_eq_some ho₁
      have hsp' := (hsp.dropOut_left ho₂).dropTok_left
        (hsp.tokR s (Finset.mem_union_right _ hsm₁))
      obtain ⟨gB', hgB'⟩ := hsp'.side_exists hside'
      have hρ' := (hsp'.prod_iff hgB').1 hside'
      obtain ⟨R', hR', hgR'⟩ := Cfg.take_env hgB'
      obtain rfl := (Cfg.env_others (g' := (Env.liberal M sem E F).part o) hR').func hR
      obtain ⟨y, hy, hyr⟩ := join_xchg hj hgR'
      obtain rfl := join_func hgR hy
      have hr₁ : Join r (ρ.tokPart s) r' := by rw [hsp.tokPart_left_out hsm₁]; exact hr
      rw [← hsp.tok_left_out hsm₁] at hmE
      have hrm : (Env.roundEnv M sem E F).move (B, gB, o) Bn Bn (.cont s x r (ρ.tok.val s)) acc
          (B, gB', o') :=
        ⟨rfl, N, Or.inr (BsEnv.env hmE (fun _ e => by cases e) ⟨r', hr₁, hj⟩ hgB')⟩
      refine ⟨_, B, gB', hsp', hgB', ?_⟩
      refine BsEnv.take (r' := r') (Or.inr ⟨BsEnv.env hrm (fun _ e => by cases e) ⟨r', hr₁, hyr⟩
        (bigJoin_cfg0 gB'), rfl, rfl⟩) ho₁ hr₁ ?_ ?_
      · rw [roundEnv_liberal_part_start, roundEnv_liberal_part_start]
        exact hyr
      · rw [roundEnv_liberal_part_start]
        exact hρ'
    · have hsm₂ : s ∈ B.out.dom := FMap.mem_dom_of_eq_some ho₂
      have hsp' := (hsp.dropOut_right ho₁).dropTok_right
        (hsp.tokL s (Finset.mem_union_right _ hsm₂))
      have hr₂ : Join r (B.tokPart s) r' := by rw [hsp.tokPart_right_out hsm₂]; exact hr
      have hB' := Cfg.bigJoin_cont hbj ho₂ hr₂ hj
      rw [← hsp.tok_right_out hsm₂] at hmE
      have hrm : (Env.roundEnv M sem E F).move (B, gB, o) Bn Bn .quiet acc
          ((B.dropOut s).dropTok s, gB, o') :=
        ⟨rfl, N, Or.inr (BsEnv.take hmE ho₂ hr₂ hj hB')⟩
      refine ⟨ρ, _, gB, hsp', hB', ?_⟩
      refine BsEnv.env (Or.inr ⟨BsEnv.env hrm (fun _ e => by cases e) rfl
        (bigJoin_cfg0 gB), rfl, rfl⟩) (fun _ e => by cases e) ?_ ?_
      · rw [roundEnv_liberal_part_start, roundEnv_liberal_part_start]
        exact rfl
      · rw [roundEnv_liberal_part_start]
        exact (hsp'.prod_iff hB').1 hside'

theorem proof_bstep_split_right {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hsp : Split σ₂ ρ B) (hs : s ∈ B.pool.dom)
    (hst : BStep M sem σ₂ s Bn N l₀ σ₂') (hout : ρ.out.val s = none)
    (htok : ∀ a ∈ Bn, ρ.tok.val a = none) :
    ∃ B', Split σ₂' ρ B' ∧ BStep M sem B s Bn N l₀ B' := by
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hs
  have hσ : σ₂.pool.val s = some e := hsp.pool.right he
  have hn₁ : ρ.pool.val s = none := hsp.pool.left_none he
  have hk₁ : ρ.tok.val s = none := hsp.tokL s (Finset.mem_union_left _ hs)
  cases hst with
  | base hs₂ hnf hj hact hj' hd hsub =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, hsp.setThr_right hn₁ hk₁ _ _, .base he hnf hj hact hj' hd hsub⟩
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hpr hpc hj hap hao hact =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    have hka : ρ.tok.val a = none := htok a (Finset.mem_singleton_self a)
    have hpa : ρ.pool.val a = none :=
      FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_left hm)
    have hoa : ρ.out.val a = none :=
      FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_left hm)
    refine ⟨_, ((hsp.setThr_right hpa hka _ pc).setThr_right hn₁ hk₁ _ pp').setTok_right hpa hoa hka Q,
      .fork he hpr hpc hj (fun hm => hap (hsp.pool_sub_right hm))
        (fun hm => hao (hsp.out_sub_right hm)) hact⟩
  | stop hs₂ hk hp =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    rw [← hsp.tok_right hs] at hk
    exact ⟨_, (hsp.dropThr_right hn₁).dropTok_right hk₁, .stop he hk hp⟩
  | stopRest hs₂ hk hp hr =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    rw [← hsp.tok_right hs] at hk
    obtain ⟨pr₂, hpr₂, hj⟩ := join_assoc' hr (join_comm hsp.rest)
    exact ⟨_, ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁,
      .stopRest he hk hp hpr₂⟩
  | ret hs₂ =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, (hsp.dropThr_right hn₁).putOut_right hout hk₁ _ _, .ret he⟩
  | node hs₂ hn hact =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, hsp.setThr_right hn₁ hk₁ _ _, .node he hn hact⟩

theorem BStep.proof_new_disj {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hst : BStep M sem σ₂ s Bn N l₀ σ₂') :
    ∀ l₁, l₀ = .node l₁ → Disjoint l₁.new (σ₂.pool.dom ∪ σ₂.out.dom) := by
  intro l₁ e
  cases hst with
  | base => cases e
  | fork _ _ _ _ hap hao _ =>
    cases e
    exact Finset.disjoint_singleton_left.2 fun hm => (Finset.mem_union.1 hm).elim hap hao
  | stop => cases e; exact Finset.disjoint_empty_left _
  | stopRest => cases e; exact Finset.disjoint_empty_left _
  | ret => cases e
  | node _ hn _ => cases e; rw [hn.new_eq]; exact Finset.disjoint_empty_left _

theorem BStep.proof_mvOk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {g g₁ g₁' : Part 𝔸 W Fml}
    (hb : BStep M sem σ₂ s Bn N l σ₂') (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hout : s ∉ σ₂.out.dom)
    (htok : ∀ a ∈ Bn, σ₂.tok.val a = none) : MvOk sem g₁ l g₁' := by
  cases hb with
  | @base k v κ p g₀ w _ _ b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
    have hsl : (σ₂.setThr s (κ b) (h', p.2)).slots = σ₂.slots := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 hsm₂)]
    have h1 := bigJoin_snd hside'
    rw [hsl] at h1
    exact h1.func ((bigJoin_snd hside).congr fun i _ =>
      (Cfg.part_snd_setThr (c' := κ b) (p' := (h', p.2)) hs₂ rfl g i).symm)
  | @fork P Qf κ p pc pp pp' a T₀ T₀' hs₂ hP hpc hsplit ha₂ hao hact =>
    have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
    have has : a ≠ s := fun e => ha₂ (e ▸ hsm₂)
    have hka₂ : σ₂.tok.val a = none := htok a (Finset.mem_singleton_self a)
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok a hside'
    rw [Cfg.tokPart_of (σ := ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a))
      pp').setTok a Qf) (FMap.val_insert_self _ _ _)] at hjr
    rw [Cfg.dropTok_setTok (σ := (σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s
      (κ (Sum.inl a)) pp') hka₂ Qf] at hr
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨fr, hfr, hppfr⟩ := join_assoc (join_comm hsplit) hpR
    obtain ⟨R', hR', hpR'⟩ := Cfg.take_thr hr (FMap.val_insert_self _ _ _)
    have hR'' := Cfg.setThr_others.1 hR'
    have hput : BigJoin ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).part g)
        ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).slots.erase (.thr s)) fr := by
      rw [Cfg.slots_setThr, Cfg.part_setThr,
        Finset.erase_insert_of_ne (fun e => has (Slot.thr.inj e))]
      exact BigJoin.put (fun hm => ha₂ (Cfg.thr_mem_slots.1 (Finset.mem_of_mem_erase hm))) hR hfr
    obtain rfl := hR''.func hput
    exact ⟨T₀, T₀', .fork a Qf (hact.frame hppfr hpR') (join_comm hjr)⟩
  | @stop κ p Qf hs₂ htok₂ hpQ =>
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    obtain ⟨x, hx, hxr⟩ := join_assoc' hpR (join_comm hjr)
    obtain rfl := hside'.func hr
    have hth : ((Tbl.nil : Tbl 𝔸 W Fml).thIns s (Qf, .running)).th.val s = some (Qf, .running) :=
      FMap.val_insert_self _ _ _
    exact ⟨_, _, .stop s Qf p hxr hth (.stop s Qf p hth hpQ hx)⟩
  | @stopRest κ p r' Qf hs₂ htok₂ hpQ hr =>
    have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest r').part g) ((σ₂.dropThr s).setRest r').slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hr)
    obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest r') htok₂] at hjr
    obtain rfl := hside'.func hr'
    exact ⟨Tbl.nil, Tbl.nil, .gone s Qf p (join_comm hjr) rfl hpQ⟩
  | @ret x p hs₂ =>
    have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
    have hside'' : BigJoin (((σ₂.dropThr s).putOut s x p).part g)
        ((σ₂.dropThr s).putOut s x p).slots g₁ := by
      rw [Cfg.slots_putOut, Cfg.slots_dropThr, Cfg.part_putOut, Cfg.part_dropThr]
      have h1 := BigJoin.move (k := Slot.out s) (Cfg.thr_mem_slots.2 hsm₂)
        (fun hm => hout (Cfg.out_mem_slots.1 hm)) hside
      rwa [Cfg.part_thr_of hs₂] at h1
    obtain rfl := hside'.func hside''
    exact rfl
  | @node c c' p p' l₁ _ _ T₀ T₀' hs₂ hn hact =>
    obtain ⟨R, hpR, hpR'⟩ := side_setThr hside hs₂ hside'
    exact ⟨T₀, T₀', .node hn.plain (hact.frame hpR hpR')⟩

theorem proof_opqEarlyOk (F : E.Q → Prop) : OpqEarlyOk M sem E F := by
  intro σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ acc hsp hbj hg₁ hs hst hg₁' hpo hBn hacc
  have hout : ρ.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hpo (hsp.pool_sub_right hs) (hsp.out_sub_left hm)
  have htokρ : ∀ a ∈ Bn, ρ.tok.val a = none := fun a ha =>
    hsp.tok_left_none hg₁ (Finset.disjoint_left.1 hBn ha)
  have htokB : ∀ a ∈ Bn, B.tok.val a = none := fun a ha =>
    hsp.tok_right_none hg₁ (Finset.disjoint_left.1 hBn ha)
  have houtB : s ∉ B.out.dom := fun hm =>
    Finset.disjoint_left.1 hpo (hsp.pool_sub_right hs) (hsp.out_sub_right hm)
  have hnew := BStep.proof_new_disj hst
  obtain ⟨B', hsp', hst'⟩ := proof_bstep_split_right hsp hs hst hout htokρ
  obtain ⟨gB', hgB'⟩ := hsp'.side_exists hg₁'
  have hρ' := (hsp'.prod_iff hgB').1 hg₁'
  have hok : MvOk sem gB l₀ gB' := (BStep.proof_mvOk hst') hbj hgB' houtB htokB
  have hrm : (Env.roundEnv M sem E F).move (B, gB, o) Bn Bn l₀ acc (B', gB', o) :=
    ⟨rfl, N, Or.inl ⟨BsThr.mk hst' hgB', hacc⟩⟩
  refine ⟨B', gB', hsp', hgB', BsEnv.env (Or.inr ⟨BsEnv.env hrm
    (fun _ _ => Finset.disjoint_empty_right _) hok (bigJoin_cfg0 gB'), rfl, rfl⟩)
    (fun l₁ e => (hnew l₁ e).mono_right
      (Finset.union_subset_union hsp.pool_sub_left hsp.out_sub_left)) ?_ ?_⟩
  · rw [roundEnv_liberal_part_start, roundEnv_liberal_part_start]
    exact hok
  · rw [roundEnv_liberal_part_start]
    exact hρ'

theorem proof_opq_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸} {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {acc : Bool}
    (hW : NomSepAlg.W1 𝔸 W) (hN : (Env.liberal M sem E F).Named G)
    (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    (hpo : Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom)
    (htk : e.2.2.2.1.2.2.2.dom ⊆ e.1)
    (hres : ∀ a ∈ e.2.1.out.dom, e.2.2.1.tok.val a = none)
    (hm : (sys M sem (Env.goOn M sem E F (Tree.go c))).move e acc e') :
    ∃ r', (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
        (Tree.go c))).move r acc r' ∧ OpaqueRd M sem F c e' r' := by
  obtain ⟨ρ, B, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  cases hm with
  | @mk D σ σ' q q' Bn N l z hF hmv hMove hfit hd =>
    obtain ⟨σ₂, g₁, o⟩ := q
    simp only at hsub hpool hrest hsp hbj hpo htk hres hg₁
    subst hpool hrest
    have hd' : Disjoint Bn (rD ∪ supp z.1) :=
      Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
    have hBn : Disjoint Bn g₁.2.2.2.dom :=
      Finset.disjoint_of_subset_right (htk.trans Finset.subset_union_left) hd
    rcases hmv with ⟨hrs, hacc⟩ | ⟨l₀, hl, hbs⟩
    · have hrs' : RsThr M sem (Env.liberal M sem E F) (Tree.go c) (σ₂, g₁, o) Bn N l q' := hrs
      clear hrs
      cases hrs' with
      | @thr _ _ _ _ _ l₀ hl hbt =>
        cases hbt with
        | @mk _ σ₂' _ g₁' _ s _ _ _ hst hg₁' =>
          have hsm : s ∈ σ₂.pool.dom := by
            cases hst <;> exact FMap.mem_dom_of_eq_some (by assumption)
          rcases hsp.pool.mem_dom.1 hsm with hs | hs
          · obtain ⟨ρ', hsp', hst', hprod⟩ :=
              opqThrOk' F σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ hsp hbj hg₁ hs hst hg₁' hpo hBn
            refine ⟨(rD ∪ N ∪ supp z.1, σ', (ρ', g₁', _)),
              EMove.mk (z := z) hF (Or.inl ⟨RsThr.thr hl (BsThr.mk hst' hprod), hacc⟩) hMove hfit hd',
              ρ', B, gB, hsp', hbj, ?_, rfl, rfl⟩
            exact Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
              (Finset.Subset.refl _)
          · obtain ⟨B', gB', hsp', hgB', hbe⟩ :=
              proof_opqEarlyOk F σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ acc hsp hbj hg₁ hs hst hg₁' hpo hBn hacc
            refine ⟨(rD ∪ Bn ∪ supp z.1, σ', (ρ, g₁', _)),
              EMove.mk (z := z) hF (Or.inr ⟨l₀, hl, hbe⟩) hMove hfit hd',
              ρ, B', gB', hsp', hgB', ?_, rfl, rfl⟩
            exact Finset.union_subset_union (Finset.union_subset_union hsub (hst.made_subset hW))
              (Finset.Subset.refl _)
      | @resume _ _ g₁' _ s zz rr ot hs₁ hs₂ hprod =>
        obtain ⟨ho, -, -, -⟩ := hMove.cont_inv
        have hkσ : σ₂.tok.val s = none := hres s (FMap.mem_dom_of_eq_some ho)
        have hkB : B.tok.val s = none := by
          cases hQ : B.tok.val s with
          | none => rfl
          | some Q => rw [hsp.tok.right hQ] at hkσ; cases hkσ
        have hpB : B.pool.val s = none :=
          FMap.not_mem_dom_iff.1 fun hm => hs₁ (hsp.pool_sub_right hm)
        have hoB : B.out.val s = none :=
          FMap.not_mem_dom_iff.1 fun hm => hs₂ (hsp.out_sub_right hm)
        have hsp₁ := hsp.setThr_left hpB hkB (Tree.go c zz) rr
        have hsp' : Split ((σ₂.setThr s (Tree.go c zz) rr).putTok s ot)
            ((ρ.setThr s (Tree.go c zz) rr).putTok s ot) B := by
          cases ot with
          | none => exact hsp₁.dropTok_left hkB
          | some Q => exact hsp₁.setTok_left hpB hoB hkB Q
        have hprod' := (hsp'.prod_iff hbj).1 hprod
        rw [← roundEnv_liberal_part_start (M := M) (sem := sem) F gB B o] at hprod'
        refine ⟨(rD ∪ ∅ ∪ supp z.1, σ', (_, g₁', _)),
          EMove.mk (z := z) hF (Or.inl ⟨RsThr.resume (fun hm => hs₁ (hsp.pool_sub_left hm))
            (fun hm => hs₂ (hsp.out_sub_left hm)) hprod', hacc⟩) hMove hfit hd',
          _, B, gB, hsp', hbj, ?_, rfl, rfl⟩
        exact Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
          (Finset.Subset.refl _)
    · obtain ⟨σ₂', g₁', o'⟩ := q'
      obtain ⟨ρ', B', gB', hsp', hgB', hbe⟩ :=
        proof_opqEnvOk F σ₂ ρ B σ₂' gB g₁ g₁' o o' Bn N l₀ acc hsp hbj hg₁ hbs
      refine ⟨(rD ∪ Bn ∪ supp z.1, σ', (ρ', g₁', _)),
        EMove.mk (z := z) hF (Or.inr ⟨l₀, hl, hbe⟩) hMove hfit hd',
        ρ', B', gB', hsp', hgB', ?_, rfl, rfl⟩
      exact Finset.union_subset_union (Finset.union_subset_union hsub (hbs.known hN))
        (Finset.Subset.refl _)

theorem proof_opaqueRd_start {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (B : Cfg 𝔸 S W Fml Y) (gB : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (hnil : B.toTbl = Tbl.nil)
    (hbj : BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB) :
    OpaqueRd M sem F c (D, σ, (B, gB, o))
      (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), gB,
        LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q))) := by
  refine ⟨_, B, gB, ⟨hnil.symm, hnil, (Mix.empty_right _).symm, (Mix.empty_right _).symm, ?_, ?_,
    (Mix.empty_right _).symm, join_comm (join_emp _)⟩, hbj, Finset.Subset.refl _, rfl, rfl⟩
  · intro s _; rfl
  · intro s hs
    simp [FMap.empty] at hs

end

end SSA.V76b54c82.SC.Pool

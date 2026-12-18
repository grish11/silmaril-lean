module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackFut.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackDiv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt tk)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle seq_start_idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (LzThr.cont_start)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_reach libJoinF_step)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

private def MsInv (C : Tree (thrSigF 𝔸 Fml S).R Z) (σ : Cfg 𝔸 S W Fml Z) : Prop :=
  (∀ s c p, σ.pool.val s = some (c, p) → c = C) ∧
    (∀ s z r, σ.out.val s = some (z, r) → C = Tree.ret z)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem msInv_move {C : Tree (thrSigF 𝔸 Fml S).R Z} {σ σ' : Cfg 𝔸 S W Fml Z}
    {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z} (h : Move sem σ g l σ' g') (hI : MsInv C σ) :
    MsInv C σ' := by
  cases h with
  | quiet _ => exact hI
  | node _ _ => exact hI
  | cont _ _ _ =>
    refine ⟨fun s c p hs => hI.1 s c p hs, fun s z r hs => ?_⟩
    simp only [Cfg.dropOut, Cfg.dropTok, FMap.val_erase] at hs
    split_ifs at hs
    exact hI.2 s z r hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem msInv_ret {C : Tree (thrSigF 𝔸 Fml S).R Z} {σ : Cfg 𝔸 S W Fml Z} {t : 𝔸} {y : Z}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret y, p)) (hI : MsInv C σ) :
    MsInv C ((σ.dropThr t).putOut t y p) := by
  refine ⟨fun s c p hs => ?_, fun s z r hs => ?_⟩
  · simp only [Cfg.putOut, Cfg.dropThr, FMap.val_erase] at hs
    split_ifs at hs
    exact hI.1 s c p hs
  · simp only [Cfg.putOut, Cfg.dropThr, FMap.val_insert] at hs
    split_ifs at hs with h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hs)
      exact (hI.1 t _ p ht).symm
    · exact hI.2 s z r hs

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem rm_step_nonret (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u)
    (ha : (W3r M sem E d).a v v') (hnr : ∀ s y p, v.2.1.pool.val s ≠ some (Tree.ret y, p)) :
    ∃ u', (sys M sem E).step u u' ∧ BRel sem E d v' u' := by
  obtain ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ := hB
  cases ha with
  | @mk D₁ σ₁ σ₁' x s B N z hF hs hd =>
    have hsP : s ∉ σ₁.out.dom := Finset.disjoint_left.1 hF.out hs.mem_pool
    have hnr' : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p) := fun y p => hnr s y p
    obtain ⟨τ₁', hsτ, hU'⟩ := hs.unret hU hF hnr'
    obtain ⟨ρ₁', hsY, hP'⟩ := hsτ.rel hP (fun c c' p hc hc' hcb => by
      obtain ⟨c'', hc'', hb⟩ := hP.thr hc
      obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
      rw [show c' = Tree.bind c d from hb]
      refine head_cont d hcb fun y e => ?_
      rw [(hU.same s hsP).1, e] at hc
      exact hnr' y p hc)
    have hY : (W3 M sem E).a (D₁, ρ₁, x) (D₁ ∪ N ∪ supp z.1, ρ₁', x) :=
      EStep.mk (hP.fitsAt (hU.fitsAt hF)) hsY hd
    obtain ⟨u', hu', hJ'⟩ := (merge_sim hW hM).step _ _ _ hJ (Or.inl hY)
    exact ⟨u', hu', τ₁', ρ₁', hU', hP', hJ',
      hs.ids.trans (Finset.union_subset_union_left hids) |>.trans Finset.subset_union_left⟩

private def TInf {St : Type*} (S : Sys St) (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧ ∀ x, I x → ∃ x', S.tr x x' ∧ I x'

private theorem tinf_of_inf {St : Type*} {S : Sys St} {s : St} (h : S.Inf s) : TInf S s := by
  refine ⟨fun x => ∃ s₁ s₂, S.Reach x s₁ ∧ S.move s₁ true s₂ ∧ S.Inf s₂, h.unfold, ?_⟩
  rintro x ⟨s₁, s₂, hr, hm, hi⟩
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨x', hx, hr'⟩
  · exact ⟨s₂, Or.inr ⟨true, hm⟩, hi.unfold⟩
  · exact ⟨x', hx, s₁, s₂, hr', hm, hi⟩

private theorem TInf.mono {St : Type*} {S S' : Sys St} (hS : ∀ x y, S.tr x y → S'.tr x y)
    {s : St} (h : TInf S s) : TInf S' s := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨I, hI, fun x hx => ?_⟩
  obtain ⟨x', h1, h2⟩ := hstep x hx
  exact ⟨x', hS _ _ h1, h2⟩

private theorem wsim_tinf {St St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}
    {μ : St → Nat} (hS : Sys.WSim U V R μ) {u : St} {v : St'} (hR : R u v) (h : TInf U u) :
    TInf V v := by
  have key : ∀ n (u : St) (y : St'), μ u = n → R u y → TInf U u →
      ∃ x', V.tr y x' ∧ ∃ u' y', V.SReach x' y' ∧ R u' y' ∧ TInf U u' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u y hn hR hT
      obtain ⟨I, hI, hstep⟩ := hT
      obtain ⟨u', htr, hI'⟩ := hstep u hI
      rcases htr with hs | ⟨b, hm⟩
      · rcases hS.step u y u' hR hs with ⟨v₁, v', h1, h2, h3⟩ | ⟨h3, hlt⟩
        · exact ⟨v₁, Or.inl h1, u', v', h2, h3, I, hI', hstep⟩
        · exact ih (μ u') (hn ▸ hlt) u' y rfl h3 ⟨I, hI', hstep⟩
      · obtain ⟨b', v', hm', -, h3⟩ := hS.move u y b u' hR hm
        exact ⟨v', Or.inr ⟨b', hm'⟩, u', v', Relation.ReflTransGen.refl, h3, I, hI', hstep⟩
  refine ⟨fun y => ∃ u y', V.SReach y y' ∧ R u y' ∧ TInf U u,
    ⟨u, v, Relation.ReflTransGen.refl, hR, h⟩, ?_⟩
  rintro y ⟨u, y', hy, hR, hT⟩
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨y₁, hy₁, hr'⟩
  · exact key _ u y rfl hR hT
  · exact ⟨y₁, Or.inl hy₁, u, y', hr', hR, hT⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

private theorem lib_env_marked (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {q q' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    (h : (Env.liberal M sem E F).move q B N l true q') : F q.env := by
  rcases h with ⟨-, hacc⟩ | ⟨hb, -, -⟩
  · exact hacc rfl
  · obtain ⟨B', N', l', q'', hE⟩ := bsEnv_move hb
    exact (hmk _ _ _ _ _ hE).elim

private theorem lib_live_of_tinf (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} (hF : F v.2.2.env)
    (h : TInf (sys M sem (Env.liberal M sem E F)) v) : (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf v := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun x => I x ∧ F x.2.2.env, ⟨hI, hF⟩, ?_⟩
  rintro x ⟨hIx, hFx⟩
  obtain ⟨x', htr, hI'⟩ := hstep x hIx
  refine ⟨x, x', Sys.Reach.refl _, ?_, hI', lib_keep_F hstuck htr hFx⟩
  rcases htr with hs | ⟨b, hm⟩
  · exact Or.inr ⟨rfl, hs⟩
  · exact Or.inl (lib_move_true hstuck hm hFx)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem proof_merge_reach_stepped {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (F : E.Q → Prop) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d F).Q}
    (hr : (sys M sem (E.resume M sem d F)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) v₁)
    {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} (ho : v₁.2.1.out.val s = some (z, r))
    (hC : C ≠ Tree.ret z) :
    ∃ ua ub u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) ua ∧
      (sys M sem E).step ua ub ∧ (sys M sem E).Reach ub u₁ ∧ BRel sem E d v₁ u₁ := by
  have hSim := resume_merge (sem := sem) (E := E) (d := d) hW hM
  have hB0 := (seq_start_idle (E := E) (d := d) (c := C) htD hF).2 C
  have hI0 : MsInv C (Cfg.one T t C p ot : Cfg 𝔸 S W Fml Z) := by
    refine ⟨fun s c p' hs => ?_, fun s z r hs => ?_⟩
    · simp only [Cfg.one, FMap.val_single] at hs
      split_ifs at hs
      exact (Prod.mk.inj (Option.some.inj hs)).1.symm
    · simp [Cfg.one] at hs
  have key : ∀ v, (W3r M sem E d).joined.Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) v →
      (MsInv C v.2.1 ∧ ∃ u, (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) u ∧
          BRel sem E d v u) ∨
        ∃ ua ub u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
          (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) ua ∧
          (sys M sem E).step ua ub ∧ (sys M sem E).Reach ub u ∧ BRel sem E d v u := by
    intro v hr
    induction hr with
    | refl => exact Or.inl ⟨hI0, _, Sys.Reach.refl _, hB0⟩
    | @tail x x' _ ht ih =>
      rcases ih with ⟨hI, u, hu, hBu⟩ | ⟨ua, ub, u, h1, h2, h3, hBu⟩
      · rcases ht with (ha | hb) | ⟨acc, hm⟩
        · by_cases hCr : ∃ y, C = Tree.ret y
          · rcases hSim.step x u x' hBu (Or.inl ha) with ⟨v₁, v', h1, h2, h3⟩ | ⟨h3, -⟩
            · exact Or.inr ⟨u, v₁, v', hu, h1, h2.reach, h3⟩
            · refine Or.inl ⟨?_, u, hu, h3⟩
              obtain ⟨y, hy⟩ := hCr
              cases ha with
              | @mk D₁ σ₁ σ₁' w s B N z hF hs hd =>
                obtain ⟨⟨c, p'⟩, hsv⟩ := FMap.mem_dom_iff.1 hs.mem_pool
                have hc := hI.1 s c p' hsv
                rw [hc, hy] at hsv
                obtain ⟨-, -, rfl⟩ := hs.ret_inv hsv
                exact msInv_ret hsv hI
          · have hnr : ∀ s y p, x.2.1.pool.val s ≠ some (Tree.ret y, p) := fun s y p e =>
              hCr ⟨y, (hI.1 s _ p e).symm⟩
            obtain ⟨u', hu', hB'⟩ := rm_step_nonret hW hM hBu ha hnr
            exact Or.inr ⟨u, u', u', hu, hu', Sys.Reach.refl _, hB'⟩
        · rcases hSim.step x u x' hBu (Or.inr hb) with ⟨v₁, v', h1, h2, h3⟩ | ⟨h3, -⟩
          · exact Or.inr ⟨u, v₁, v', hu, h1, h2.reach, h3⟩
          · refine Or.inl ⟨?_, u, hu, h3⟩
            cases hb with
            | mk _ _ hm _ _ => exact msInv_move hm hI
        · obtain ⟨b', u', hu', -, hB'⟩ := hSim.move x u acc x' hBu hm
          refine Or.inl ⟨?_, u', hu.trans (Sys.Reach.move hu'), hB'⟩
          cases hm with
          | mk _ _ hm _ _ => exact msInv_move hm hI
      · obtain ⟨u', hu', hB'⟩ := hSim.reach hBu (Relation.ReflTransGen.single ht)
        exact Or.inr ⟨ua, ub, u', h1, h2, h3.trans hu', hB'⟩
  rcases key v₁ (reach_resume_iff.1 hr) with ⟨hI, -⟩ | h
  · exact (hC (hI.2 s z r ho)).elim
  · exact h

theorem proof_libJoinF_reach_stepped (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v m₁ m₂ v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hr₁ : (sys M sem (Env.liberal M sem E F)).Reach v m₁)
    (hs : (sys M sem (Env.liberal M sem E F)).step m₁ m₂)
    (hr₂ : (sys M sem (Env.liberal M sem E F)).Reach m₂ v') :
    ∃ (ua ub u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π' : FinPerm 𝔸) (m' : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach u ua ∧ (sys M sem E).step ua ub ∧ (sys M sem E).Reach ub u' ∧
      LibJoinF M sem E G π' v' u' m' := by
  obtain ⟨π₁, ua, ma, hra, hJa⟩ := libJoinF_reach hW hE hI hM hL hsem hTok hN F h hr₁
  obtain ⟨π₂, ub, mb, hs', hJb⟩ := libJoinF_step hW hE hI hM hL hsem hTok hN F hJa hs
  obtain ⟨π₃, u', m', hrb, hJ⟩ := libJoinF_reach hW hE hI hM hL hsem hTok hN F hJb hr₂
  exact ⟨ua, ub, u', π₃, m', hra, hs', hrb, hJ⟩

theorem proof_merge_fut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q') {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q} (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) ((Env.liberal M sem E F).part o))
    (h : (Sys.Fut (sys M sem (Env.goOn M sem E F d))) (goFQ₀ F) goBQ₀
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), (Env.liberal M sem E F).part o, o))) :
    (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ (D, Cfg.one T t (Tree.bind C d) p ot, o) := by
  have hSim := resume_merge (sem := sem) (E := Env.liberal M sem E F) (d := d) hW hM
  have hB0 := (seq_start_idle (E := Env.liberal M sem E F) (d := d) (c := C) htD hF).2 C
  rcases h with ⟨w, hr, hFw, hd⟩ | hi | ⟨w, hr, hFw, hBw⟩
  · obtain ⟨u, hu, hBu⟩ := hSim.reach hB0 (reach_resume_iff.1 hr)
    have hd' := hSim.div hBu (Sys3.div_joined_of_apart (div_resume_iff.1 hd))
    refine Or.inl ⟨u, hu, ?_, hd'⟩
    show F u.2.2.env
    rw [hBu.q_eq]
    exact hFw
  · obtain ⟨m₁, m₂, hr₁, hm, hi₂⟩ := hi.unfold
    have hFm : F m₁.2.2.2.2.env := by
      have hm' : ((W3r M sem (Env.liberal M sem E F) d).apart
          fun v => F v.2.2.2.2.env).move m₁ true m₂ :=
        Eq.mp (congrArg (fun S => S.move m₁ true m₂)
          (sys_resume (M := M) (sem := sem) (Env.liberal M sem E F) d fun x => F x.env)) hm
      rcases hm' with ⟨-, hacc⟩ | hmm
      · exact hacc rfl
      · obtain ⟨B, N, l, hE⟩ := w3r_move hmm
        exact lib_env_marked hmk hE
    have hT : TInf (W3r M sem (Env.liberal M sem E F) d).joined m₁ := by
      refine TInf.mono (fun x y h => ?_) (tinf_of_inf (Sys.Inf.of_move hm hi₂))
      have h' : ((W3r M sem (Env.liberal M sem E F) d).apart
          fun v => F v.2.2.2.2.env).tr x y :=
        Eq.mp (congrArg (fun S => S.tr x y)
          (sys_resume (M := M) (sem := sem) (Env.liberal M sem E F) d fun x => F x.env)) h
      exact Sys3.apart_tr_iff.1 h'
    obtain ⟨u₁, hu₁, hB₁⟩ := hSim.reach hB0 (reach_resume_iff.1 hr₁)
    have hFu : F u₁.2.2.env := by rw [hB₁.q_eq]; exact hFm
    exact libDiv_fut hstuck ⟨u₁, hu₁, hFu, Or.inl (lib_live_of_tinf hstuck hFu
      (wsim_tinf hSim hB₁ hT))⟩
  · obtain ⟨u, hu, hBu⟩ := hSim.reach hB0 (reach_resume_iff.1 hr)
    have hFu : F u.2.2.env := by rw [hBu.q_eq]; exact hFw
    rcases hBw with hb | hb
    · obtain ⟨u', hu', hbu⟩ := hSim.bot w u hBu (Or.inr hb)
      exact Or.inl ⟨u, hu, hFu, Sys.Div.of_sreach hu' (Sys.Div.of_bot hbu)⟩
    · refine Or.inr (Or.inr ⟨u, hu, hFu, ?_⟩)
      show u.2.2.pool.AtBot
      rw [hBu.q_eq]
      exact hb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

private theorem libFut_of_reach {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hr : (sys M sem (Env.liberal M sem E F)).Reach v v') (h : LibFut M sem E F v') :
    LibFut M sem E F v := by
  rcases h with h | ⟨w, hw, hb⟩
  · exact Or.inl (Sys.Inf.of_reach (SSA.V6807f849.Sys.Reach.live hr) h)
  · exact Or.inr ⟨w, hr.trans hw, hb⟩

omit [Infinite 𝔸] in
private theorem atBot_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X}
    (h : σ.AtBot) : (π • σ).AtBot := by
  obtain ⟨t, p, ht⟩ := h
  refine ⟨π t, π • p, ?_⟩
  rw [Cfg.smul_pool, FMap.smul_val, FinPerm.inv_apply_self, ht]
  simp only [Option.map_some]
  rw [Prod.smul_mk, Tree.smul_bot]

private theorem libFut_moreRel (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : (Env.liberal M sem E F).Named D₀) (j : Finset 𝔸)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hR : MoreRel (Env.liberal M sem E F) D₀ j v v') (h : LibFut M sem E F v) :
    LibFut M sem E F v' := by
  have hS := more_sim (M := M) (sem := sem) hW hE hsem hN j
  rcases h with h | ⟨w, hw, hb⟩
  · exact Or.inl ((SSA.Vc314fd3e.Sys.Sim.live hS).inf hR h)
  · obtain ⟨w', hw', -, -, π, -, rfl⟩ := hS.reach hR hw
    refine Or.inr ⟨_, hw', ?_⟩
    rcases hb with hb | hb
    · exact Or.inl (atBot_smul π hb)
    · exact Or.inr (atBot_smul π hb)

private theorem libFutF_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G : Finset 𝔸} (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {x : LibSt 𝔸 S W Fml Y E.Q}
    (hK : Known (Env.liberal M sem E F) D σ x) (hGD : G ⊆ D) (j : Finset 𝔸)
    (h : ∃ v, (sys M sem (Env.liberal M sem E F)).Reach (D, σ, x) v ∧ F v.2.2.env ∧
      LibFut M sem E F v) :
    ∃ v, (sys M sem (Env.liberal M sem E F)).Reach (D ∪ j, σ, x) v ∧ F v.2.2.env ∧
      LibFut M sem E F v := by
  obtain ⟨v, hr, hFv, hL⟩ := h
  have hS := more_sim (M := M) (sem := sem) hW hE hsem hK.env j
  have hR0 : MoreRel (Env.liberal M sem E F) D j (D, σ, x) (D ∪ j, σ, x) := by
    refine ⟨subset_rfl, hK, 1, fun _ _ => rfl, ?_⟩
    have hD : D.map (1 : FinPerm 𝔸).toEmbedding = D := by
      ext a
      simp [Finset.mem_map]
    rw [hD, one_smul, one_smul]
  obtain ⟨v', hr', hR'⟩ := hS.reach hR0 hr
  refine ⟨v', hr', ?_, libFut_moreRel hW hE hsem hK.env j hR' hL⟩
  obtain ⟨-, -, π, hπ, rfl⟩ := hR'
  exact hFeq π (fun a ha => hπ a (hGD ha)) _ hFv

private theorem lib_env_keep (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {q q' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : (Env.liberal M sem E F).move q B N l acc q') (hF : F q.env) : F q'.env := by
  rcases h with ⟨hl, -⟩ | ⟨hb, -, -⟩
  · cases hl <;> exact hF
  · obtain ⟨B', N', l', q'', hE⟩ := bsEnv_move hb
    exact (hstuck _ hF _ _ _ _ _ hE).elim

private theorem goOn_reach_F {Zr : Type u} [Nominal 𝔸 Zr]
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    (h : (sys M sem (Env.goOn M sem E F d)).Reach v v') (hF : F v.2.2.2.2.env) :
    F v'.2.2.2.2.env := by
  have h' := reach_resume_iff.1 h
  clear h
  induction h' with
  | refl => exact hF
  | tail _ ht ih =>
    rcases ht with hab | ⟨acc, hm⟩
    · exact w3r_keep (fun q : LibSt 𝔸 S W Fml Y E.Q => F q.env) _ _ ih hab
    · obtain ⟨B, N, l, hE⟩ := w3r_move (M := M) (d := d) hm
      exact lib_env_keep hstuck hE ih

private theorem goOn_marked_F {Zr : Type u} [Nominal 𝔸 Zr]
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q') {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    (h : (sys M sem (Env.goOn M sem E F d)).move v true v') : F v'.2.2.2.2.env := by
  have hm' : ((W3r M sem (Env.liberal M sem E F) d).apart
      fun v => F v.2.2.2.2.env).move v true v' :=
    Eq.mp (congrArg (fun S => S.move v true v')
      (sys_resume (M := M) (sem := sem) (Env.liberal M sem E F) d fun x => F x.env)) h
  rcases hm' with ⟨hb, hacc⟩ | hmm
  · exact w3r_keep (fun q : LibSt 𝔸 S W Fml Y E.Q => F q.env) _ _ (hacc rfl) (Or.inr hb)
  · obtain ⟨B, N, l, hE⟩ := w3r_move hmm
    exact lib_env_keep hstuck hE (lib_env_marked hmk hE)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bd_part_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g g' : Part 𝔸 W Fml}
    {o : Option Fml} (i : Slot 𝔸) (hi : i ≠ .env) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).part g i =
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g' i := by
  cases i with
  | thr a =>
    by_cases ha : a = t
    · subst ha
      simp [Cfg.part, Cfg.one]
    · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
  | env => exact absurd rfl hi
  | _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bd_fitsAt_one {X X' : Type u} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'} {p g z : Part 𝔸 W Fml}
    {o : Option Fml} (h : FitsAt sem (Cfg.one T t c p o) g z) :
    FitsAt sem (Cfg.one T t c' p o) g z := by
  have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').slots = (Cfg.one T t c p o).slots := rfl
  have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X').part g = (Cfg.one T t c p o).part g := by
    funext i
    by_cases hi : i = .env
    · subst hi; rfl
    · exact bd_part_one i hi
  exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩

private theorem bd_supports_one_tree {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {s : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R X'}
    (h : Supports (↑s : Set 𝔸) (Cfg.one T t c p o)) (hc : Supports (↑s : Set 𝔸) c') :
    Supports (↑s : Set 𝔸) (Cfg.one T t c' p o) := by
  obtain ⟨hts, -, hpp⟩ := Cfg.supports_thr h (FMap.val_single_self _ _)
  obtain ⟨hT, -, -, -, htk⟩ := Cfg.supports_iff.1 h
  exact Cfg.supports_iff.2 ⟨hT, FMap.supports_single (Finset.mem_coe.2 hts)
    (supports_pair hc (supports_iff_supp.2 hpp)), FMap.supports_empty,
    fun π _ => NomSepAlg.smul_emp π, htk⟩

omit [Infinite 𝔸] in
private theorem bd_supports_inr {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {s : Set 𝔸} {b : X'}
    (h : Supports s (Tree.ret (Sum.inr b) : Tree (thrSigF 𝔸 Fml S).R (X ⊕ X'))) :
    Supports s b := fun π hπ => by
  have := Tree.ret_inj ((Tree.smul_ret π _).symm.trans (h π hπ))
  rw [Sum.smul_inr] at this
  exact Sum.inr_injective this

omit [Infinite 𝔸] in
private theorem bd_supports_ret {X : Type u} [Nominal 𝔸 X] {s : Set 𝔸} {b : X}
    (h : Supports s b) : Supports s (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R X) := fun π hπ => by
  rw [Tree.smul_ret, h π hπ]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem bd_move_cont {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {s : 𝔸} {z : X} {r : Part 𝔸 W Fml} {tk : Option Fml}
    (h : Move sem σ g (.cont s z r tk) σ' g') :
    σ.out.val s = some (z, r) ∧ tk = σ.tok.val s ∧ σ' = (σ.dropOut s).dropTok s := by
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml X) = l at h
  cases h with
  | quiet => cases hl
  | node => cases hl
  | cont ho _ _ =>
    cases hl
    exact ⟨ho, rfl, rfl⟩

theorem proof_stageBackDivOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G)
    (hlink : LinkOk M sem J₀ J' sd c c' τ) (habs : AbsorbOk M sem J₀ J' sd c c' τ)
    (hout : BackOutOk M sem J₀ J' sd c c' τ) (hsafe : BackSafeOk M sem J₀ J' sd c c' τ) :
    StageBackDivOk M sem J₀ J' sd c c' τ := by
  intro H hJ₀ _hle E _ G F hN hsdG hT hFeq hstuck hmk s D T t a p ot o n hB hi
  obtain ⟨own, hBk⟩ := hBH E G hN hsdG hT
  have hF := hB.first
  obtain ⟨hP0, hO0⟩ := bk_preStart (c := c) H hJ₀ hN hsdG hFeq n hF hB.sup hB.conf
  obtain ⟨π₀, m₀, hj₀⟩ := hB.link
  have hj₀' : LibJoinF M sem E G π₀
      (D, Cfg.one T t (Tree.bind (Tree.rounds c' n (τ a)) (Tree.go c')) p ot, o) s m₀ := by
    rw [Tree.rounds_go]; exact hj₀
  have htD : t ∈ D := hF.start.id
  have hfit0 : Fits sem (Cfg.one T t (Tree.bind (Tree.rounds c' n (τ a)) (Tree.go c')) p ot)
      ((Env.liberal M sem E F).part o) :=
    let ⟨z, hz⟩ := hF.fit; ⟨z, bd_fitsAt_one hz⟩
  rcases lazy_prefix_fut H.hW H.hI H.hM hN (Tree.go c') hP0 rfl hO0 hi with hfut |
    ⟨D₁, σ₁, σ₂, g₁, z₀, o₁, sn₁, B, s', z, r, tk, x₁, hr₁, hgate, hP₁, hg₁, hO₁, hFat, hthr, hmv,
      hfit, hd, hfut₂, hrL⟩
  ·
    exact Or.inl (libJoinF_fut H.hW H.hE H.hI H.hM hL H.hsem hTok hN hFeq hstuck hmk hj₀'
      (proof_merge_fut H.hW H.hM hstuck hmk htD hfit0 hfut))

  have hK₂ := bk_cont_known hP₁ hFat hthr hmv hfit hd
  have hBS := PreStart.backStart hBk hP₁ hFat hthr hmv hfit hd hK₂
  have hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z,
      Tree.go c' (π • z) = π • Tree.go c' z :=
    fun π hπ z => (FunSupports.resume H.hcs' π
      (fun a ha => hπ a (hsdG (Finset.mem_coe.1 ha))) z).symm
  have hlo : Disjoint σ₂.pool.dom x₁.env.pool.out.dom := by
    obtain ⟨-, -, -, -, henv, -⟩ := LzThr.cont_start hthr
    obtain ⟨-, -, rfl⟩ := bd_move_cont hmv
    rw [henv]
    exact hO₁
  have hAC : BkAfterCont M sem J₀ J' sd c c' τ E G F
      (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1) σ₂ x₁ :=
    ⟨H, hN, hsdG, hFeq, D, T, t, a, p, ot, o, n, D₁, σ₁, g₁, z₀, o₁, sn₁, B, s', z, r, tk, hF,
      hB.mem, hB.sup, hr₁, hP₁, hFat, hthr, hmv, rfl, hrL⟩
  have hout₂ := hout E G F _ σ₂ x₁ hAC
  obtain ⟨bs, x', hpr, hLB, hKx, hfree, hok, hLv⟩ :=
    back_fut_start_ok hBk hdz hFeq hstuck hmk hBS hlo hfut₂ hout₂ (hsafe E G F _ σ₂ x₁ hAC)

  obtain ⟨z₃, j, -, hz₃, hpool, hLF, hmem, hsup, hconf⟩ :=
    hlink H hJ₀ E own G F hBk hsdG hFeq D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B s' z r tk x₁ bs x' ∅ hP₁ hO₁
      hFat hthr hmv hfit hd hK₂ (hout₂ _ (Sys.Reach.refl _)) hpr hLB hKx hfree hok
  have hGD : G ⊆ D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1 ∪ (bs.map Prod.snd).toFinset :=
    (hP₁.seen.2.1.trans hP₁.seen.1).trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have hKx' := hKx
  rw [hpool] at hKx' hLv
  have hLv₃ := libFutF_more H.hW H.hE H.hsem hFeq hKx' hGD j hLv
  subst hz₃
  cases z₃ with
  | inl y =>

    obtain ⟨u₁, hru, hBR⟩ := merge_reach H.hW H.hM (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) htD hfit0 hr₁
    obtain ⟨π₁, s₁, m₁, hrs, hLJ⟩ :=
      libJoinF_reach H.hW H.hE H.hI H.hM hL H.hsem hTok hN F hj₀' hru
    obtain ⟨π₃, m₃, hLJ₃⟩ :=
      habs H E own G F hBk hsdG hFeq D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B s'
        _ r tk x₁ bs x' j u₁ s₁ π₁ m₁ hP₁ hO₁ hg₁ hFat hthr hmv hfit hd hK₂
        (hout₂ _ (Sys.Reach.refl _)) hpr hLB hKx hfree hok hBR hLJ
    obtain ⟨w, hw, hFw, hdw⟩ := libJoinF_fut H.hW H.hE H.hI H.hM hL H.hsem hTok hN hFeq hstuck hmk
      hLJ₃ (libDiv_fut hstuck hLv₃)
    exact Or.inl ⟨w, hrs.trans hw, hFw, hdw⟩
  | inr a₃ =>

    have hFo₁ : F o₁.env := by
      rcases hgate ⟨τ a₃, rfl⟩ with h | ⟨m₁, m₂, -, hmm, hrm₂⟩
      · exact h
      · exact goOn_reach_F hstuck hrm₂ (goOn_marked_F hstuck hmk hmm)
    obtain ⟨u₁, s₁, π₁, m₁, hBR, hrs, hLJ, hprog⟩ : ∃ (u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y ×
        LibSt 𝔸 S W Fml Y E.Q) (s₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (π₁ : FinPerm 𝔸)
        (m₁ : Cfg 𝔸 S W Fml Y),
        BRel sem (Env.liberal M sem E F) (Tree.go c')
          (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) u₁ ∧
        (sys M sem E).Reach s s₁ ∧ LibJoinF M sem E G π₁ u₁ s₁ m₁ ∧
        ((∀ b', Tree.rounds c' n (τ a) ≠ Tree.ret (Sum.inr b')) →
          ∃ sa sb : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
            (sys M sem E).Reach s sa ∧ (sys M sem E).step sa sb ∧ (sys M sem E).Reach sb s₁) := by
      by_cases hC : ∀ b', Tree.rounds c' n (τ a) ≠ Tree.ret (Sum.inr b')
      · obtain ⟨ua, ub, u₁, hra, hsab, hrb, hBR⟩ :=
          proof_merge_reach_stepped H.hW H.hM (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) htD hfit0 hr₁
            (bd_move_cont hmv).1 (hC (τ a₃))
        obtain ⟨sa, sb, s₁, π₁, m₁, hrsa, hssab, hrsb, hLJ⟩ :=
          proof_libJoinF_reach_stepped H.hW H.hE H.hI H.hM hL H.hsem hTok hN F hj₀' hra hsab hrb
        exact ⟨u₁, s₁, π₁, m₁, hBR, (hrsa.trans (Sys.Reach.step hssab)).trans hrsb, hLJ,
          fun _ => ⟨sa, sb, hrsa, hssab, hrsb⟩⟩
      · obtain ⟨u₁, hru, hBR⟩ := merge_reach H.hW H.hM (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) htD hfit0 hr₁
        obtain ⟨π₁, s₁, m₁, hrs, hLJ⟩ :=
          libJoinF_reach H.hW H.hE H.hI H.hM hL H.hsem hTok hN F hj₀' hru
        exact ⟨u₁, s₁, π₁, m₁, hBR, hrs, hLJ, fun h => (hC h).elim⟩
    obtain ⟨π₃, m₃, hLJ₃⟩ :=
      habs H E own G F hBk hsdG hFeq D₁ σ₁ σ₂ g₁ z₀ o₁ sn₁ B s'
        _ r tk x₁ bs x' j u₁ s₁ π₁ m₁ hP₁ hO₁ hg₁ hFat hthr hmv hfit hd hK₂
        (hout₂ _ (Sys.Reach.refl _)) hpr hLB hKx hfree hok hBR hLJ
    have hFs₁ : F s₁.2.2 := by
      rw [hLJ.base.base.env]
      refine hFeq π₁ hLJ.base.base.fixG _ ?_
      rw [hBR.q_eq]
      exact hFo₁
    obtain ⟨w, hw, -, hLw⟩ := hLv₃
    obtain ⟨s₀, hs₀, hs₀f⟩ := hconf
    refine Or.inr ⟨s₁, _, σ₂.toTbl, s', a₃, r, tk, x', hrs, hFs₁,
      ⟨hLF, hmem, ?_, ⟨s₀, ?_, hs₀f⟩, ⟨π₃, m₃, hLJ₃⟩⟩, libFut_of_reach hw hLw, hprog⟩
    · exact bd_supports_ret (bd_supports_inr hsup)
    · exact bd_supports_one_tree hs₀ (bd_supports_ret (bd_supports_inr
        (Cfg.supports_thr hs₀ (FMap.val_single_self _ _)).2.1))

theorem proof_stageBackDivOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hL : ∀ a, M.LocalAct a) (hTok : TokNamed sem)
    (hBH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G) :
    StageBackDivOk M sem J₀ J' sd c c' τ :=
  proof_stageBackDivOk_of hL hTok hBH linkOk absorbOk backOutOk backSafeOk

end

end SSA.V76b54c82.SC.Pool

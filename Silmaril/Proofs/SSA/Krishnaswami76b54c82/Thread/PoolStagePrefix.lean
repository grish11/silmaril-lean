module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStagePrefix
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzPub LzSt LzSt.start lzOf)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle seq_start_idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzSt.shown_start LzThr lazy_pre_step)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem proof_merge_reach {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (F : E.Q → Prop) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d F).Q}
    (hr : (sys M sem (E.resume M sem d F)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) v₁) :
    ∃ u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) u₁ ∧ BRel sem E d v₁ u₁ :=
  (resume_merge hW hM).reach ((seq_start_idle (c := C) htD hF).2 C) (reach_resume_iff.1 hr)

theorem proof_merge_reach_marked {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {m₁ m₂ v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d fun _ => False).Q}
    (hr₁ : (sys M sem (E.resume M sem d fun _ => False)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) m₁)
    (hm : (sys M sem (E.resume M sem d fun _ => False)).move m₁ true m₂)
    (hr₂ : (sys M sem (E.resume M sem d fun _ => False)).Reach m₂ v₁) :
    ∃ ua ub u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) ua ∧
      (sys M sem E).move ua true ub ∧ (sys M sem E).Reach ub u₁ ∧ BRel sem E d v₁ u₁ := by
  obtain ⟨ua, hra, hBa⟩ := (resume_merge hW hM).reach ((seq_start_idle (c := C) htD hF).2 C)
    (reach_resume_iff.1 hr₁)
  have hm' : (W3r M sem E d).m m₁ true m₂ := by
    rw [sys_resume] at hm
    have h2 : ((W3r M sem E d).b m₁ m₂ ∧ (true = true → False)) ∨ (W3r M sem E d).m m₁ true m₂ :=
      hm
    exact h2.resolve_left fun h' => h'.2 rfl
  obtain ⟨b', ub, hmb, hb', hBb⟩ := (resume_merge hW hM).move _ _ _ _ hBa hm'
  obtain rfl : b' = true := hb' rfl
  obtain ⟨u₁, hr₁', hB₁⟩ := (resume_merge hW hM).reach hBb (reach_resume_iff.1 hr₂)
  exact ⟨ua, ub, u₁, hra, hmb, hr₁', hB₁⟩

theorem proof_merge_inf {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    (hi : (sys M sem (E.resume M sem d fun _ => False)).Inf
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q))) :
    (sys M sem E).Inf (D, Cfg.one T t (Tree.bind C d) p ot, q) :=
  (resume_merge hW hM).inf ((seq_start_idle (c := C) htD hF).2 C)
    (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 hi))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

private theorem pf_part_start {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸} :
    (Env.lazyOf M sem E G Rs F).part (Sum.inl (LzSt.start S Y g o sn)) = g :=
  LzSt.shown_start g o sn

private theorem pf_wait_ne {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A')} (h : LzBd x l y) (hx : x.wait = ∅) : False := by
  induction h with
  | one hw => rw [hx] at hw; exact Finset.notMem_empty _ hw
  | more _ _ _ _ ih => exact ih

private theorem pf_bstep_empty {X : Type u} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {σ₂' : Cfg 𝔸 S W Fml X}
    (h : BStep M sem (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) s B N l
      σ₂') : False := by
  cases h <;> simp_all

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
private theorem pf_step_empty {X : Type u} {s : 𝔸} {B N : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {g : Part 𝔸 W Fml} {σ₂' : Cfg 𝔸 S W Fml X}
    (h : Step M sem ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).withTbl T) g s B N σ₂') : False := by
  cases h <;> simp_all [Cfg.withTbl]

private theorem pf_start_cont {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {g : Part 𝔸 W Fml} {o : E₁.Q} {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A')}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q}
    (h : LzThr M sem E₁ G Rs (LzSt.start S Y g o sn) B N l x₁) :
    ∃ (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml) (tk : Option Fml), l = .cont s z r tk ∧ N = B := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | out _ hb =>
    simp only [LzSt.start, LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (pf_bstep_empty hb).elim
  | own _ hs =>
    simp only [LzSt.start, LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (pf_step_empty hs).elim
  | resume => exact ⟨_, _, _, _, rfl, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
private theorem pf_pub_start {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {g : Part 𝔸 W Fml} {o : E₁.Q} {sn : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A')}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} (h : LzPub sem E₁ (LzSt.start S Y g o sn) l x₁) : False := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | rel hℓ =>
    simp only [LzSt.start, LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at hℓ
  | stop ha =>
    simp only [LzSt.start, LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at ha

private theorem pf_gmove (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {ok : (Env.lazyOf M sem E G Rs F).Q → Prop} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {b acc : Bool}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    (h : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).move
      (D, σ, (Sum.inl (LzSt.start S Y g o sn), b)) acc w) :
    (∃ (g' : Part 𝔸 W Fml) (o' : LibSt 𝔸 S W Fml Y E.Q) (sn' : Finset 𝔸),
        w.2.2 = (Sum.inl (LzSt.start S Y g' o' sn'), b || acc) ∧
        (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc
          (w.1, w.2.1, Sum.inl (LzSt.start S Y g' o' sn')) ∧
        (sys M sem (Env.goOn M sem E F d)).move
          (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) acc
          (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g', o'))) ∨
      ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A')
        (r : Part 𝔸 W Fml) (tk : Option Fml) (z₀ : Part 𝔸 W Fml),
        w = (D ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, w.2.1, (Sum.inl x₁, b || acc)) ∧
        ((∃ a, z = Sum.inr a) → b = true ∨ ok (Sum.inl (LzSt.start S Y g o sn))) ∧
        FitsAt sem σ g z₀ ∧
        LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B B (.cont s z r tk) x₁ ∧
        Move sem σ g (.cont s z r tk) w.2.1 (shown x₁) ∧ Fits sem w.2.1 (shown x₁) ∧
        Disjoint B (D ∪ supp (𝔸 := 𝔸) z₀.1) := by
  cases h with
  | mk hF hm hmv hfit hd =>
    rename_i σ' q' B N l z
    have e : (Env.lazyOf M sem E G Rs F).part (Sum.inl (LzSt.start S Y g o sn)) = g :=
      pf_part_start
    change FitsAt sem σ ((Env.lazyOf M sem E G Rs F).part (Sum.inl (LzSt.start S Y g o sn))) z
      at hF
    change Move sem σ ((Env.lazyOf M sem E G Rs F).part (Sum.inl (LzSt.start S Y g o sn))) l σ' _
      at hmv
    obtain ⟨hm, hflag, hcont⟩ := hm
    obtain ⟨q₁, b₁⟩ := q'
    simp only at hflag hm hcont
    subst hflag
    rcases q₁ with x' | ⟨x', g'⟩
    · have hL : (sys M sem (Env.lazyOf M sem E G Rs F)).move
          (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc (D ∪ N ∪ supp z.1, σ', Sum.inl x') :=
        EMove.mk hF hm hmv hfit hd
      obtain ⟨hm, -, -, -, -⟩ := hm
      rcases hm with ⟨hthr, hacc, -⟩ | ⟨hpub, -⟩ |
        ⟨l₀, hrel, hbs, hpool, hwait, hpriv, hbd, hseen, hpark⟩
      · obtain ⟨s, z', r, tk, rfl, rfl⟩ := pf_start_cont hthr
        rw [e] at hF hmv
        have hF' : FitsAt sem σ g z := hF
        have hmv' : Move sem σ g (.cont s z' r tk) σ' (shown x') := hmv
        refine Or.inr ⟨x', _, s, z', r, tk, z, rfl, ?_, hF', hthr, hmv', hfit, hd⟩
        rintro ⟨a, rfl⟩
        exact hcont s a r tk rfl
      · exact (pf_pub_start hpub).elim
      · obtain ⟨xp, xg, xq, xV, xP, xbd, xsn, xk⟩ := x'
        simp only [LzSt.start] at hpool hwait hpriv hbd hseen hpark
        subst hpool hwait hpriv hbd hseen hpark
        refine Or.inl ⟨xg, xq, sn ∪ B ∪ l.names, rfl, hL, ?_⟩
        rw [e] at hF hmv
        erw [pf_part_start (M := M) (sem := sem) (E := E) (G := G) (Rs := Rs) (F := F)] at hmv hfit
        exact EMove.mk hF (Or.inr ⟨l₀, hrel, hbs⟩) hmv hfit hd
    · obtain ⟨y₀, hb, -⟩ := hm
      exact (pf_wait_ne hb rfl).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

private def PfRelAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (ok : (Env.lazyOf M sem E G Rs F).Q → Prop)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q)
    (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸) : Prop :=
  w.2.2.1 = Sum.inl (LzSt.start S Y g o sn) ∧ PreStart M sem E G Rs F w.1 w.2.1 g o sn ∧
    g = stripTok o.priv o.prod ∧ PreOut w.2.1 o

private def PfContAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (ok : (Env.lazyOf M sem E G Rs F).Q → Prop)
    (w w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q)
    (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸) : Prop :=
  ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A')
    (r : Part 𝔸 W Fml) (tk : Option Fml) (z₀ : Part 𝔸 W Fml) (acc : Bool),
    w₂ = (w.1 ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, w₂.2.1, (Sum.inl x₁, w.2.2.2 || acc)) ∧
    ((∃ a, z = Sum.inr a) → w.2.2.2 = true ∨ ok w.2.2.1) ∧
    FitsAt sem w.2.1 g z₀ ∧
    LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g o sn) B B (.cont s z r tk) x₁ ∧
    Move sem w.2.1 g (.cont s z r tk) w₂.2.1 (shown x₁) ∧ Fits sem w₂.2.1 (shown x₁) ∧
    Disjoint B (w.1 ∪ supp (𝔸 := 𝔸) z₀.1)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {ok : (Env.lazyOf M sem E G Rs F).Q → Prop}

private theorem pf_step (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hN : E.Named G)
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hR : PfRelAt M sem E G Rs F ok w g o sn)
    (h : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).step w w') :
    PfRelAt M sem E G Rs F ok w' g o sn ∧
      (sys M sem (Env.goOn M sem E F d)).step (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
        (w'.1, w'.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∧ w'.2.2.2 = w.2.2.2 := by
  obtain ⟨D, σ, q, b⟩ := w
  obtain ⟨hq, hP, hg, hO⟩ := hR
  simp only at hq hP hO ⊢
  subst hq
  have hfl := gate_step_flag h
  obtain ⟨_, hL, e⟩ := (gate_sim (M := M) (sem := sem)
    (E₀ := Env.lazyOf M sem E G Rs F) ok).step _ _ _ rfl h
  subst e
  obtain ⟨hq', hV⟩ := lazy_pre_step d hL
  obtain ⟨-, hP'⟩ := PreStart.step_of_free hW hI hP (PreStart.free_of_part hN hP hg) hL
  exact ⟨⟨hq', hP', hg, PreOut.step hP hO hL⟩, hV, hfl⟩

private theorem pf_mv (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G) (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y) {acc : Bool}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hR : PfRelAt M sem E G Rs F ok w g o sn)
    (h : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).move w acc w') :
    (∃ (g' : Part 𝔸 W Fml) (o' : LibSt 𝔸 S W Fml Y E.Q) (sn' : Finset 𝔸),
        PfRelAt M sem E G Rs F ok w' g' o' sn' ∧
        (sys M sem (Env.goOn M sem E F d)).move (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
          acc (w'.1, w'.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g', o')) ∧
        w'.2.2.2 = (w.2.2.2 || acc)) ∨
      PfContAt M sem E G Rs F ok w w' g o sn := by
  obtain ⟨D, σ, q, b⟩ := w
  obtain ⟨hq, hP, hg, hO⟩ := hR
  simp only at hq hP hO ⊢
  subst hq
  rcases pf_gmove d h with ⟨g', o', sn', hq', hL, hV⟩ | ⟨x₁, B, s, z, r, tk, z₀, e, hz, h1, h2, h3, h4, h5⟩
  · left
    refine ⟨g', o', sn', ⟨congrArg Prod.fst hq', PreStart.move hW hI hM hN hP hL rfl,
      PreStart.move_part hL rfl, PreOut.move hP hO hL rfl⟩, hV, congrArg Prod.snd hq'⟩
  · exact Or.inr ⟨x₁, B, s, z, r, tk, z₀, acc, e, hz, h1, h2, h3, h4, h5⟩

private theorem pf_div (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hN : E.Named G)
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hR : PfRelAt M sem E G Rs F ok w g o sn)
    (hd : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Div w) :
    (sys M sem (Env.goOn M sem E F d)).Div (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) :=
  Sys.div_of (R := fun w v => ∃ (g : Part 𝔸 W Fml) (o : LibSt 𝔸 S W Fml Y E.Q) (sn : Finset 𝔸),
      PfRelAt M sem E G Rs F ok w g o sn ∧ v = (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)))
    (fun _ _ _ ⟨g, o, sn, hR, e⟩ hs => by
      subst e
      obtain ⟨hR', hV, -⟩ := pf_step hW hI hN d hR hs
      exact ⟨_, hV, g, o, sn, hR', rfl⟩)
    (fun _ _ ⟨_, _, _, _, e⟩ hb => by subst e; exact hb)
    ⟨g, o, sn, hR, rfl⟩ hd

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

private def PfTrack {St : Type*} (V : Sys St) (v : St) (b : Bool) (v' : St) (b' : Bool) : Prop :=
  V.Reach v v' ∧ (b' = true → b = true ∨ ∃ m₁ m₂, V.Reach v m₁ ∧ V.move m₁ true m₂ ∧ V.Reach m₂ v')

private theorem PfTrack.refl {St : Type*} {V : Sys St} (v : St) (b : Bool) : PfTrack V v b v b :=
  ⟨Sys.Reach.refl v, Or.inl⟩

private theorem PfTrack.trans {St : Type*} {V : Sys St} {v v' v'' : St} {b b' b'' : Bool}
    (h : PfTrack V v b v' b') (h' : PfTrack V v' b' v'' b'') : PfTrack V v b v'' b'' := by
  refine ⟨h.1.trans h'.1, fun hb => ?_⟩
  rcases h'.2 hb with hb' | ⟨m₁, m₂, h1, h2, h3⟩
  · rcases h.2 hb' with hb'' | ⟨m₁, m₂, h1, h2, h3⟩
    · exact Or.inl hb''
    · exact Or.inr ⟨m₁, m₂, h1, h2, h3.trans h'.1⟩
  · exact Or.inr ⟨m₁, m₂, h.1.trans h1, h2, h3⟩

private theorem PfTrack.step {St : Type*} {V : Sys St} {v v' : St} {b : Bool}
    (h : V.step v v') : PfTrack V v b v' b :=
  ⟨Sys.Reach.step h, Or.inl⟩

private theorem PfTrack.move {St : Type*} {V : Sys St} {v v' : St} {b acc b' : Bool}
    (h : V.move v acc v') (hb : b' = (b || acc)) : PfTrack V v b v' b' := by
  refine ⟨Sys.Reach.move h, fun hb' => ?_⟩
  cases b
  · cases acc
    · simp [hb] at hb'
    · exact Or.inr ⟨v, v', Sys.Reach.refl v, h, Sys.Reach.refl v'⟩
  · exact Or.inl rfl

private def PfEsc (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (ok : (Env.lazyOf M sem E G Rs F).Q → Prop)
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    (P : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q → Prop)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.goOn M sem E F d).Q)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q) :
    Prop :=
  ∃ (w₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q)
    (g₁ : Part 𝔸 W Fml) (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ : Finset 𝔸)
    (w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q),
    PfRelAt M sem E G Rs F ok w₁ g₁ o₁ sn₁ ∧
    PfTrack (sys M sem (Env.goOn M sem E F d)) v w.2.2.2
      (w₁.1, w₁.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) w₁.2.2.2 ∧
    PfContAt M sem E G Rs F ok w₁ w₂ g₁ o₁ sn₁ ∧ P w₂ ∧
    (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Reach w w₂

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {ok : (Env.lazyOf M sem E G Rs F).Q → Prop}

private theorem PfEsc.back {d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y}
    {P : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.goOn M sem E F d).Q}
    {w w' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    (hT : PfTrack (sys M sem (Env.goOn M sem E F d)) v w.2.2.2 v' w'.2.2.2)
    (hw : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Reach w w')
    (h : PfEsc M sem E G Rs F ok d P v' w') : PfEsc M sem E G Rs F ok d P v w := by
  obtain ⟨w₁, g₁, o₁, sn₁, w₂, h1, h2, h3, h4, h5⟩ := h
  exact ⟨w₁, g₁, o₁, sn₁, w₂, h1, hT.trans h2, h3, h4, hw.trans h5⟩

private theorem PfEsc.mono {d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y}
    {P P' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q → Prop}
    (hP : ∀ w, P w → P' w)
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.goOn M sem E F d).Q}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    (h : PfEsc M sem E G Rs F ok d P v w) : PfEsc M sem E G Rs F ok d P' v w := by
  obtain ⟨w₁, g₁, o₁, sn₁, w₂, h1, h2, h3, h4, h5⟩ := h
  exact ⟨w₁, g₁, o₁, sn₁, w₂, h1, h2, h3, hP w₂ h4, h5⟩

private theorem pf_fin (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G) (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {w u : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    (hr : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Reach w u) :
    ∀ {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸},
      PfRelAt M sem E G Rs F ok w g o sn →
      (∃ (g₁ : Part 𝔸 W Fml) (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ : Finset 𝔸),
        PfRelAt M sem E G Rs F ok u g₁ o₁ sn₁ ∧
        PfTrack (sys M sem (Env.goOn M sem E F d))
          (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w.2.2.2
          (u.1, u.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) u.2.2.2) ∨
      PfEsc M sem E G Rs F ok d
        (fun w₂ => (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Reach w₂ u)
        (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro g o sn hR
    exact Or.inl ⟨g, o, sn, hR, PfTrack.refl _ _⟩
  | @head w w' ht hrest ih =>
    intro g o sn hR
    rcases ht with hs | ⟨acc, hm⟩
    · obtain ⟨hR', hV, hfl⟩ := pf_step hW hI hN d hR hs
      have hT : PfTrack (sys M sem (Env.goOn M sem E F d))
          (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w.2.2.2
          (w'.1, w'.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w'.2.2.2 := by
        rw [hfl]; exact PfTrack.step hV
      rcases ih hR' with ⟨g₁, o₁, sn₁, h1, h2⟩ | hE
      · exact Or.inl ⟨g₁, o₁, sn₁, h1, hT.trans h2⟩
      · exact Or.inr (PfEsc.back hT (Sys.Reach.step hs) hE)
    · rcases pf_mv hW hI hM hN d hR hm with ⟨g', o', sn', hR', hV, hfl⟩ | hC
      · have hT := PfTrack.move (b := w.2.2.2) hV hfl
        rcases ih hR' with ⟨g₁, o₁, sn₁, h1, h2⟩ | hE
        · exact Or.inl ⟨g₁, o₁, sn₁, h1, hT.trans h2⟩
        · exact Or.inr (PfEsc.back hT (Sys.Reach.move hm) hE)
      · exact Or.inr ⟨w, g, o, sn, w', hR, PfTrack.refl _ _, hC, hrest, Sys.Reach.move hm⟩

private theorem pf_run (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G) (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {w u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    (hiu : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf u₁)
    (hr : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Reach w u₁)
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hR : PfRelAt M sem E G Rs F ok w g o sn)
    (hE : ¬ PfEsc M sem E G Rs F ok d (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf
      (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w) :
    ∃ (g₁ : Part 𝔸 W Fml) (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ : Finset 𝔸),
      PfRelAt M sem E G Rs F ok u₁ g₁ o₁ sn₁ ∧
      PfTrack (sys M sem (Env.goOn M sem E F d))
        (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w.2.2.2
        (u₁.1, u₁.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) u₁.2.2.2 := by
  rcases pf_fin hW hI hM hN d hr hR with h | hE'
  · exact h
  · exact (hE (PfEsc.mono (fun w₂ h => Sys.Inf.of_reach h hiu) hE')).elim

private theorem pf_inf (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hN : E.Named G) (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × ((Env.lazyOf M sem E G Rs F).gate ok).Q}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hR : PfRelAt M sem E G Rs F ok w g o sn)
    (hi : (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf w) :
    (sys M sem (Env.goOn M sem E F d)).Inf (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∨
      PfEsc M sem E G Rs F ok d (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf
        (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w := by
  by_cases hE : PfEsc M sem E G Rs F ok d (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf
    (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) w
  · exact Or.inr hE
  · left
    refine ⟨fun v => ∃ (w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
        ((Env.lazyOf M sem E G Rs F).gate ok).Q)
        (g₁ : Part 𝔸 W Fml) (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ : Finset 𝔸),
        PfRelAt M sem E G Rs F ok w g₁ o₁ sn₁ ∧
        v = (w.1, w.2.1, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
        (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf w ∧
        ¬ PfEsc M sem E G Rs F ok d (sys M sem ((Env.lazyOf M sem E G Rs F).gate ok)).Inf v w,
      ⟨_, g, o, sn, hR, rfl, hi, hE⟩, ?_⟩
    rintro v ⟨w, g₀, o₀, sn₀, hRw, rfl, hiw, hEw⟩
    obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hiw.unfold
    obtain ⟨g₁, o₁, sn₁, hR₁, hT₁⟩ := pf_run hW hI hM hN d (Sys.Inf.of_move hm hi₂) hr hRw hEw
    rcases pf_mv hW hI hM hN d hR₁ hm with ⟨g', o', sn', hR', hV, hfl⟩ | hC
    · have hT := hT₁.trans (PfTrack.move hV hfl)
      exact ⟨_, _, hT₁.1, hV, u₂, g', o', sn', hR', rfl, hi₂,
        fun hE₂ => hEw (PfEsc.back hT (hr.trans (Sys.Reach.move hm)) hE₂)⟩
    · exact (hEw ⟨u₁, g₁, o₁, sn₁, u₂, hR₁, hT₁, hC, hi₂, hr.trans (Sys.Reach.move hm)⟩).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

private theorem pf_right {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {F : E.Q → Prop}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hE : PfEsc M sem E G Rs F (fun q => F (lzOf q).env.env) d
      ((Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env)))
        (lzFQ F) lzBQ)
      (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) (D, σ, (Sum.inl (LzSt.start S Y g o sn), false))) :
    ∃ (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₁ z₀ : Part 𝔸 W Fml)
      (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
      (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
      (sys M sem (Env.goOn M sem E F d)).Reach
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
        (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
      ((∃ b, z = Sum.inr b) → F o₁.env ∨
        ∃ m₁ m₂, (sys M sem (Env.goOn M sem E F d)).Reach
            (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) m₁ ∧
          (sys M sem (Env.goOn M sem E F d)).move m₁ true m₂ ∧
          (sys M sem (Env.goOn M sem E F d)).Reach m₂
            (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁))) ∧
      PreStart M sem E G Rs F D₁ σ₁ g₁ o₁ sn₁ ∧
      g₁ = stripTok o₁.priv o₁.prod ∧ PreOut σ₁ o₁ ∧
      FitsAt sem σ₁ g₁ z₀ ∧
      LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g₁ o₁ sn₁) B B
        (.cont s z r tk) x₁ ∧
      Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧ Fits sem σ₂ (shown x₁) ∧
      Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z₀.1) ∧
      (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀
        (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) ∧
      (sys M sem (Env.lazyOf M sem E G Rs F)).Reach
        (D, σ, Sum.inl (LzSt.start S Y g o sn))
        (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) := by
  obtain ⟨⟨D₁, σ₁, q₁, b₁⟩, g₁, o₁, sn₁, ⟨D₂, σ₂, q₂⟩, ⟨hq₁, hP₁, hg₁, hO₁⟩, hT,
    ⟨x₁, B, s, z, r, tk, z₀, acc, e, hz, h1, h2, h3, h4, h5⟩, hf₂, hr₂⟩ := hE
  obtain rfl : q₁ = Sum.inl (LzSt.start S Y g₁ o₁ sn₁) := hq₁
  simp only at e
  obtain ⟨rfl, -, rfl⟩ := e
  have hfL : (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀
      (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) :=
    fut_of_gate (M := M) (sem := sem) (E₀ := Env.lazyOf M sem E G Rs F)
      (FQ := lzFQ₀ F) (BQ := lzBQ₀) _ hf₂
  obtain ⟨_, hrL, rfl⟩ := (gate_sim (M := M) (sem := sem)
    (E₀ := Env.lazyOf M sem E G Rs F) fun q => F (lzOf q).env.env).reach rfl hr₂
  refine ⟨D₁, σ₁, σ₂, g₁, z₀, o₁, sn₁, B, s, z, r, tk, x₁, hT.1, fun hb => ?_, hP₁, hg₁,
    hO₁, h1, h2, h3, h4, h5, hfL, hrL⟩
  rcases hz hb with h | h
  · rcases hT.2 h with h' | h'
    · cases h'
    · exact Or.inr h'
  · exact Or.inl h

theorem proof_lazy_prefix_fut (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    {F : E.Q → Prop}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hg : g = stripTok o.priv o.prod) (hO : PreOut σ o)
    (hi : (Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env)))
      (lzFQ F) lzBQ (D, σ, (Sum.inl (LzSt.start S Y g o sn), false))) :
    (Sys.Fut (sys M sem (Env.goOn M sem E F d))) (goFQ₀ F) goBQ₀
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∨
      ∃ (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₁ z₀ : Part 𝔸 W Fml)
        (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
        (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
        (sys M sem (Env.goOn M sem E F d)).Reach
          (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
          (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
        ((∃ b, z = Sum.inr b) → F o₁.env ∨
          ∃ m₁ m₂, (sys M sem (Env.goOn M sem E F d)).Reach
              (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) m₁ ∧
            (sys M sem (Env.goOn M sem E F d)).move m₁ true m₂ ∧
            (sys M sem (Env.goOn M sem E F d)).Reach m₂
              (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁))) ∧
        PreStart M sem E G Rs F D₁ σ₁ g₁ o₁ sn₁ ∧
        g₁ = stripTok o₁.priv o₁.prod ∧ PreOut σ₁ o₁ ∧
        FitsAt sem σ₁ g₁ z₀ ∧
        LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g₁ o₁ sn₁) B B
          (.cont s z r tk) x₁ ∧
        Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧ Fits sem σ₂ (shown x₁) ∧
        Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z₀.1) ∧
        (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) ∧
        (sys M sem (Env.lazyOf M sem E G Rs F)).Reach
          (D, σ, Sum.inl (LzSt.start S Y g o sn))
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) := by
  have hR0 : PfRelAt M sem E G Rs F (fun q => F (lzOf q).env.env)
      ((D, σ, (Sum.inl (LzSt.start S Y g o sn), false)) :
        Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
          ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env).Q) g o sn :=
    ⟨rfl, hP, hg, hO⟩
  rcases hi with ⟨⟨Dw, σw, qw, bw⟩, hr, hFw, hdw⟩ | hi | ⟨⟨Dw, σw, qw, bw⟩, hr, hFw, hBw⟩
  · rcases pf_fin hW hI hM hN d hr hR0 with ⟨g₁, o₁, sn₁, hR₁, hT⟩ | hE
    · have hd := pf_div hW hI hN d hR₁ hdw
      obtain rfl : qw = Sum.inl (LzSt.start S Y g₁ o₁ sn₁) := hR₁.1
      exact Or.inl (Or.inl ⟨_, hT.1, hFw.2, hd⟩)
    · exact Or.inr (pf_right d (PfEsc.mono (fun w₂ h => Sys.Fut.of_reach h
        (Or.inl ⟨_, Sys.Reach.refl _, hFw, hdw⟩)) hE))
  · rcases pf_inf hW hI hM hN d hR0 hi with hi' | hE
    · exact Or.inl (Or.inr (Or.inl hi'))
    · exact Or.inr (pf_right d (PfEsc.mono (fun _ h => Or.inr (Or.inl h)) hE))
  · rcases pf_fin hW hI hM hN d hr hR0 with ⟨g₁, o₁, sn₁, hR₁, hT⟩ | hE
    · obtain rfl : qw = Sum.inl (LzSt.start S Y g₁ o₁ sn₁) := hR₁.1
      exact Or.inl (Or.inr (Or.inr ⟨_, hT.1, hFw.2, hBw⟩))
    · exact Or.inr (pf_right d (PfEsc.mono (fun w₂ h => Sys.Fut.of_reach h
        (Or.inr (Or.inr ⟨_, Sys.Reach.refl _, hFw, hBw⟩))) hE))

theorem proof_lazy_prefix (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs (fun _ => False) D σ g o sn)
    (hg : g = stripTok o.priv o.prod) (hO : PreOut σ o)
    (hi : (sys M sem ((Env.lazyOf M sem E G Rs fun _ => False).gate fun _ => False)).Inf
      (D, σ, (Sum.inl (LzSt.start S Y g o sn), false))) :
    (sys M sem (Env.goOn M sem E (fun _ => False) d)).Inf
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∨
      ∃ (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₁ z₀ : Part 𝔸 W Fml)
        (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
        (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
        (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach
          (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
          (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
        ((∃ b, z = Sum.inr b) →
          ∃ m₁ m₂, (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach
              (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) m₁ ∧
            (sys M sem (Env.goOn M sem E (fun _ => False) d)).move m₁ true m₂ ∧
            (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach m₂
              (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁))) ∧
        PreStart M sem E G Rs (fun _ => False) D₁ σ₁ g₁ o₁ sn₁ ∧
        g₁ = stripTok o₁.priv o₁.prod ∧ PreOut σ₁ o₁ ∧
        FitsAt sem σ₁ g₁ z₀ ∧
        LzThr M sem (Env.liberal M sem E fun _ => False) G Rs (LzSt.start S Y g₁ o₁ sn₁) B B
          (.cont s z r tk) x₁ ∧
        Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧ Fits sem σ₂ (shown x₁) ∧
        Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z₀.1) ∧
        (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁)
        ∧ (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach
            (D, σ, Sum.inl (LzSt.start S Y g o sn)) (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) := by
  rcases proof_lazy_prefix_fut (F := fun _ => False) hW hI hM hN d hP hg hO (Or.inr (Or.inl hi)) with
    h | ⟨D₁, σ₁, σ₂, g₁, z₀, o₁, sn₁, B, s, z, r, tk, x₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hf, hr⟩
  · exact Or.inl ((Sys.fut_false_iff (BQ := goBQ₀)).1
      (Sys.Fut.mono (FQ' := fun _ => False) (fun _ h => h) (fun _ _ h => h) h))
  · refine Or.inr ⟨D₁, σ₁, σ₂, g₁, z₀, o₁, sn₁, B, s, z, r, tk, x₁, h1,
      fun hb => (h2 hb).resolve_left id, h3, h4, h5, h6, h7, h8, h9, h10, ?_, hr⟩
    exact (Sys.fut_false_iff (BQ := lzBQ₀)).1
      (Sys.Fut.mono (FQ' := fun _ => False) (fun _ h => h.2) (fun _ _ h => h) hf)

end

end SSA.V76b54c82.SC.Pool

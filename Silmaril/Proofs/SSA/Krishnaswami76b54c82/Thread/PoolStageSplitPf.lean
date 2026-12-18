module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageDiv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageSplitPf.Defs
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageSplitPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Sys3

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys3
open _root_.SSA.Sys3 (reach_apart_iff)

section

variable {St : Type*}

theorem proof_inf_apart_of_joined {W : Sys3 St} {F : St → Prop} {s : St} (h : W.joined.Inf s) :
    (W.apart F).Inf s :=
  Sys.inf_of (R := Eq) (fun _ _ u' e hr => ⟨u', e ▸ reach_apart_iff.2 hr, rfl⟩)
    (fun u _ u' e hm => by
      subst e
      exact ⟨u, u', Sys.Reach.refl u, Or.inr hm, rfl⟩) rfl h

end

end SSA.V76b54c82.Sys3

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Cfg.one_tok Env.liberal LibSt)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle Start.resume_idle idle_prod_self one_idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_gone3_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y}
    {t : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (ht : t ∈ v.1) (hn : ¬ Stay3 t v) : Gone3 t v := by
  simp only [Stay3, not_or] at hn
  exact ⟨ht, FMap.not_mem_dom_iff.1 hn.1, FMap.not_mem_dom_iff.1 hn.2.1,
    FMap.not_mem_dom_iff.1 hn.2.2⟩

theorem Gone3.proof_not_stay {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y}
    {t : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) : ¬ Stay3 t v := by
  obtain ⟨-, h1, h2, h3⟩ := h
  rintro (h | h | h)
  · exact FMap.not_mem_dom_iff.2 h1 h
  · exact FMap.not_mem_dom_iff.2 h2 h
  · exact FMap.not_mem_dom_iff.2 h3 h

theorem BStep.proof_pool_none {X : Type u} [Nominal 𝔸 X] {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s t : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂')
    (ht : σ₂.pool.val t = none) (htB : t ∉ B) : σ₂'.pool.val t = none := by
  cases h with
  | base hs _ _ _ _ _ _ =>
    have hts : t ≠ s := fun e => by subst e; simp_all
    simp [Cfg.setThr, FMap.val_insert_of_ne _ hts, ht]
  | fork hs _ _ _ _ _ _ =>
    have hts : t ≠ s := fun e => by subst e; simp_all
    simp only [Finset.mem_singleton] at htB
    simp [Cfg.setThr, Cfg.setTok, FMap.val_insert_of_ne _ hts, FMap.val_insert_of_ne _ htB, ht]
  | stop hs _ _ =>
    simp [Cfg.dropThr, Cfg.dropTok, FMap.val_erase, ht]
  | stopRest hs _ _ _ =>
    simp [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.val_erase, ht]
  | ret hs =>
    simp [Cfg.dropThr, Cfg.putOut, FMap.val_erase, ht]
  | node hs _ _ =>
    have hts : t ≠ s := fun e => by subst e; simp_all
    simp [Cfg.setThr, FMap.val_insert_of_ne _ hts, ht]

theorem proof_gone3_a {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (ha : (W3r M sem E d).a v v') : Gone3 t v' := by
  have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1) v v' := ha
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3'⟩ := Gone.estep (t := t) (v := v) ⟨h1, h2, h3⟩ ha'
  cases ha' with
  | mk _ _ _ => exact ⟨h1', h2', h3', h4⟩

theorem proof_gone3_b {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (hb : (W3r M sem E d).b v v') : Gone3 t v' := by
  have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
      (RsThr M sem E d) v v' := hb
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3'⟩ := Gone.emove (t := t) (v := v) ⟨h1, h2, h3⟩ hb'
  refine ⟨h1', h2', h3', ?_⟩
  cases hb' with
  | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
    cases hm with
    | thr _ hbs =>
      cases hbs with
      | mk hst _ =>
        have htB : t ∉ B := fun hb => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ h1)
        exact BStep.proof_pool_none hst h4 htB
    | @resume σ₂ g₁ g₁' q₀ s z₀ r o _ _ _ =>
      have hts : t ≠ s := by
        rintro rfl
        cases hmv with
        | cont ho _ _ =>
          simp only at h3
          rw [h3] at ho
          cases ho
      simp only at h4 ⊢
      simp [Cfg.setThr, Cfg.putTok, FMap.val_insert_of_ne _ hts, h4]

theorem proof_gone3_m {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {t : 𝔸} {acc : Bool}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (hm : (W3r M sem E d).m v acc v') : Gone3 t v' := by
  have hm' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
      (fun x B N l x' => ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x') v v' := hm
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3'⟩ := Gone.emove (t := t) (v := v) ⟨h1, h2, h3⟩ hm'
  refine ⟨h1', h2', h3', ?_⟩
  cases hm' with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    obtain ⟨l₀, -, hbs⟩ := hmE
    cases hbs with
    | env _ _ _ _ => exact h4
    | take _ _ _ _ _ =>
      simp only at h4 ⊢
      simp [Cfg.dropOut, Cfg.dropTok, h4]

theorem proof_gone3_tr {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : Gone3 t v) (ht : (W3r M sem E d).joined.tr v v') : Gone3 t v' := by
  rcases ht with (ha | hb) | ⟨acc, hm⟩
  · exact proof_gone3_a h ha
  · exact proof_gone3_b h hb
  · exact proof_gone3_m (M := M) (d := d) h hm

theorem proof_w3r_names {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (ht : (W3r M sem E d).joined.tr v v') : v.1 ⊆ v'.1 := by
  rcases ht with (ha | hb) | ⟨acc, hm⟩
  · have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1) v v' := ha
    cases ha' with
    | mk _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
  · have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
        (RsThr M sem E d) v v' := hb
    cases hb' with
    | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
  · have hm' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
        (fun x B N l x' => ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x') v v' := hm
    cases hm' with
    | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_joined_sreach_into {t : 𝔸}
    {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.SReach v w) (ht : t ∈ v.1) (hw : Stay3 t w) :
    Stay3 t v ∧ (SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).joined.SReach v w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hw, Relation.ReflTransGen.refl⟩
  | @head x x₁ hs _ ih =>
    have ht₁ : t ∈ x₁.1 := proof_w3r_names (Or.inl hs) ht
    obtain ⟨hS₁, hr⟩ := ih ht₁
    refine ⟨Classical.byContradiction fun hn =>
      Gone3.proof_not_stay (proof_gone3_tr (proof_gone3_of ht hn) (Or.inl hs)) hS₁, ?_⟩
    refine Relation.ReflTransGen.head ?_ hr
    rcases hs with ha | hb
    · exact Or.inl ⟨ha, hS₁⟩
    · exact Or.inr ⟨hb, hS₁⟩

theorem proof_joined_reach_stay {t : 𝔸}
    {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.Reach v w) (ht : t ∈ v.1) (hw : Stay3 t w) : Stay3 t v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | @head x x₁ hs _ ih =>
    exact Classical.byContradiction fun hn =>
      Gone3.proof_not_stay (proof_gone3_tr (proof_gone3_of ht hn) hs) (ih (proof_w3r_names hs ht))

theorem proof_frel_stay {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {Z : Type u} [Nominal 𝔸 Z]
    {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) (ht : t ∈ u.2.1.pool.dom) : Stay3 t v := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.1 ht
    rcases hsp.pool.cases hc with ⟨h1, -⟩ | ⟨h2, -⟩
    · obtain ⟨a, ha, -⟩ := hP.thr' h1
      exact Or.inl (FMap.mem_dom_of_eq_some ha)
    · exact Or.inr (Or.inr (FMap.mem_dom_of_eq_some h2))

theorem proof_frel_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {Z : Type u} [Nominal 𝔸 Z]
    {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) (hs : Stay3 t v) : t ∈ v.1 := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -, -, -, hpids⟩ := h
  cases hJ with
  | mk _ _ _ _ hids =>
    rcases hs with h | h | h
    · exact hpids (Finset.mem_union_left _ h)
    · exact hpids (Finset.mem_union_right _ h)
    · exact hids (Finset.mem_union_left _ h)

theorem proof_split_into_wsim (hW : NomSepAlg.W1 𝔸 W) (t : 𝔸) :
    Sys.WSim ((sys M sem E).into fun u => t ∈ u.2.1.pool.dom)
      (SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).joined
      (fun u v => FRelOf sem E (Sound M sem E) d u v ∧ t ∈ u.2.1.pool.dom) (fun _ => 0) where
  step := by
    rintro u v u' ⟨hR, ht⟩ ⟨hs, ht'⟩
    rcases (resume_split_sound hW).step u v u' hR hs with ⟨v₁, v', h1, h2, hR'⟩ | ⟨-, hlt⟩
    · have hSt' := proof_frel_stay hR' ht'
      have htv : t ∈ v.1 := proof_frel_mem hR (proof_frel_stay hR ht)
      obtain ⟨hS₁, h2'⟩ := proof_joined_sreach_into h2 (proof_w3r_names (Or.inl h1) htv) hSt'
      refine Or.inl ⟨v₁, v', ?_, h2', hR', ht'⟩
      rcases h1 with ha | hb
      · exact Or.inl ⟨ha, hS₁⟩
      · exact Or.inr ⟨hb, hS₁⟩
    · exact absurd hlt (lt_irrefl 0)
  move := by
    rintro u v b u' ⟨hR, ht⟩ ⟨hm, ht'⟩
    obtain ⟨b', v', hv', hb, hR'⟩ := (resume_split_sound hW).move u v b u' hR hm
    exact ⟨b', v', ⟨hv', proof_frel_stay hR' ht'⟩, hb, hR', ht'⟩
  bot := by
    rintro ⟨D, σ, q⟩ ⟨D₁, σ₁, σ₂, g₁, q₀⟩ ⟨hR, ht⟩ ⟨s, p, hs⟩
    have hSt := proof_frel_stay hR ht
    obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
    cases hJ with
    | mk hsp hside hfit hsub hids =>
      rcases hsp.pool.cases hs with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
      · obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
        rcases Tree.cases a with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, Or.inl ⟨s, p, ha⟩⟩
        · obtain ⟨z, hF⟩ := hG.here.fits
          obtain ⟨g₁', ha₁, hb₁, -, -, -⟩ := resume_norm (M := M) D₁ hP hsp hside hF ha
          have hS1 : Stay3 t (D₁ ∪ ∅ ∪ supp z.1, (σ₁.dropThr s).putOut s y p,
              (σ₂, g₁, q)) := by
            simp only [Stay3, Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert,
              Finset.mem_erase, Finset.mem_insert] at hSt ⊢
            by_cases hts : t = s
            · exact Or.inr (Or.inl (Or.inl hts))
            · tauto
          have hS2 : Stay3 t (D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1, (σ₁.dropThr s).dropTok s,
              ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) := by
            simp only [Stay3, Cfg.dropThr, Cfg.dropTok, Cfg.setThr, Cfg.putTok, FMap.dom_erase,
              FMap.dom_insert, Finset.mem_erase, Finset.mem_insert] at hSt ⊢
            by_cases hts : t = s
            · exact Or.inr (Or.inr (Or.inl hts))
            · tauto
          refine ⟨_, Relation.ReflTransGen.head (Or.inl ⟨ha₁, hS1⟩)
            (Relation.ReflTransGen.single (Or.inr ⟨hb₁, hS2⟩)), Or.inr ⟨s, p, ?_⟩⟩
          have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = d y := by
            rw [show (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.ret y) d from hca,
              Tree.ret_bind]
          rw [e]
          exact FMap.val_insert_self _ _ _
        · have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.node α κ) d := hca
          rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e).elim
      · exact ⟨_, Relation.ReflTransGen.refl, Or.inr ⟨s, p, hs₂⟩⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_split_gate_sim {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (F : E.Q → Prop)
    (hkeep : ∀ q B N l acc q', F q → E.move q B N l acc q' → F q') (t : 𝔸) :
    Sys.Sim ((SSA.V76b54c82.Sys3.into (W3r M sem E d) (Stay3 t)).apart fun v => F v.2.2.2.2)
      ((sys M sem ((E.resume M sem d F).gate fun x => F x.2.2)).into (StaysG t))
      (fun v g => ∃ b, (b = true ∨ F v.2.2.2.2) ∧ g = (v.1, v.2.1, (v.2.2, b))) where
  step := by
    rintro v _ v' ⟨b, hb, rfl⟩ ⟨ha, hS⟩
    have hb' : b = true ∨ F v'.2.2.2.2 :=
      hb.imp id fun h => w3r_keep (M := M) (sem := sem) (d := d) F v v' h (Or.inl ha)
    have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1) v v' := ha
    cases ha' with
    | @mk D σ σ' q s B N z hF hs hd =>
      exact ⟨_, ⟨EStep.mk (part := ((E.resume M sem d F).gate fun x => F x.2.2).part)
        (q := (q, b)) hF hs hd, hS⟩, b, hb', rfl⟩
  move := by
    rintro v _ acc v' ⟨b, hb, rfl⟩ hm
    rcases hm with ⟨⟨hbm, hS⟩, hacc⟩ | ⟨hmm, hS⟩
    · have hb' : (b || acc) = true ∨ F v'.2.2.2.2 :=
        hb.imp (fun h => by simp [h]) fun h =>
          w3r_keep (M := M) (sem := sem) (d := d) F v v' h (Or.inr hbm)
      have hbm' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
          (RsThr M sem E d) v v' := hbm
      cases hbm' with
      | @mk D σ σ' q q' B N l z hF hmR hmv hfit hd =>
        exact ⟨acc, _, ⟨EMove.mk (part := ((E.resume M sem d F).gate fun x => F x.2.2).part)
          (q := (q, b)) (q' := (q', b || acc)) hF
          ⟨Or.inl ⟨hmR, hacc⟩, rfl, fun _ _ _ _ _ => hb⟩ hmv hfit hd, hS⟩, id, b || acc, hb', rfl⟩
    · have hb' : (b || acc) = true ∨ F v'.2.2.2.2 :=
        hb.imp (fun h => by simp [h]) fun h => by
          obtain ⟨B, N, l, hmE⟩ := w3r_move hmm
          exact hkeep _ _ _ _ _ _ h hmE
      have hmm' : EMove sem (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => x.2.1)
          (fun x B N l x' => ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x') v v' := hmm
      cases hmm' with
      | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
        exact ⟨acc, _, ⟨EMove.mk (part := ((E.resume M sem d F).gate fun x => F x.2.2).part)
          (q := (q, b)) (q' := (q', b || acc)) hF
          ⟨Or.inr hmE, rfl, fun _ _ _ _ _ => hb⟩ hmv hfit hd, hS⟩, id, b || acc, hb', rfl⟩
  bot := by
    rintro v _ ⟨b, -, rfl⟩ hb
    exact hb

theorem proof_gate_tr_joined {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).tr g g') :
    (W3r M sem E d).joined.tr (g.1, g.2.1, g.2.2.1) (g'.1, g'.2.1, g'.2.2.1) := by
  obtain ⟨_, h', rfl⟩ := (gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem d F) ok).tr rfl h
  rw [sys_resume] at h'
  exact Sys3.apart_tr_iff.1 h'

theorem proof_gate_reach_joined {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach g g') :
    (W3r M sem E d).joined.Reach (g.1, g.2.1, g.2.2.1) (g'.1, g'.2.1, g'.2.2.1) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih => exact ih.tail (proof_gate_tr_joined ht)

theorem proof_gate_reach_into {F : E.Q → Prop} {ok : (E.resume M sem d F).Q → Prop} {t : 𝔸}
    {g g' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach g g') (ht : t ∈ g.1)
    (hw : StaysG t g') :
    ((sys M sem ((E.resume M sem d F).gate ok)).into (StaysG t)).Reach g g' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x x₁ hs hr ih =>
    have ht₁ : t ∈ x₁.1 := proof_w3r_names (proof_gate_tr_joined hs) ht
    have hS₁ : StaysG t x₁ := proof_joined_reach_stay (proof_gate_reach_joined hr) ht₁ hw
    refine Relation.ReflTransGen.head ?_ (ih ht₁)
    rcases hs with hs | ⟨b, hm⟩
    · exact Or.inl ⟨hs, hS₁⟩
    · exact Or.inr ⟨b, hm, hS₁⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem proof_lib_move_keep (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (x : LibSt 𝔸 S W Fml Y E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool)
    (x' : LibSt 𝔸 S W Fml Y E.Q) (hF : F x.env) (hm : (Env.liberal M sem E F).move x B N l acc x') :
    F x'.env := by
  obtain ⟨σ, g, q, V, P⟩ := x
  obtain ⟨σ', g', q', V', P'⟩ := x'
  rcases hm with ⟨hlb, -⟩ | ⟨hbs, -, -⟩
  · cases hlb <;> exact hF
  · cases hbs with
    | env hmE _ _ _ => exact (hstuck _ hF _ _ _ _ _ hmE).elim
    | take hmE _ _ _ _ => exact (hstuck _ hF _ _ _ _ _ hmE).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_split_prefix (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} (hF : LFirst M sem E F G D T t p ot o)
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (hr : (sys M sem (Env.liberal M sem E F)).Reach (D, Cfg.one T t (Tree.dagger c a) p ot, o) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q) (b₁ : Bool),
      (sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).Reach
        (D, Cfg.one T t (Tree.rounds c m a) p ot, ((idleRest, (Env.liberal M sem E F).part o, o), false))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u₁
        (D₁, τ₁, x₁) := by
  have hsd : sd ⊆ D := hsdG.trans hF.gD
  have hK := hF.start
  have hFit : Fits sem (Cfg.one T t (Tree.dagger c a) p ot) ((Env.liberal M sem E F).part o) :=
    fits_one_iff.1 hF.fit
  have hthr0 : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).tok.val t = ot :=
    Cfg.one_tok T t _ p ot
  have htbl : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).toTbl = T := rfl
  have hids : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).pool.dom ∪
      (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).out.dom ⊆ D :=
    SSA.Pool.Cfg.one_idsD16 T hK.id _ _ _
  have hidle : (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).sansD16 t =
      (idleRest : Cfg 𝔸 S W Fml Y) := one_idle
  have hside : BigJoin (((Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).sansD16 t).part
      ((Env.liberal M sem E F).part o))
      ((Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).sansD16 t).slots
      ((Env.liberal M sem E F).part o) := by
    rw [hidle]
    exact idle_prod_self _
  have hvd := H.valid_dagger hsd ha hm
  have hSound : Sound M sem (Env.liberal M sem E F) (D, Cfg.one T t (Tree.dagger c a) p ot, o) :=
    (hvd.valid H.hW (Finset.Subset.refl D) hK (stopOk_empty ot) hFit).sound
  have hleft : FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c)
      (D, Cfg.one T t (Tree.dagger c a) p ot, o)
      (D, Cfg.one T t (Tree.ret (Sum.inr a)) p ot, (idleRest, (Env.liberal M sem E F).part o, o)) := by
    have h := split_frel_of (I := Sound M sem (Env.liberal M sem E F)) (d := Tree.go c) hthr0 hFit
      hside hids (Tree.ret (Sum.inr a))
      (by rw [Tree.go_inr, Cfg.setThr_self hthr0]; exact hSound)
    rwa [Tree.go_inr, Cfg.setThr_self hthr0, htok, htbl, hidle] at h
  have hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) →
      ∀ q : (Env.liberal M sem E F).Q, F q.env → F (π • q).env :=
    fun π hπ q hq => hFeq π (fun a ha => hπ a (hF.gD ha)) _ hq
  have hStart : Start ((Env.liberal M sem E F).resume M sem (Tree.go c) fun x => F x.env) D T t p ot
      ((Cfg.idle : Cfg 𝔸 S W Fml Y), (Env.liberal M sem E F).part o, o) :=
    Start.resume_idle H.hW H.hM H.hE H.hI H.hsem H.hcs.resume hsd hFπ hK
  have hval : Valid M sem ((Env.liberal M sem E F).resume M sem (Tree.go c) fun x => F x.env)
      leftPost (fun _ => ∅) t
      (D, Cfg.one T t (Tree.dagger (Tree.lift c) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) :=
    (validRuns_dagger_lift H.hW H.hM H.hE H.hI H.hsem hvd).valid H.hW (Finset.Subset.refl D)
      hStart (stopOk_empty _) (by
        have h := SSA.Pool.split_fitsD16 hthr0 hFit hside (Tree.dagger (Tree.lift c) a)
        rwa [htok, htbl] at h)
  have h := SSA.Pool.loop_prefix_runs (M := M) H.hW (σ₁ := Cfg.one T t (Tree.ret (Sum.inr a)) p ot)
    (x := (idleRest, (Env.liberal M sem E F).part o, o)) (FMap.val_single_self _ _) hleft
    (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) (by rw [SSA.Pool.Cfg.setThr_oneD16]; exact hval) false hr
  simp only [SSA.Pool.Cfg.setThr_oneD16] at h
  exact h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_stageSplitFutOk : StageSplitFutOk M sem J₀ J' sd c c' τ := by
  intro H E _ G F hN hsdG hT hFeq hstuck D T t a p ot o hF hm ha hfut
  have hkeep : ∀ x B N l acc x', F (x : LibSt 𝔸 S W Fml Y E.Q).env →
      (Env.liberal M sem E F).move x B N l acc x' → F x'.env :=
    fun x B N l acc x' h hm => proof_lib_move_keep (M := M) (sem := sem) hstuck x B N l acc x' h hm
  have hWS := proof_split_into_wsim (M := M) (sem := sem) (E := Env.liberal M sem E F) (d := Tree.go c)
    H.hW t
  have hGS := proof_split_gate_sim (M := M) (sem := sem) (E := Env.liberal M sem E F) (d := Tree.go c)
    (fun x => F x.env) hkeep t
  have htD : t ∈ D := hF.start.id
  have hPt₀ : t ∈ (Cfg.one T t (Tree.dagger c a) p ot : Cfg 𝔸 S W Fml Y).pool.dom :=
    FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)

  have pre : ∀ u₁, ((sys M sem (Env.liberal M sem E F)).into fun u => t ∈ u.2.1.pool.dom).Reach
      (D, Cfg.one T t (Tree.dagger c a) p ot, o) u₁ →
      ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q) (b₁ : Bool),
        ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).into
            (StaysG t)).Reach
          (D, Cfg.one T t (Tree.rounds c m a) p ot,
            ((idleRest, (Env.liberal M sem E F).part o, o), false))
          (D₁, τ₁, (x₁, b₁)) ∧
        FRelOf sem (Env.liberal M sem E F) (Sound M sem (Env.liberal M sem E F)) (Tree.go c) u₁
          (D₁, τ₁, x₁) ∧ t ∈ u₁.2.1.pool.dom := by
    intro u₁ hr
    have hPt : t ∈ u₁.2.1.pool.dom := hr.into_mem.elim (fun e => e ▸ hPt₀) id
    obtain ⟨n, hn⟩ := proof_split_prefix H hsdG hFeq hF hm ha hr.of_into
    refine ⟨n, fun m hnm => ?_⟩
    obtain ⟨D₁, τ₁, x₁, b₁, hr₁, hR₁⟩ := hn m hnm
    exact ⟨D₁, τ₁, x₁, b₁, proof_gate_reach_into hr₁ htD (proof_frel_stay hR₁ hPt), hR₁, hPt⟩

  have hkF : ∀ s s' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q),
      F s.2.2.2.2.env →
      ((SSA.V76b54c82.Sys3.into (W3r M sem (Env.liberal M sem E F) (Tree.go c)) (Stay3 t)).a s s' ∨
        (SSA.V76b54c82.Sys3.into (W3r M sem (Env.liberal M sem E F) (Tree.go c)) (Stay3 t)).b s s') →
      F s'.2.2.2.2.env :=
    fun s s' h hab => w3r_keep (M := M) (sem := sem) (E := Env.liberal M sem E F) (d := Tree.go c)
      (fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) s s' h
      (hab.imp (fun h' => h'.1) (fun h' => h'.1))
  rcases hfut with ⟨w, hrw, hFw, hdw⟩ | hinf | ⟨w, hrw, hFw, hbw⟩
  ·
    obtain ⟨n, hn⟩ := pre w hrw
    refine ⟨n, fun m hnm => ?_⟩
    obtain ⟨D₁, τ₁, x₁, b₁, hrv, hR₁, hPt₁⟩ := hn (m + 1) (by omega)
    have hFx : F x₁.2.2.env := by
      have e : x₁.2.2 = w.2.2 := hR₁.q_eq
      rw [e]
      exact hFw
    have hdJ := hWS.div ⟨hR₁, hPt₁⟩ hdw
    have hreachT : ∀ s', (SSA.V76b54c82.Sys3.into (W3r M sem (Env.liberal M sem E F) (Tree.go c)) (Stay3 t)).joined.SReach
        (D₁, τ₁, x₁) s' →
        ∃ g', ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).into
            (StaysG t)).Reach (D₁, τ₁, (x₁, b₁)) g' ∧
          (∃ b, (b = true ∨ F s'.2.2.2.2.env) ∧ g' = (s'.1, s'.2.1, (s'.2.2, b))) ∧
          F s'.2.2.2.2.env := by
      intro s' hs
      have hF' : F s'.2.2.2.2.env := by
        induction hs with
        | refl => exact hFx
        | tail _ ht ih => exact hkF _ _ ih ht
      obtain ⟨g', hg', hR'⟩ := hGS.reach ⟨b₁, Or.inr hFx, rfl⟩
        (Sys3.reach_apart_iff.2 (Sys.SReach.reach hs))
      exact ⟨g', hg', hR', hF'⟩
    rcases Sys3.div_cases (fun v => F v.2.2.2.2.env) hdJ with
      ⟨s', hs, hd'⟩ | ⟨s', hs, hbot⟩ | hinfB
    · obtain ⟨g', hg', ⟨b, -, rfl⟩, hF'⟩ := hreachT s' hs
      exact Or.inl ⟨_, hrv.trans hg', hF', hGS.div ⟨b, Or.inr hF', rfl⟩ hd'⟩
    · obtain ⟨g', hg', ⟨b, -, rfl⟩, hF'⟩ := hreachT s' hs
      exact Or.inr (Or.inr ⟨_, hrv.trans hg', hF', Or.inl hbot⟩)
    · have hiA := Sys3.inf_apart_of_infB hkF hFx hinfB
      exact Or.inr (Or.inl (Sys.Inf.of_reach hrv (hGS.inf ⟨b₁, Or.inr hFx, rfl⟩ hiA)))
  ·
    obtain ⟨s₁, s₂, hr₁, hm₁, hi₂⟩ := hinf.unfold
    obtain ⟨n, hn⟩ := pre s₁ hr₁
    refine ⟨n, fun m hnm => Or.inr (Or.inl ?_)⟩
    obtain ⟨D₁, τ₁, x₁, b₁, hrv, hR₁, hPt₁⟩ := hn (m + 1) (by omega)
    obtain ⟨b', v₂, hv₂, hb', hR₂⟩ := hWS.move s₁ (D₁, τ₁, x₁) true s₂ ⟨hR₁, hPt₁⟩ hm₁
    obtain rfl := hb' rfl
    have hmove : ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate fun x => F x.2.2.env)).into
        (StaysG t)).move (D₁, τ₁, (x₁, b₁)) true (v₂.1, v₂.2.1, (v₂.2.2, b₁ || true)) :=
      ⟨gate_m b₁ hv₂.1, hv₂.2⟩
    rw [Bool.or_true] at hmove
    have hiA := SSA.V76b54c82.Sys3.proof_inf_apart_of_joined (F := fun v => F v.2.2.2.2.env) (hWS.inf hR₂ hi₂)
    exact Sys.Inf.of_reach (hrv.trans (Sys.Reach.move hmove))
      (hGS.inf ⟨true, Or.inl rfl, rfl⟩ hiA)
  ·
    obtain ⟨n, hn⟩ := pre w hrw
    refine ⟨n, fun m hnm => ?_⟩
    obtain ⟨D₁, τ₁, x₁, b₁, hrv, hR₁, -⟩ := hn (m + 1) (by omega)
    have e : x₁.2.2 = w.2.2 := hR₁.q_eq
    refine Or.inr (Or.inr ⟨_, hrv, ?_, Or.inr ?_⟩)
    · show F x₁.2.2.env
      rw [e]
      exact hFw
    · show x₁.2.2.pool.AtBot
      rw [e]
      exact hbw

theorem proof_stageSplitOk : StageSplitOk M sem J₀ J' sd c c' τ :=
  stageSplitOk_of_fut proof_stageSplitFutOk

end

end SSA.V76b54c82.SC.Pool

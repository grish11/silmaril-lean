module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFrCont.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KBegs
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal LibSt Rd RoundAt Rounds)
open _root_.SSA.V76b54c82.SC.Pool (RdL opq_move resume_move_cont_shape)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_s4b_bstep_tree {X : Type u} {σ₂ σ' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ') :
    ∃ (T : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml), σ₂.pool.val s = some (T, p) ∧
      T ≠ ⊥ := by
  cases h with
  | base hs => exact ⟨_, _, hs, fun h => Tree.bot_ne_node _ _ h.symm⟩
  | fork hs => exact ⟨_, _, hs, fun h => Tree.bot_ne_node _ _ h.symm⟩
  | stop hs => exact ⟨_, _, hs, fun h => Tree.bot_ne_node _ _ h.symm⟩
  | stopRest hs => exact ⟨_, _, hs, fun h => Tree.bot_ne_node _ _ h.symm⟩
  | ret hs => exact ⟨_, _, hs, fun h => Tree.bot_ne_ret _ h.symm⟩
  | node hs hn => cases hn <;> exact ⟨_, _, hs, fun h => Tree.bot_ne_node _ _ h.symm⟩

theorem proof_s4b_cut {α : Type u} {L₀ L₁ L₂ : List α} {a b x : α}
    (h : L₀ ++ [a, b] = L₁ ++ x :: L₂) :
    (∃ L₃, L₀ = L₁ ++ x :: L₃ ∧ L₂ = L₃ ++ [a, b]) ∨ (L₁ = L₀ ∧ x = a ∧ L₂ = [b]) ∨
      (L₁ = L₀ ++ [a] ∧ x = b ∧ L₂ = []) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', rfl, h'⟩
  · rcases a' with _ | ⟨y, _ | ⟨y', a'⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact Or.inr (Or.inl ⟨by simp, rfl, rfl⟩)
    · simp only [List.singleton_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · simp at h'
  · rcases c' with _ | ⟨y, c'⟩
    · simp only [List.nil_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact Or.inr (Or.inl ⟨by simp, rfl, rfl⟩)
    · simp only [List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact Or.inl ⟨c', rfl, rfl⟩

theorem proof_s4b_mem2 {α : Type u} {x a b : α} (h : x ∈ [a, b]) : x = a ∨ x = b := by
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_singleton.1 h)

theorem proof_s4b_mem_a {α : Type u} {L : List α} {a b : α} : a ∈ L ++ [a, b] :=
  List.mem_append_right _ (List.mem_cons_self)

theorem proof_s4b_mem_b {α : Type u} {L : List α} {a b : α} : b ∈ L ++ [a, b] :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self b))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4b_round (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {Ls : List (RdL M sem E G F c τ Jr)}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls rs) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) (hρ0 : p.2.r.2.2.1.pool = FMap.empty) {x : Y ⊕ A} {g : Part 𝔸 W Fml}
    (hpt : p.1.2.2.1.pool.val t = some (Tree.ret x, g)) (hJx : Jr x g) :
    ∃ (e₁ e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
      (r₁ r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
        (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q),
      MFStRd M sem E F c t p.1 e₁ p.2.r r₁ ∧ r₁.2.1.toTbl = p.2.r.2.1.toTbl ∧
      MFMvRd M sem E F c Jr (MFKC M sem E F c t) e₁ e' r₁ r' ∧ e'.1 = p.1.1 ∧
      RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
        (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t e'.1 u e'.2 ∧
      e'.2.2.1.pool = p.1.2.2.1.pool.erase t ∧ (∀ s, s ∈ r'.2.2.1.pool.dom ↔ s = t) := by
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)
  have hno := frel_out_none hR.rel
  have hwout : p.1.2.2.1.out = FMap.empty := FMap.ext_val (funext hno)
  obtain ⟨g₁', ha, hb, hRd, -⟩ := hR.ret_cont hFr.rounds.known hFr.rounds.tid hpt
  have hO := (hFr.i1 p hp).real
  obtain ⟨-, -, -, -, -, -, hpool0, -⟩ := id hO

  have hstep₁ : (sys M sem (Env.goOn M sem E F (Tree.go c))).step p.1.2
      (p.1.2.1, (p.1.2.2.1.dropThr t).putOut t x g, p.1.2.2.2) := ha
  obtain ⟨s₁, B₁, N₁, z₁, hstR, hstO, hF₁, hSt₁, hd₁, hO₁⟩ := mfc_opq_step hO hstep₁
  have hdom : ((p.1.2.2.1.dropThr t).putOut t x g).out.dom = {t} := by
    show (p.1.2.2.1.out.insert t (x, g)).dom = {t}
    rw [FMap.dom_insert, hwout]
    simp
  have hne : ((p.1.2.2.1.dropThr t).putOut t x g).out ≠ FMap.empty := by
    intro h0
    have ht : t ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom := by
      rw [hdom]
      exact Finset.mem_singleton_self t
    rw [h0] at ht
    simp at ht
  obtain ⟨hs₁, -⟩ := mfc_ret hR.valid hwout hstR hne
  rw [hs₁] at hSt₁
  have htbl : ((p.1.2.2.1.dropThr t).putOut t x g).toTbl = p.2.r.2.1.toTbl := by
    rw [hpool0]
    rfl

  have hbm := mfc_b_move (F₀ := fun x : LibSt 𝔸 S W Fml Y E.Q => F x.env) hb
  have hb' := H.fwd.back
  have hNl : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hb'.w1 hb'.pers hb'.equiv hb'.noInv hb'.semEq hb'.named H.fwd.fEq
  obtain ⟨-, hg₁, hpo, htk, -⟩ := s4RdOpqOk t ot u Ls _ hFr p hp
  have htok0 : p.1.2.2.2.1.tok.val t = none := mfc_frel_tok hR.rel hpt
  have hres : ∀ a ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom,
      p.1.2.2.2.1.tok.val a = none := by
    intro a ha
    rw [hdom] at ha
    rw [Finset.mem_singleton.1 ha]
    exact htok0
  obtain ⟨r', hmO, hO'⟩ := opq_move hb'.w1 hNl hO₁ hg₁ hpo htk hres hbm
  have hv'o : ((p.1.2.2.1.dropThr t).dropTok t).out = FMap.empty := hwout

  obtain ⟨B₂, N₂, lb₂, z₂, hF₂, hmv₂, hMv₂, hfit₂, hd₂, hr'1⟩ := mfc_emove hmO
  obtain ⟨ρ', B', gB', hsp', -, -, hpool', hrest'⟩ := id hO'
  have hr'o : r'.2.1.out = FMap.empty := by
    rw [hpool']
    exact hv'o
  have hK : ∃ (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb₂ = .cont t zz p o := by
    by_cases hK : ∃ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
        lb₂ = .cont s zz p o
    · obtain ⟨s₂, zz₂, p₂', o₂, rfl⟩ := hK
      obtain ⟨hos₂, -⟩ := hMv₂.cont_inv
      have hsm : s₂ ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom :=
        FMap.mem_dom_of_eq_some hos₂
      rw [hdom] at hsm
      rw [Finset.mem_singleton.1 hsm]
      exact ⟨zz₂, p₂', o₂, rfl⟩
    · have h1 := hMv₂.out_eq fun s zz p o h => hK ⟨s, zz, p, o, h⟩
      rw [hr'o] at h1
      exact (hne h1.symm).elim
  obtain ⟨x₂, p₂, g₂, -, -, hr'2⟩ := resume_move_cont_shape hdom hmO hr'o
  have hq'o : r'.2.2.1.out = FMap.empty := by
    rw [hr'2]
    exact (hFr.i1 p hp).fwd.restOut
  have hrestT : ∀ a, a ∈ r'.2.2.1.pool.dom ↔ a = t := by
    intro a
    rw [hr'2]
    show a ∈ (p.2.r.2.2.1.pool.insert t _).dom ↔ a = t
    rw [FMap.dom_insert, hρ0]
    simp
  have hJ : ∀ (s : 𝔸) (zz : Y ⊕ A) (pp : Part 𝔸 W Fml),
      ((p.1.2.2.1.dropThr t).putOut t x g).out.val s = some (zz, pp) → Jr zz pp := by
    intro s zz pp hs
    have hsm : s ∈ ((p.1.2.2.1.dropThr t).putOut t x g).out.dom := FMap.mem_dom_of_eq_some hs
    rw [hdom] at hsm
    rw [Finset.mem_singleton.1 hsm] at hs
    have hs' : (p.1.2.2.1.out.insert t (x, g)).val t = some (zz, pp) := hs
    rw [FMap.val_insert_self] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    exact hJx
  refine ⟨(p.1.1, (p.1.2.1, (p.1.2.2.1.dropThr t).putOut t x g, p.1.2.2.2)),
    (p.1.1, (p.1.2.1, (p.1.2.2.1.dropThr t).dropTok t,
      ((p.1.2.2.2.1.setThr t (Tree.go c x) g).putTok t (p.1.2.2.1.tok.val t), g₁',
        p.1.2.2.2.2.2))),
    (p.2.r.1 ∪ N₁ ∪ supp (𝔸 := 𝔸) z₁.1, (p.1.2.2.1.dropThr t).putOut t x g, p.2.r.2.2), r',
    ⟨rfl, hstO, ⟨B₁, N₁, z₁, hF₁, hSt₁, hd₁, rfl, rfl⟩, hO₁, fun h => absurd hρ0 h⟩, htbl,
    ⟨rfl, _, _, _, _, _, B₂, N₂, lb₂, z₂, false, rfl, Prod.ext hr'1 rfl, hF₂, hmv₂, hMv₂,
      hfit₂, hd₂, hK, hO', hJ, hq'o, fun h => absurd hρ0 h, fun _ => hr'o⟩, rfl, hRd, rfl,
    hrestT⟩

theorem proof_s4b_fr {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {L₀ : List (RdL M sem E G F c τ Jr)} {p p' pn : RdL M sem E G F c τ Jr}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs) (hL₀ : L₀ ≠ [])
    (htp : t ∈ p.1.2.2.1.pool.dom) (he1 : p'.1.1 = p.1.1)
    (hRd : RoundAt M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t p'.1.1 u p'.1.2)
    (hpool : p'.1.2.2.1.pool = p.1.2.2.1.pool.erase t)
    (hok' : OLOk M sem own G F c τ Jr t p'.1 p'.2)
    (hrest : ∀ s, s ∈ p'.2.r.2.2.1.pool.dom ↔ s = t)
    (hRn : Rounds M sem (Env.liberal M sem E F) c (fun q => F q.env)
      (fun D => sumPost Set.univ (J D)) (fun _ => ∅) t ot G u
      ((L₀ ++ [p]).map Prod.fst ++ [pn.1]))
    (hpn : pn.1.2.2.1.pool.dom = {t}) (hpn0 : pn.2.r.2.2.1.pool = FMap.empty)
    (hJn : G ⊆ pn.1.1.D ∧
      Supports (↑pn.1.1.D : Set 𝔸) (Tree.ret pn.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (pn.1.1.x, pn.1.1.p) ∈ J pn.1.1.D)
    (hOL : OLOk M sem own G F c τ Jr t pn.1 pn.2) :
    S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p', pn]) rs := by
  have hold : (L₀ ++ [p]).map Prod.fst = L₀.map Prod.fst ++ [p.1] := by simp
  have hlast₀ : ∀ e ∈ L₀.map Prod.fst, t ∉ e.2.2.1.pool.dom := by
    intro e he
    apply hFr.colours.last e
    rw [hold, List.dropLast_concat]
    exact he
  have htpn : t ∈ pn.1.2.2.1.pool.dom := by
    rw [hpn]
    exact Finset.mem_singleton_self t
  have hpp : ∀ s, s ∈ p.1.2.2.1.pool.dom ↔ s ∈ p'.1.2.2.1.pool.dom ∨ s ∈ pn.1.2.2.1.pool.dom := by
    intro s
    rw [hpool, FMap.dom_erase, hpn, Finset.mem_erase, Finset.mem_singleton]
    by_cases hs : s = t
    · subst hs
      simp [htp]
    · simp [hs]
  have hpL : p ∈ L₀ ++ [p] := List.mem_append_right _ (List.mem_singleton_self p)
  have hnot : ¬ ∀ q ∈ L₀ ++ [p', pn], t ∉ q.1.2.2.1.pool.dom :=
    fun h => h pn proof_s4b_mem_b htpn
  have hnot₀ : ¬ ∀ q ∈ L₀ ++ [p], t ∉ q.1.2.2.1.pool.dom := fun h => h p hpL htp
  refine ⟨hFr.sdG, ⟨hRn.base, hRn.known, hRn.sound, hRn.tid, hRn.tok, fun e he => ?_⟩,
    ⟨fun e he => ?_, ?_, fun s hs => ?_⟩, ?_, fun q hq => ?_, fun L₁ L₂ x hL s => ?_, hFr.tin,
    fun q hq => ?_⟩
  ·
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    rcases List.mem_append.1 hq with hq | hq
    · exact hFr.rounds.rounds q.1 (List.mem_map_of_mem (List.mem_append_left _ hq))
    · rcases proof_s4b_mem2 hq with rfl | rfl
      · exact hRd
      · exact hRn.rounds _ (List.mem_append_right _ (List.mem_singleton_self _))
  ·
    simp only [List.map_append, List.map_cons, List.map_nil] at he
    rw [List.dropLast_append_cons] at he
    change e ∈ L₀.map Prod.fst ++ [p'.1] at he
    rcases List.mem_append.1 he with he | he
    · exact hlast₀ e he
    · obtain rfl := List.mem_singleton.1 he
      rw [hpool, FMap.dom_erase]
      exact Finset.notMem_erase t _
  ·
    have hap := hFr.colours.apart
    rw [hold, List.pairwise_append] at hap
    obtain ⟨h1, -, h3⟩ := hap
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.pairwise_append]
    refine ⟨h1, List.pairwise_pair.2 ?_, fun a ha b hb => ?_⟩
    · rw [hpool, FMap.dom_erase, hpn]
      exact Finset.disjoint_singleton_right.2 (Finset.notMem_erase t _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [hpool, FMap.dom_erase]
        exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
          (h3 a ha p.1 (List.mem_singleton_self _))
      · rw [hpn]
        exact Finset.disjoint_singleton_right.2 (hlast₀ a ha)
  ·
    rcases hFr.colours.cover s hs with ⟨e, he, hse⟩ | h
    · rw [hold] at he
      rcases List.mem_append.1 he with he | he
      · exact Or.inl ⟨e, by simp only [List.map_append]; exact List.mem_append_left _ he, hse⟩
      · obtain rfl := List.mem_singleton.1 he
        rcases (hpp s).1 hse with h | h
        · exact Or.inl ⟨p'.1, List.mem_map_of_mem proof_s4b_mem_a, h⟩
        · exact Or.inl ⟨pn.1, List.mem_map_of_mem proof_s4b_mem_b, h⟩
    · exact Or.inr h
  ·
    obtain ⟨p₀, hp₀, v, hv, hD, hr⟩ := hFr.head
    obtain ⟨a, L₀', rfl⟩ := List.exists_cons_of_ne_nil hL₀
    refine ⟨p₀, by simpa using hp₀, v, ?_, hD, hr⟩
    rcases hv with h | ⟨htl, -⟩
    · exact Or.inl h
    · simp at htl
  ·
    rcases List.mem_append.1 hq with hq | hq
    · exact hFr.i1 q (List.mem_append_left _ hq)
    · rcases proof_s4b_mem2 hq with rfl | rfl
      · exact hok'
      · exact hOL
  ·
    rcases proof_s4b_cut hL with ⟨L₃, rfl, rfl⟩ | ⟨-, _, _⟩ | ⟨-, hx, hL2⟩
    · have h := hFr.later L₁ (L₃ ++ [p]) x (by simp) s
      rw [h]
      simp only [hnot, hnot₀, and_false, or_false]
      constructor
      · rintro ⟨q, hq, hs⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact ⟨q, List.mem_append_left _ hq, hs⟩
        · obtain rfl := List.mem_singleton.1 hq
          rcases (hpp s).1 hs with h | h
          · exact ⟨p', proof_s4b_mem_a, h⟩
          · exact ⟨pn, proof_s4b_mem_b, h⟩
      · rintro ⟨q, hq, hs⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact ⟨q, List.mem_append_left _ hq, hs⟩
        · rcases proof_s4b_mem2 hq with rfl | rfl
          · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self p), (hpp s).2 (Or.inl hs)⟩
          · exact ⟨p, List.mem_append_right _ (List.mem_singleton_self p), (hpp s).2 (Or.inr hs)⟩
    · rename_i hx hL2
      rw [hx, hL2, hrest]
      simp only [hnot, and_false, or_false, List.mem_singleton, exists_eq_left, hpn,
        Finset.mem_singleton]
    · rw [hx, hL2, hpn0]
      simp only [FMap.dom_empty, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false,
        false_or, false_iff]
      rintro ⟨-, -, h⟩
      exact h pn proof_s4b_mem_b htpn
  ·
    rcases List.mem_append.1 hq with hq | hq
    · exact hFr.startJ q (List.mem_append_left _ hq)
    · rcases proof_s4b_mem2 hq with rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := hFr.startJ p hpL
        rw [← he1] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
      · exact hJn

theorem proof_s4b_begin (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {L₀ : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs) (hL₀ : L₀ ≠ [])
    {x' : A} {g : Part 𝔸 W Fml} (hpt : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g)) :
    ∃ p' pn : RdL M sem E G F c τ Jr,
      S4El own t .begin u u (L₀ ++ [p]) (L₀ ++ [p', pn]) ∧
      S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p', pn]) rs ∧
      (∀ q ∈ L₀ ++ [p'], t ∉ q.1.2.2.1.pool.dom) ∧ pn.1.2.2.1.pool.val t = some (c x', g) := by
  have hpL : p ∈ L₀ ++ [p] := List.mem_append_right _ (List.mem_singleton_self p)
  have htp : t ∈ p.1.2.2.1.pool.dom := FMap.mem_dom_of_eq_some hpt
  have hρ0 : p.2.r.2.2.1.pool = FMap.empty := by
    apply mfc_empty
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    rcases (hFr.later L₀ [] p rfl a).1 ha with ⟨p', hp', -⟩ | ⟨-, -, hn⟩
    · exact List.not_mem_nil hp'
    · exact hn p hpL htp
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  obtain ⟨-, -, hmid, hsup⟩ := hR.ret hFr.rounds.known hpt
  have hJx : Jr (Sum.inr x') g := H.jr u.1 _ g hFr.rounds.base hmid
  obtain ⟨e₁, e', r₁, r', hst, htbl, hmC, he1, hRd, hpool, hrest⟩ :=
    proof_s4b_round H hFr hpL hρ0 hpt hJx

  obtain ⟨O₁, hO₁r, hSt, hlz, hok₁⟩ := frRetLinkOk H t p.1 e₁ p.2 r₁ (hFr.i1 p hpL)
    (s4SafeOk H t ot u _ _ hFr p hpL) hst htbl

  obtain ⟨he', D, σr, σr', q, q', B, N, lb, z, acc, hr, hr', hF, hmv, hMv, hfit, hd, hK, hopq, hJ,
    ho, hkp, ho'⟩ := hmC
  obtain ⟨O', hO'r, hmvC, hok'⟩ := hlink H t e₁ e' O₁ D σr σr' q q' B N lb z acc
    (MFKC M sem E F c t) hK hok₁ he' (hO₁r.trans hr) hF hmv hMv hfit hd (hr' ▸ hopq)
    (fun l₀ hl _ => by
      obtain ⟨zz, p, o, rfl⟩ := hK
      cases hl with
      | cont _ _ _ h => exact (h : False).elim)
    (fun a p _ hlb => by
      obtain ⟨zz, p', o, rfl⟩ := hK
      cases hlb)
    hJ ho hkp ho'
  have hct : OLCt own t p.2 O' := ⟨O₁, hSt, by rw [hO₁r]; exact htbl, hlz, hmvC⟩
  have hrest' : ∀ s, s ∈ O'.r.2.2.1.pool.dom ↔ s = t := by
    rw [hO'r, ← hr']
    exact hrest

  obtain ⟨pn, hRn, hx, hpp, hDn, hon, h12, hOS, hOL⟩ := frBeginOk H t ot u (L₀ ++ [p]) rs hFr
    (s4TokOk sem M E own G F Jr J sd c τ t ot u _ _ hFr) p hpL x' g hpt
  have hpn : pn.1.2.2.1.pool.dom = {t} := by
    rw [h12]
    exact FMap.dom_single _ _
  have hpn0 : pn.2.r.2.2.1.pool = FMap.empty := by
    rw [hOS.real]
  have hJn : G ⊆ pn.1.1.D ∧
      Supports (↑pn.1.1.D : Set 𝔸) (Tree.ret pn.1.1.x : Tree (thrSigF 𝔸 Fml S).R A) ∧
      (pn.1.1.x, pn.1.1.p) ∈ J pn.1.1.D := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hDn]
      exact hFr.rounds.base
    · rw [hDn, hx]
      intro π hπ
      rw [Tree.smul_ret, hsup π hπ]
    · rw [hDn, hx, hpp]
      exact hmid
  refine ⟨(e', O'), pn, ⟨rfl, L₀, p, (e', O'), hL₀, rfl, he1, hct,
      Or.inr ⟨pn, rfl, hOS, hOL.fwd, x', g, hpt, hx, hpp, hDn, hon⟩⟩,
    proof_s4b_fr (p' := (e', O')) hFr hL₀ htp he1 hRd hpool hok' hrest' hRn hpn hpn0 hJn hOL,
    fun q hq => ?_, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · intro h
      apply hFr.colours.last q.1 _ h
      rw [List.map_append, List.map_singleton, List.dropLast_concat]
      exact List.mem_map_of_mem hq
    · obtain rfl := List.mem_singleton.1 hq
      change t ∉ e'.2.2.1.pool.dom
      rw [hpool, FMap.dom_erase]
      exact Finset.notMem_erase t _
  · rw [h12, ← hx, ← hpp]
    exact FMap.val_single_self _ _

theorem proof_s4b_silent (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {rs : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (q : (Env.goOn M sem E F (Tree.go c)).Q) (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml (Y ⊕ A))
    {x' x'' : A} (hsil : Tree.Silent c x' x'') (hnr : ∀ x₁, c x'' ≠ Tree.ret (Sum.inr x₁)) :
    ∀ {L₀ : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr} {g : Part 𝔸 W Fml},
      S4Fr M sem E own G F Jr J c τ sd t ot u (L₀ ++ [p]) rs → L₀ ≠ [] →
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g) →
      ∃ Ls₁ : List (RdL M sem E G F c τ Jr),
        S4Begs M sem E own G F Jr J c τ sd t ot u rs (L₀ ++ [p]) Ls₁ ∧
        S4Ready M sem E G F c τ Jr t Ls₁ q B N lb := by
  induction hsil with
  | refl x =>
    intro L₀ p g hFr hL₀ hpt
    obtain ⟨p', pn, hel, hfr, hno, hpn⟩ := proof_s4b_begin hlink H hFr hL₀ hpt
    refine ⟨L₀ ++ [p', pn], Relation.ReflTransGen.single ⟨hel, hfr⟩, ?_⟩
    intro p₂ hp₂ x₂ g₂ hpt₂
    have hp₂' := List.mem_of_mem_tail hp₂
    rcases List.mem_append.1 hp₂' with h | h
    · exact (hno p₂ (List.mem_append_left _ h) (FMap.mem_dom_of_eq_some hpt₂)).elim
    · rcases proof_s4b_mem2 h with rfl | rfl
      · exact (hno p₂ (List.mem_append_right _ (List.mem_singleton_self _))
          (FMap.mem_dom_of_eq_some hpt₂)).elim
      · rw [hpn] at hpt₂
        exact (hnr x₂ (Prod.mk.inj (Option.some.inj hpt₂)).1).elim
  | @step x x₁ _ h1 _ ih =>
    intro L₀ p g hFr hL₀ hpt
    obtain ⟨p', pn, hel, hfr, -, hpn⟩ := proof_s4b_begin hlink H hFr hL₀ hpt
    rw [h1] at hpn
    have e : L₀ ++ [p', pn] = (L₀ ++ [p']) ++ [pn] := by simp
    rw [e] at hfr hel
    obtain ⟨Ls₁, hbeg, hrdy⟩ := ih hnr hfr (by simp) hpn
    exact ⟨Ls₁, Relation.ReflTransGen.head ⟨hel, hfr⟩ hbeg, hrdy⟩

theorem proof_s4BegsFrOk (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr σr' q q' B N lb z l acc hat hI hF hmv hMv hfit' hd hJ ho hkp
    ho'
  by_cases hRdy : S4Ready M sem E G F c τ Jr t Ls q B N lb
  · exact ⟨Ls, Relation.ReflTransGen.refl, hRdy⟩
  obtain ⟨p, hp, x', g, hpt, l₀, σ₂', -, hbs⟩ : ∃ p ∈ Ls.tail, ∃ (x' : A) (g : Part 𝔸 W Fml),
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), g) ∧
      ∃ (l₀ : MvLbl 𝔸 W Fml Y) (σ₂' : Cfg 𝔸 S W Fml Y), LRel NoRes lb l₀ ∧
        BStep M sem q.1 t B N l₀ σ₂' := by
    by_contra hne
    exact hRdy fun p hp x' g hpt l₀ σ₂' hl hbs => hne ⟨p, hp, x', g, hpt, l₀, σ₂', hl, hbs⟩
  have hFr := hI.toS4Fr
  have hpL : p ∈ Ls := List.mem_of_mem_tail hp
  have hne : Ls ≠ [] := List.ne_nil_of_mem hpL
  have hLs : Ls = Ls.dropLast ++ [Ls.getLast hne] := (List.dropLast_append_getLast hne).symm
  have htp : t ∈ p.1.2.2.1.pool.dom := FMap.mem_dom_of_eq_some hpt

  have hpl : p = Ls.getLast hne := by
    rw [hLs] at hpL
    rcases List.mem_append.1 hpL with h | h
    · refine (hFr.colours.last p.1 ?_ htp).elim
      rw [hLs, List.map_append, List.map_singleton, List.dropLast_concat]
      exact List.mem_map_of_mem h
    · exact List.mem_singleton.1 h
  have hL₀ : Ls.dropLast ≠ [] := by
    intro h0
    rw [hLs, h0] at hp
    exact List.not_mem_nil hp

  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  obtain ⟨hut, -, -, -⟩ := hR.ret hFr.rounds.known hpt
  obtain ⟨T, pT, hqT, hTne⟩ := proof_s4b_bstep_tree hbs
  obtain ⟨p₀, hp₀, v, hv, -, hr⟩ := hFr.head
  have hqv : q = v.2.2 := congrArg Prod.snd hr
  have hq1 : q = p₀.1.2.2.2 := by
    rcases hv with rfl | ⟨-, -, hst⟩
    · exact hqv
    · exact hqv.trans (estep_q hst)
  have hR₀ := hFr.rounds.rounds p₀.1 (List.mem_map_of_mem (List.mem_of_mem_head? hp₀))
  have hu' : u.2.1.pool.val t = some (T, pT) := frel_rest_thr hR₀.rel (by rw [← hq1]; exact hqT)
  rw [hut] at hu'
  have hdag : Tree.dagger c x' ≠ ⊥ := by
    rw [(Prod.mk.inj (Option.some.inj hu')).1]
    exact hTne
  obtain ⟨x'', hsil, hnr, -⟩ := Tree.dagger_ne_bot hdag
  rw [hpl] at hpt
  rw [hLs] at hFr ⊢
  exact proof_s4b_silent hlink H q B N lb hsil hnr hFr hL₀ hpt

end

end SSA.V7f394f5c.SC.Pool

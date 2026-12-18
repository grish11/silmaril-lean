module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KLinkMv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt.start)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp.round PreKn.keep)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd olStart roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_sdSys_move_lift {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    {acc : Bool} (h : (sys M sem L).move a acc b) (PL PT : Finset 𝔸) :
    ∃ PL' PT' : Finset 𝔸, (sdSys M sem L).move (a, PL, PT) acc (b, PL', PT') := by
  classical
  exact ⟨PL.filter fun ℓ => b.2.1.lk.val ℓ = a.2.1.lk.val ℓ,
    PT.filter fun x => b.2.1.th.val x = a.2.1.th.val x, h,
    fun _ => Finset.mem_filter, fun _ => Finset.mem_filter⟩

theorem proof_sdSys_chain_lift {L : SSA.Pool.Env 𝔸 W Fml X}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : Relation.ReflTransGen (fun u v => (sys M sem L).move u false v ∧ P u v) a b)
    (PL PT : Finset 𝔸) :
    ∃ PL' PT' : Finset 𝔸, Relation.ReflTransGen
      (fun u v => (sdSys M sem L).move u false v ∧ P u.1 v.1) (a, PL, PT) (b, PL', PT') := by
  induction h with
  | refl => exact ⟨PL, PT, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    obtain ⟨PL₁, PT₁, hr⟩ := ih
    obtain ⟨PL₂, PT₂, hm⟩ := proof_sdSys_move_lift hbc.1 PL₁ PT₁
    exact ⟨PL₂, PT₂, hr.tail ⟨hm, hbc.2⟩⟩

theorem proof_sdSys_chain_reach {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → Prop}
    {a b : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun u v => (sdSys M sem L).move u false v ∧ P u.1 v.1) a b) :
    (sdSys M sem L).Reach a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inr ⟨false, hbc.1⟩)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_frLinkMvOk : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t e e' O D σr σr' q q' B N lb z acc K hK hok he1 hOr hfit hmv hMove hfits hdis hopq
    hcopy hstop hjr hout hpl hpl'

  have hfw := hok.fwd
  rw [hOr] at hfw
  have hfree := hok.free
  obtain ⟨θ', pre', gh', x', s, l', hm, hst, hch, hag, hat', hrec⟩ :=
    (H.s3 (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F) Jr).2
      (FwdHyp.round H.fwd) O.θ O.pre O.gh O.x D σr σr' q q' B N lb z O.l acc hfw hfit hmv
      hMove hfits hdis
      (fun l₀ hr hbs => ⟨hcopy l₀ hr hbs, by rw [hfree]; exact Finset.disjoint_empty_right _⟩)
      (fun _ _ _ _ => by rw [hfree]; exact Finset.disjoint_empty_right _)
      hstop hjr hout hpl hpl'

  obtain ⟨PL₁, PT₁, hsm⟩ := proof_sdSys_move_lift hm O.PL O.PT
  obtain ⟨PL', PT', hsch⟩ := proof_sdSys_chain_lift hch PL₁ PT₁

  let O' : OLRd M sem E G F c τ Jr :=
    { θ := θ', pre := pre', gh := gh', x := x', r := (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q'),
      l := l', PL := PL', PT := PT', sn := O.sn }
  have hDl : e.1.D ⊆ O.l.1 := sdReach_known_sub hok.run
  have hll : O.l.1 ⊆ l'.1 :=
    (sysMove_known_sub hm).trans (sdReach_known_sub (L := Env.lazyOf M sem
      (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))
      (proof_sdSys_chain_reach hsch))
  have hrD : O.r.1 = D := by rw [hOr]
  have hDr : D ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨O', rfl, ?_, ?_⟩

  · refine ⟨hok.fwd, hat', ⟨D, σr, σr', q, q', B, N, lb, z, acc, (s, PL₁, PT₁), hOr, rfl, hfit,
      hmv, hMove, hfits, hdis, hK, hsm, hst, hsch, hrec⟩, rfl, ?_⟩
    rw [hrD]
    exact hag

  · have hst' : olStart M sem G F c τ Jr t e'.1 O'.sn = olStart M sem G F c τ Jr t e.1 O.sn := by
      rw [he1]
    have hag' : ∀ a ∈ e.1.D, θ' a = a := fun a ha => by
      have hθa : O.θ a = a := hok.fixD a ha
      have haD : a ∈ D := hrD ▸ hok.startD ha
      rw [hag a haD (by rw [hθa]; exact hDl ha), hθa]
    refine
      { real := hopq
        fwd := hat'
        run := ?_
        free := ?_
        fixD := fun a ha => by rw [he1] at ha; exact hag' a ha
        startD := by rw [he1]; exact (hrD ▸ hok.startD).trans hDr
        snD := by rw [he1]; exact hok.snD
        start := by rw [he1]; exact hok.start
        fit0 := by rw [he1]; exact hok.fit0
        preKn := ?_ }
    · rw [hst']
      exact (Relation.ReflTransGen.tail hok.run (Or.inr ⟨acc, hsm⟩)).trans
        (proof_sdSys_chain_reach hsch)
    · obtain ⟨ρ, B', gB, -, -, -, -, hr2⟩ := hopq
      have henv := hat'.env
      show x'.env.free = ∅
      rw [henv]
      have hq : q' = (ρ, e'.2.2.2.2.1, LibSt.start S Y gB
          ((B', gB, e'.2.2.2.2.2) : (Env.roundEnv M sem E F).Q)) := hr2
      subst hq
      exact Finset.map_empty _
    · have hkn := hok.preKn
      rw [hrD] at hkn
      exact (PreKn.keep hkn (PreLink.mono_dr Finset.inter_subset_left hrec.link) hag hDr hll).1

end

end SSA.V7f394f5c.SC.Pool

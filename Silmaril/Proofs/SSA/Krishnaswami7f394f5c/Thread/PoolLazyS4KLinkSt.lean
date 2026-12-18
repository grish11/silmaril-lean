module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPre.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KLinkSt
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp.round PreKn.keep PreLink.refl)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd olStart roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] {β : Type u}

theorem proof_mem_fmapDiff {m m' : FMap 𝔸 β} {a : 𝔸} :
    a ∈ fmapDiff m m' ↔ m'.val a ≠ m.val a := by
  classical
  unfold fmapDiff
  rw [Finset.mem_filter]
  constructor
  · intro h
    convert h.2
  · intro h
    refine ⟨?_, by convert h⟩
    rcases hm : m.val a with _ | b
    · rcases hm' : m'.val a with _ | b'
      · rw [hm, hm'] at h; exact absurd rfl h
      · exact Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hm')
    · exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hm)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_sdReach_known_sub {L : SSA.Pool.Env 𝔸 W Fml X}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).Reach v v') : v.1.1 ⊆ v'.1.1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ ht ih =>
    rcases ht with hs | ⟨b, hm⟩
    · exact ih.trans (sysStep_known_sub hs.1)
    · exact ih.trans (sysMove_known_sub hm.1)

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

theorem proof_frLinkStOk : FrLinkStOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t s e e' O r' hok he1 hstep hdat hopq hne hsafe hout

  obtain ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩ := hdat
  have hcopy : CopyKept O.θ O.pre O.x O.r.2.1 r'.2.1 :=
    copyKept_of_step (FwdAt.toFwdAtW hok.fwd) hne hSt

  obtain ⟨θ', gh', l', hl, hlenv, hag, hat'⟩ :=
    (H.s3 (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F) Jr).1
      (FwdHyp.round H.fwd) O.θ O.pre O.gh O.x O.r r' O.l hok.fwd hstep hcopy hsafe hout

  let O' : OLRd M sem E G F c τ Jr :=
    { θ := θ', pre := O.pre, gh := gh', x := O.x, r := r', l := l',
      PL := O.PL ∪ fmapDiff O.l.2.1.lk l'.2.1.lk,
      PT := O.PT ∪ fmapDiff O.l.2.1.th l'.2.1.th, sn := O.sn }
  have hsd : (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F))).step (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT) := by
    refine ⟨hl, fun ℓ => ?_, fun a => ?_⟩
    · show ℓ ∈ O.PL ∪ fmapDiff O.l.2.1.lk l'.2.1.lk ↔ _
      rw [Finset.mem_union, proof_mem_fmapDiff]
    · show a ∈ O.PT ∪ fmapDiff O.l.2.1.th l'.2.1.th ↔ _
      rw [Finset.mem_union, proof_mem_fmapDiff]
  have hrr : O.r.1 ⊆ r'.1 := sysStep_known_sub hstep
  have hll : O.l.1 ⊆ l'.1 := sysStep_known_sub hl
  have hDl : e.1.D ⊆ O.l.1 := proof_sdReach_known_sub hok.run
  refine ⟨O', rfl, ?_, ?_⟩

  · exact ⟨hok.fwd, hat', ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩, hcopy, hsd, hlenv, rfl, rfl,
      rfl, hag⟩

  · have hst' : olStart M sem G F c τ Jr t e'.1 O'.sn = olStart M sem G F c τ Jr t e.1 O.sn := by
      rw [he1]
    refine
      { real := hopq
        fwd := hat'
        run := ?_
        free := hok.free
        fixD := fun a ha => ?_
        startD := by rw [he1]; exact hok.startD.trans hrr
        snD := by rw [he1]; exact hok.snD
        start := by rw [he1]; exact hok.start
        fit0 := by rw [he1]; exact hok.fit0
        preKn := (PreKn.keep (start := False) hok.preKn PreLink.refl hag hrr hll).1 }
    · rw [hst']
      exact Relation.ReflTransGen.tail hok.run (Or.inl hsd)
    · rw [he1] at ha
      have hθa : O.θ a = a := hok.fixD a ha
      show θ' a = a
      rw [hag a (hok.startD ha) (by rw [hθa]; exact hDl ha), hθa]

end

end SSA.V7f394f5c.SC.Pool

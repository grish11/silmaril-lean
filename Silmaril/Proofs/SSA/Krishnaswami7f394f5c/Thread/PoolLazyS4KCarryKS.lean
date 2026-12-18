module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopy.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryKS
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt.start)
open _root_.SSA.V76b54c82.SC.Pool (roundEnv_liberal_part_start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF slotOwn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_bigJoin_sub_env {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {a b x y : Part 𝔸 W Fml} {s : Finset (Slot 𝔸)}
    (hs : Slot.env ∈ s) (hab : Sub a b) (hx : BigJoin (σ.part a) s x)
    (hy : BigJoin (σ.part b) s y) : Sub x y := by
  obtain ⟨d, hd⟩ := hab
  obtain ⟨rx, hrx, hjx⟩ := hx.take hs
  obtain ⟨ry, hry, hjy⟩ := hy.take hs
  have hr : BigJoin (σ.part a) (s.erase Slot.env) ry := by
    refine hry.congr fun i hi => ?_
    have hne : i ≠ Slot.env := Finset.ne_of_mem_erase hi
    cases i with
    | env => exact absurd rfl hne
    | _ => rfl
  obtain rfl := hrx.func hr
  have hjx' : Join a rx x := hjx
  have hjy' : Join b rx y := hjy
  obtain ⟨u, hu, hdu⟩ := join_assoc hd hjy'
  obtain rfl := join_func hu hjx'
  exact ⟨d, hdu⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_s4EnvStageOk (hB : S4OwnBackOk (Y := Y) M sem own)
    (hK : S4EnvLaterOk M sem E own G F Jr J sd c τ) :
    S4EnvStageOk M sem E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr hTk hRc pi hpi g hg
  obtain ⟨p, hp, v, hv, -, hrv⟩ := hFr.head
  cases Ls with
  | nil => simp at hpi
  | cons p0 Ls' =>
    have hp0 : p = p0 := by simpa using hp.symm
    subst hp0
    have hne : Ls' ≠ [] := List.ne_nil_of_mem hpi
    have hv' : v = p.1.2 := by
      rcases hv with h | ⟨h, -⟩
      · exact h
      · exact absurd h hne
    subst hv'
    have hpL : p ∈ p :: Ls' := List.mem_cons_self
    have hO := hFr.i1 p hpL
    obtain ⟨ρ, B, gB, -, hgB, -, hpool, hrest⟩ := hO.real

    have hEnv : r.2.2.2.2 = p.1.2.2.2.2.2 := by rw [hrv]
    obtain ⟨k, -, hk⟩ := hgB.take Cfg.env_mem_slots
    have hk' : Join ((Env.liberal M sem E F).part r.2.2.2.2) k gB := by rw [hEnv]; exact hk
    have hsubE : Sub ((Env.liberal M sem E F).part r.2.2.2.2) gB := Sub.of_join_left hk'

    obtain ⟨g₀, hg₀⟩ := hO.fwd.toFwdAtW.ownProd
    have hb := hB hO.fwd.toFwdAtW g₀ hg₀
    have hL : p.2.r.2.2.2.2 = LibSt.start S Y gB ((B, gB, p.1.2.2.2.2.2) :
        (Env.roundEnv M sem E F).Q) := by rw [hrest]
    have hpool' : p.2.r.2.1 = r.2.1 := by rw [hpool, hrv]
    have hb' : BigJoin (r.2.1.part gB) (r.2.1.slots.filter fun i => slotOwn i)
        (p.2.θ⁻¹ • g₀) := by
      have hgL : (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
          p.2.r.2.2.2.2 = gB := by
        rw [hL]; exact roundEnv_liberal_part_start F gB B _
      have h := hb
      rw [hgL, hpool'] at h
      exact h
    have hs : Slot.env ∈ r.2.1.slots.filter fun i => slotOwn i :=
      Finset.mem_filter.2 ⟨Cfg.env_mem_slots, rfl⟩
    have hsub : Sub g (p.2.θ⁻¹ • g₀) := proof_bigJoin_sub_env hs hsubE hg hb'
    exact hsub.trans (hK t ot u (p :: Ls') r hFr hTk hRc [] Ls' p rfl pi hpi _ hb)

end

end SSA.V7f394f5c.SC.Pool

module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_resume_move_cont_shape {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop} {t : 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {q : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q}
    {acc : Bool} {r : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (hdom : σ.out.dom = {t})
    (h : (sys M sem (E₀.resume M sem d F₀)).move (D, σ, q) acc r)
    (hr : r.2.1.out = FMap.empty) :
    ∃ (x : Z) (p g₁' : Part 𝔸 W Fml),
      σ.out.val t = some (x, p) ∧
      BigJoin (((q.1.setThr t (d x) p).putTok t (σ.tok.val t)).part (E₀.part q.2.2))
        ((q.1.setThr t (d x) p).putTok t (σ.tok.val t)).slots g₁' ∧
      r.2 = ((σ.dropOut t).dropTok t, (q.1.setThr t (d x) p).putTok t (σ.tok.val t), g₁', q.2.2) := by
  have hne : σ.out ≠ FMap.empty := fun e => by
    have : t ∈ σ.out.dom := by rw [hdom]; exact Finset.mem_singleton_self t
    rw [e] at this; simp at this
  obtain ⟨σ₂, g₁, q₀⟩ := q
  cases h with
  | @mk _ _ σ' _ q' B N l z hfit hmv hMove hfits hdisj =>
    obtain ⟨σ₂', g₁'', q₀'⟩ := q'
    simp only at hr
    cases hMove with
    | quiet _ => exact (hne hr).elim
    | node _ _ => exact (hne hr).elim
    | @cont _ s x p p' hout hj hj' =>
      have hs : s = t := by
        have : s ∈ σ.out.dom := FMap.mem_dom_of_eq_some hout
        rw [hdom] at this; exact Finset.mem_singleton.1 this
      subst hs
      rcases hmv with ⟨hrs, _⟩ | ⟨l₀, hl, _⟩
      · cases hrs with
        | thr hl _ => exact hl.not_cont.elim
        | resume _ _ hbj => exact ⟨x, p, _, hout, hbj, rfl⟩
      · exact hl.not_cont.elim

theorem proof_contDetOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : ContDetOk M sem Y Z := by
  intro E₀ d F₀ t v r₁ r₂ D acc₁ acc₂ hdom h₁ h₂ hr₁ hr₂
  obtain ⟨D₀, σ, q⟩ := v
  obtain ⟨x₁, p₁, g₁, ho₁, hb₁, e₁⟩ := proof_resume_move_cont_shape hdom h₁ hr₁
  obtain ⟨x₂, p₂, g₂, ho₂, hb₂, e₂⟩ := proof_resume_move_cont_shape hdom h₂ hr₂
  rw [ho₁] at ho₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho₂)
  rw [e₁, e₂, BigJoin.func hb₁ hb₂]

end

end SSA.V76b54c82.SC.Pool

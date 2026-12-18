module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdOut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwo_round_dom {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) : σ.out.dom = σr.out.dom := by
  ext t
  rw [FMap.mem_dom_iff, FMap.mem_dom_iff, h.out t]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hb
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, by rw [he]; rfl⟩

theorem proof_fwo_round_card {τz : Zr → Z} {θ : FinPerm 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {σ : Cfg 𝔸 S W Fml Z} (h : RoundPool τz (θ • σr) σ) : σ.out.dom.card = σr.out.dom.card := by
  rw [proof_fwo_round_dom h, Cfg.smul_out, FMap.smul_dom, Finset.card_map]

theorem proof_fwo_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {acc : Bool} (h : (sys M sem E).move a acc b) :
    b.2.1.out = a.2.1.out ∨ b.2.1.out.dom.card < a.2.1.out.dom.card := by
  obtain ⟨-, -, hm, -, -⟩ := h
  cases hm with
  | quiet _ => exact Or.inl rfl
  | node _ _ => exact Or.inl rfl
  | cont ho _ _ =>
    right
    exact Finset.card_erase_lt_of_mem (FMap.mem_dom_of_eq_some ho)

theorem proof_fwo_move_le {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {acc : Bool} (h : (sys M sem E).move a acc b) :
    b.2.1.out.dom.card ≤ a.2.1.out.dom.card := by
  rcases proof_fwo_move h with e | e
  · rw [e]
  · exact e.le

theorem proof_fwo_chain_le {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E).move a false b) a b) :
    b.2.1.out.dom.card ≤ a.2.1.out.dom.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hm ih => exact (proof_fwo_move_le hm).trans ih

theorem proof_fwo_chain_kept {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E).move a false b) a b)
    (hc : b.2.1.out.dom.card = a.2.1.out.dom.card) :
    Relation.ReflTransGen
      (fun a b => (sys M sem E).move a false b ∧ b.2.1.out = a.2.1.out) a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hm hr ih =>
    have h1 := proof_fwo_chain_le hr
    have h2 := proof_fwo_move_le hm
    have hc' := le_antisymm h1 (by omega)
    rcases proof_fwo_move hm with e | e
    · exact Relation.ReflTransGen.head ⟨hm, e⟩ (ih hc')
    · omega

theorem proof_fwd_out_kept {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hmv : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s)
    (hrest : Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l')
    (hout : r'.2.1.out = r.2.1.out) :
    s.2.1.out = l.2.1.out ∧
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
          b.2.1.out = a.2.1.out) s l' := by
  have hl := proof_fwo_round_card hat.round
  have hl' := proof_fwo_round_card hat'.round
  rw [hout] at hl'
  have h1 := proof_fwo_chain_le hrest
  have h2 := proof_fwo_move_le hmv
  rcases proof_fwo_move hmv with e | e
  · exact ⟨e, proof_fwo_chain_kept hrest (by omega)⟩
  · omega

end

end SSA.V76b54c82.SC.Pool

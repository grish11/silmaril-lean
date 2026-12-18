module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KPre
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V76b54c82.SC.Pool (PreKn PreKn.keep PreLink PreLink.refl)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_sysStep_known_sub {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).step a b) : a.1 ⊆ b.1 := by
  cases h with
  | mk _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_sysMove_known_sub {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    {acc : Bool} (h : (sys M sem L).move a acc b) : a.1 ⊆ b.1 := by
  cases h with
  | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left

theorem proof_sysMoves_known_sub {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem L).move a false b) a b) : a.1 ⊆ b.1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hm ih => exact ih.trans (proof_sysMove_known_sub hm)

theorem proof_stTrK_preLink {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {Dr Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} {acc : Bool}
    {ek : Prop} (h : MvRec M sem E F d θ pre x θ' pre' x' start Dr Dl q q' B N lb acc ek) :
    PreLink θ pre pre' start Dr Dl := (PreLink.mono_dr Finset.inter_subset_left h.link)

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

theorem proof_s4DkPreOk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hk : PreKn θ pre r.1 l.1 := ctx.inv.preKn
  rcases ctx.st with ⟨-, hθ, hpre, -, hr, hl⟩ | ⟨-, hsr, hsl, -, hpre, -, hag⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, -, hm, -, hms, hag, hlk⟩
  · subst hθ hpre hr hl
    exact hk
  · subst hpre
    exact (PreKn.keep (start := False) hk PreLink.refl hag (proof_sysStep_known_sub hsr)
      (proof_sysStep_known_sub hsl)).1
  · subst hr hr'
    have hll : l.1 ⊆ l'.1 := (proof_sysMove_known_sub hm).trans
      (proof_sysMoves_known_sub (Relation.ReflTransGen.mono (fun a b hab => hab.1) _ _ hms))
    exact (PreKn.keep hk (proof_stTrK_preLink hlk) hag
      (Finset.subset_union_left.trans Finset.subset_union_left) hll).1

end

end SSA.V7f394f5c.SC.Pool

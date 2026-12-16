module

public import Silmaril.SSA.SpawnLaws.Residual.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Bounds
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Actions
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Drain
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Open
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Sequence
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Join
import Silmaril.Proofs.SSA.SpawnLaws.Residual.Terms

/-! # Live residual threads in Neel Krishnaswami’s SSA calculus -/

public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Machine

universe u

variable {S : ActSig.{u}} {X Y Z : Type u} {c : Tree S.R X} {A : S.Act → Prop}
  {P : X → Prop} {Q : Y → Prop}

/-- An immediate return obeys the leaf bound. -/
theorem bounds_ret {x : X} (px : P x) : Bounds A P (Tree.ret x) :=
  Proofs.bounds_ret px

/-- Read the leaf bound at a return. -/
theorem bounds_leaf {x : X} (b : Bounds A P (Tree.ret x)) : P x :=
  Proofs.bounds_leaf b

/-- Inspect the current action and each possible continuation. -/
theorem bounds_node {a : S.Act} {κ : S.R a → Tree S.R X} (b : Bounds A P (_root_.SSA.Tree.node a κ)) :
    A a ∧ ∀ r, Bounds A P (κ r) :=
  Proofs.bounds_node b

/-- Forget the return bound. -/
theorem bounds_acts (b : Bounds A P c) : Acts A c :=
  Proofs.bounds_acts b

/-- Add a trivial return bound. -/
theorem bounds_of_acts (b : Acts A c) : Bounds A (fun _ => True) c :=
  Proofs.bounds_of_acts b

/-- Only leaves of the prefix need bounded continuations. -/
theorem bounds_bind {k : X → Tree S.R Y} (b : Bounds A P c)
    (hk : ∀ x, P x → Bounds A Q (k x)) : Bounds A Q (c.bind k) :=
  Proofs.bounds_bind b hk

/-- A bounded composite bounds the prefix and each reachable continuation. -/
theorem bounds_prefix {k : X → Tree S.R Y} (h : Acts A (c.bind k)) :
    Bounds A (fun x => Acts A (k x)) c :=
  Proofs.bounds_prefix h

/-- Weaken the return bound. -/
theorem bounds_mono {P' : X → Prop} (b : Bounds A P c) (h : ∀ x, P x → P' x) : Bounds A P' c :=
  Proofs.bounds_mono b h

/-- Loop paths retain a bound on each back edge and final exit. -/
theorem bounds_dagger {d : X → Tree S.R (Y ⊕ X)}
    (hd : ∀ x, P x → Bounds A (Sum.elim Q P) (d x)) {x : X} (hx : P x) :
    Bounds A Q (Tree.dagger d x) :=
  Proofs.bounds_dagger hd hx

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched) (ch : A s.ch)

include ch in
/-- Each return of an interleaving obeys both leaf bounds. -/
theorem bounds_inter {d : Tree S.R Y} (hc : Bounds A P c) (hd : Bounds A Q d) :
    Bounds A (fun p => P p.1 ∧ Q p.2) (s.inter c d) :=
  Proofs.bounds_inter s ch hc hd

variable {t : Tree S.R (X × Th 𝔸 S)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Closing checks the actions of precisely the returned threads. -/
theorem bounds_close : Acts A (Sched.close t) ↔ Bounds A (fun p => Acts A p.2.1) t :=
  Proofs.bounds_close

include ch in
/-- Sequencing preserves the closed action bound. -/
theorem acts_seq {k : X → Tree S.R (Y × Th 𝔸 S)}
    (ht : Acts A (Sched.close t)) (hk : ∀ x, Acts A (Sched.close (k x))) :
    Acts A (Sched.close (s.seqS t k)) :=
  Proofs.acts_seq s ch ht hk

include ch in
/-- Joining preserves the closed action bound. -/
theorem acts_join {d : Tree S.R (Y × Th 𝔸 S)}
    (ht : Acts A (Sched.close t)) (hd : Acts A (Sched.close d)) :
    Acts A (Sched.close (s.joinP t d)) :=
  Proofs.acts_join s ch ht hd

include ch in
/-- Spawning at a back edge preserves the closed action bound. -/
theorem acts_iter {d : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} (hd : ∀ x, Acts A (Sched.close (d x)))
    (p : X × Th 𝔸 S) (hp : Acts A p.2.1) : Acts A (Sched.close (s.iterS d p)) :=
  Proofs.acts_iter s ch hd p hp

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit
open scoped Pointwise

section Drain

variable {t : I.Th} {v : W}

omit [Infinite 𝔸] in
/-- The empty child postcondition needs no names. -/
theorem empty_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (thPost 𝔸 W ∅) :=
  Proofs.empty_support

/-- Draining is precisely the ordinary triple with an empty exit part. -/
theorem drains_iff : Drains I t v ↔ I.M.Triple t.1 {v} (thPost 𝔸 W ∅) :=
  Proofs.drains_iff

/-- The guarantee survives permutation of names. -/
theorem drains_smul (hE : I.mach.Equivariant) (ht : Drains I t v) (π : FinPerm 𝔸) :
    Drains I (π • t) (π • v) :=
  Proofs.drains_smul hE ht π

/-- The residual postcondition needs no additional names. -/
theorem residual_support (hE : I.mach.Equivariant) {X : Type} [Nominal 𝔸 X] {Q : Set (X × W)}
    {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) Q) : Supports (↑D : Set 𝔸) (residualPost I Q) :=
  Proofs.residual_support hE hs

end Drain

/-- Every action of a closed local region is local, even with arbitrary spawning loops. -/
theorem all_local {t : STm I Γ l} (n : LocalThreads t) (γ : I.env Γ) :
    Acts (LocalChoice I) (Sched.close (t.den γ)) :=
  Proofs.all_local n γ

section Open

variable {X : Type} [Nominal 𝔸 X] {c : I.T (X × I.Th)} {Q : Set (X × W)} {v : W} {D : Finset 𝔸}

/-- Strengthen safety with a permutation-stable locality and draining guarantee. -/
theorem safe_residual (hE : I.mach.Equivariant)
    (loc : ∀ π : FinPerm 𝔸, Acts (LocalChoice I) (Sched.close (π • c)))
    (h : I.M.Safe {emp} D c v (spawnPost I.M {emp} fun _ => Q)) :
    I.M.Safe {emp} D c v (fun _ => residualPost I Q) :=
  Proofs.safe_residual hE loc h

end Open

/-- An open region satisfies a nominal triple on both its exit value and its live child. -/
theorem open_thread (hE : I.mach.Equivariant) {t : STm I Γ l} {P : Assn I Γ} {L : LTyR I Γ l}
    (n : LocalThreads t) (v : ValidS L t P) (γ : I.env Γ) :
    I.M.Thread I.TAct (t.den γ) (P.sat γ) (residualPost I (L.post γ)) :=
  Proofs.open_thread hE n v γ

section Sequence

variable {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {c : I.T X} {d : I.T Y}
  {P P' : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s : Finset 𝔸}

/-- Treat a residual as a thread on its own part. -/
theorem child_thread {v : W} {r : I.Th} (l : Acts (LocalChoice I) r.1) (h : Drains I r v) :
    I.M.Thread I.TAct r.1 {v} (thPost 𝔸 W ∅) :=
  Proofs.child_thread l h

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I)

include hE hI hW progress

/-- Run the local thread first, with a common continuation. -/
theorem inter_first_left (hc : I.M.Thread I.TAct c P Q) (hd : I.M.Thread I.TAct d P' Q')
    (loc : Acts (LocalChoice I) c) {k : X × Y → I.T Z} (sk : FunSupports (↑s : Set 𝔸) k) :
    I.M.Agree ((I.sch.inter c d).bind k) (c.bind fun x => d.bind fun y => k (x, y)) (star P P') :=
  Proofs.inter_first_left hE hI hW progress hc hd loc sk

/-- Run the local thread first, with a common continuation. -/
theorem inter_first_right (hc : I.M.Thread I.TAct c P Q) (hd : I.M.Thread I.TAct d P' Q')
    (loc : Acts (LocalChoice I) d) {k : X × Y → I.T Z} (sk : FunSupports (↑s : Set 𝔸) k) :
    I.M.Agree ((I.sch.inter c d).bind k) (d.bind fun y => c.bind fun x => k (x, y)) (star P P') :=
  Proofs.inter_first_right hE hI hW progress hc hd loc sk

/-- Finish the child before the continuation without changing closed observations. -/
theorem agree_close_seq {a : I.T (X × I.Th)} {b : X → I.T (Y × I.Th)}
    (ta : I.M.Thread I.TAct a P (residualPost I Q))
    (tb : ∀ x, I.M.Thread I.TAct (Sched.close (b x)) {h | (x, h) ∈ Q} Q')
    (sb : FunSupports (↑s : Set 𝔸) b) :
    I.M.Agree (Sched.close (I.sch.seqS a b)) ((Sched.close a).bind fun x => Sched.close (b x)) P :=
  Proofs.agree_close_seq hE hI hW progress ta tb sb

end Sequence

section Join

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {a : I.T (X × I.Th)} {b : I.T (Y × I.Th)}
  {P F : Set W} {Q : Set (X × W)} {U : Set (Y × W)}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I)

include hE hI hW progress

/-- Each input may return a live child. Finish the closed inputs left to right. -/
theorem agree_close_join (ta : I.M.Thread I.TAct a P (residualPost I Q))
    (tb : I.M.Thread I.TAct b F (residualPost I U))
    (la : Acts (LocalChoice I) a) (lb : Acts (LocalChoice I) b)
    {D : Finset 𝔸} (sf : Supports (↑D : Set 𝔸) F) :
    I.M.Agree (Sched.close (I.sch.joinP a b))
      ((Sched.close a).bind fun x => (Sched.close b).bind fun y => Tree.ret (x, y)) (star P F) :=
  Proofs.agree_close_join hE hI hW progress ta tb la lb sf

end Join

section Terms

variable {A B : S.Ty} {L : LTyR I Γ l} {P F : Assn I Γ} {φ : Fx}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (progress : Progress I)

/-- A spawn-free term also has spawn-free loop bodies. -/
theorem joinedLoops_of_effect {t : STm I Γ l} (h : maySpawn t = false) : JoinedLoops t :=
  Proofs.joinedLoops_of_effect h

include hE in
/-- The closed region gives a thread on the original memory postcondition. -/
theorem all_thread {s : STm I Γ l} (n : LocalThreads s) (v : ValidS L s P) (γ : I.env Γ) :
    I.M.Thread I.TAct (Sched.close (s.den γ)) (P.sat γ) (L.post γ) :=
  Proofs.all_thread hE n v γ

include hE hI hW progress

/-- Closing distributes over arbitrary valid local sequences up to agreement. -/
theorem agree_seq_terms {a : STm I Γ (.arr A)} {b : STm I (A :: Γ) l} {Q : Assn I (A :: Γ)}
    (na : LocalThreads a) (nb : LocalThreads b) (va : ValidS (.arr A Q φ) a P)
    (vb : ValidS L.wk b Q) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.seq a b).den γ))
      ((Sched.close (a.den γ)).bind fun x => Sched.close (b.den (γ, x))) (P.sat γ) :=
  Proofs.agree_seq_terms hE hI hW progress na nb va vb γ

/-- Close both join inputs before interleaving them and entering the continuation. -/
theorem agree_par_terms {a : STm I Γ (.arr A)} {b : STm I Γ (.arr B)}
    {k : STm I (B :: A :: Γ) l} {P₁ P₂ : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {φ₁ φ₂ : Fx} (na : LocalThreads a) (nb : LocalThreads b) (nk : LocalThreads k)
    (va : ValidS (.arr A Q₁ φ₁) a P₁) (vb : ValidS (.arr B Q₂ φ₂) b P₂)
    (vk : ValidS L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) (γ : I.env Γ) :
    I.M.Agree (Sched.close ((STm.par a b k).den γ))
      ((I.sch.inter (Sched.close (a.den γ)) (Sched.close (b.den γ))).bind
        fun p => Sched.close (k.den ((γ, p.1), p.2))) (((P₁.star P₂).star F).sat γ) :=
  Proofs.agree_par_terms hE hI hW progress na nb nk va vb vk γ

/-- Serialize derived programs with unrestricted finite spawns and joined loop bodies. -/
theorem serial_residual {Sg : Specs I} {𝓔 : EffAlg I}
    (hW2 : NomSepAlg.W2 𝔸 W) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {s : STm I Γ l} (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) (m : JoinedLoops s) : ClosedAgreement s P :=
  Proofs.serial_residual hE hI hW progress hW2 hSg hAx d n m

end Terms

end Silmaril.SSA.SpawnLaws

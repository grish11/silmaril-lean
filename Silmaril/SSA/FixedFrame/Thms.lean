module

public import Silmaril.SSA.FixedFrame.Defs
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
import Silmaril.Proofs.SSA.FixedFrame.Pools
import Silmaril.Proofs.SSA.FixedFrame.Sequential

/-!
# Fixed frames and two-thread tests

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-par.md`
§7.4(c,d). See `NOTICES/KrishnaswamiSSA` for attribution and source revision.
-/

public section
universe u
namespace SSA.FixedFrame
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c c' : Tree S.R X} {t t' : Tree S.R Y} {D : Finset 𝔸} {w : W}

/-- Exchange both slots, including the order of the return values under name restriction. -/
theorem PoolAgree.swap (ha : PoolAgree M D c t c' t' w) : PoolAgree M D t c t' c' w :=
  Proofs.swap ha

/-- A scheduler observes the same `out` if the names are known for both pools. -/
theorem PoolAgree.inter (ha : PoolAgree M D c t c' t' w) (𝒮 : M.Sched)
    (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c t w) (g' : Known D c' t' w) :
    M.out (𝒮.inter c t) w = M.out (𝒮.inter c' t') w :=
  Proofs.inter ha 𝒮 hE hI g g'

/-- Krishnaswami's moving-frame congruence implies indistinguishability by every
persistent peer. Here the alternatives themselves need only persistent invariants. -/
theorem beside_of_agreeNom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L L' : Tree S.R X → W → Prop} (hL : M.PersInv L) (hL' : M.PersInv L')
    {h : W} (hc : L c h) (hc' : L' c' h) {s : Finset 𝔸} (ha : M.AgreeNom s c c' h) :
    Beside M s c c' h :=
  Proofs.beside_of_agreeNom hE hI hW hL hL' hc hc' ha

variable {h k u r : W} {L L' : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop}

/-- Reflexivity on the class of threads with a persistent invariant at the given part. -/
theorem Beside.refl (hL : M.PersInv L) (hc : L c h) (s : Finset 𝔸) : Beside M s c c h := by
  intro Y _ J hJ t k u r w ht hu hw D _ _ _
  have hf : FaultFree M D c t w := fun _ _ _ hr => hr.safe hL hJ hc ht hu hw
  exact ⟨hf, hf, fun _ => Iff.rfl, Iff.rfl⟩

/-- The order in which two alternatives are compared is immaterial. -/
theorem Beside.symm {s : Finset 𝔸} (ha : Beside M s c c' h) : Beside M s c' c h := by
  intro Y _ J hJ t k u r w ht hu hw D hs st sw
  have p := ha hJ ht hu hw hs st sw
  exact ⟨p.safe', p.safe, fun o => (p.exits o).symm, p.div.symm⟩

/-- Two successive replacements at the same part and name bound compose. -/
theorem Beside.trans {s : Finset 𝔸} {c'' : Tree S.R X}
    (ha : Beside M s c c' h) (hb : Beside M s c' c'' h) : Beside M s c c'' h := by
  intro Y _ J hJ t k u r w ht hu hw D hs st sw
  have p := ha hJ ht hu hw hs st sw
  have q := hb hJ ht hu hw hs st sw
  exact ⟨p.safe, q.safe', fun o => (p.exits o).trans (q.exits o), p.div.trans q.div⟩

/-- Pointwise §7.4(c). Equality at the initial combined world suffices for this pool.
The two local invariants may differ. Only the alternatives must be unblocked. -/
theorem par_congr_at (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hJ : M.PersInv J) (hc : L c h) (hc' : L' c' h) (ht : J t k)
    (hu : Join k u r) (hw : Join h r w) (g : Known D c t w) (sc' : Supports (↑D : Set 𝔸) c')
    (eq : M.out c w = M.out c' w) : PoolAgree M D c t c' t w :=
  Proofs.par_congr_at hE hI hW hL hL' hn hn' hJ hc hc' ht hu hw g sc' eq

/-- §7.4(c). Agreement in every fixed frame at `h` suffices in every two-thread test.
Use `PoolAgree.swap` to put the peer first. -/
theorem par_congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hc : L c h) (hc' : L' c' h) {s : Finset 𝔸} (sc : Supports (↑s : Set 𝔸) c)
    (sc' : Supports (↑s : Set 𝔸) c') (ha : M.Agree c c' {h}) : Beside M s c c' h :=
  Proofs.par_congr hE hI hW hL hL' hn hn' hc hc' sc sc' ha

/-- §7.4(c) for interleaving trees in either order, on the separating conjunction
of the two preconditions and in every outer frame. -/
theorem agree_inter (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : M.LocalInv L) (hL' : M.LocalInv L') (hn : M.Unblocked L) (hn' : M.Unblocked L')
    (hJ : M.PersInv J) {P Q : Set W} (hc : ∀ h ∈ P, L c h) (hc' : ∀ h ∈ P, L' c' h)
    (ht : ∀ k ∈ Q, J t k) {s : Finset 𝔸} (sc : Supports (↑s : Set 𝔸) c)
    (sc' : Supports (↑s : Set 𝔸) c') (st : Supports (↑s : Set 𝔸) t) (ha : M.Agree c c' P) :
    M.Agree (𝒮.inter c t) (𝒮.inter c' t) (star P Q) ∧
      M.Agree (𝒮.inter t c) (𝒮.inter t c') (star P Q) :=
  Proofs.agree_inter 𝒮 hE hI hW hL hL' hn hn' hJ hc hc' ht sc sc' st ha

/-- Instantiate a two-thread test by checking the peer's actions and its safety
on its own part. This includes any fault-free peer when all actions are persistent. -/
theorem Beside.of_not_faults {s : Finset 𝔸} (ha : Beside M s c c' h)
    (hW : NomSepAlg.W1 𝔸 W) (hact : Acts M.PersAct t) (hf : ¬ M.Faults t k)
    (hu : Join k u r) (hw : Join h r w) (hs : s ⊆ D) (st : Supports (↑D : Set 𝔸) t)
    (sw : supp w ⊆ D) : PoolAgree M D c t c' t w :=
  ha (persInv_acts hW (fun _ hp => hp)) ⟨hact, hf⟩ hu hw hs st sw

/-- Use a peer with Krishnaswami's `Safe` judgment and no shared resource.
Its actions must still admit transfer between compatible frames. -/
theorem Beside.of_safe {s : Finset 𝔸} (ha : Beside M s c c' h)
    (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hact : Acts M.PersAct t)
    {Q : Finset 𝔸 → Set (Y × W)} (ht : M.Safe {emp} D t k Q)
    (hu : Join k u r) (hw : Join h r w) (hs : s ⊆ D) (sw : supp w ⊆ D) :
    PoolAgree M D c t c' t w :=
  ha.of_not_faults hW hact (ht.not_faults hE rfl (join_emp k) (join_emp k))
    hu hw hs ht.supports sw

end SSA.FixedFrame

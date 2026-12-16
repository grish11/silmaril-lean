module

public import Silmaril.SSA.MergeRuns.Thms
public import Silmaril.SSA.SpawnLaws.Thms

/-!
# A peer as a changing frame

Silmaril adaptation of Neel Krishnaswami's `PExits.along` and `AExits.pool`
in *ssa-v2*, `lean/SSA/Par/Along.lean`, to arbitrary reachable configurations.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine
open Silmaril.SSA.SpawnLaws (PoolFault AtFault)

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {c d e x : Tree S.R X} {t t' : Tree S.R Y} {L : Tree S.R Y → W → Prop}
  {h i j k p g u v w : W} {D B : Finset 𝔸}

variable {q r : (M.threadEnv u Y).Q} {N : Finset 𝔸}

private theorem assemble (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L)
    (run : M.ARuns (M.threadEnv u Y) D c h q B N e k r)
    (ht : L q.1 q.2.1) (hp : Join q.2.1 u q.2.2) (hw : Join h q.2.2 w) :
    ∃ v, Join k r.2.2 v ∧ M.PReaches D c q.1 w e r.1 v := by
  induction run generalizing w with
  | refl => exact ⟨_, hw, .refl _ _ _ _⟩
  | step j st j' hd _ ih =>
    obtain rfl := join_func j hw
    obtain ⟨_, hv, hr⟩ := ih ht hp j'
    exact ⟨_, hv, .step (.left st) hd hr⟩
  | move hm j hd hpart _ ih =>
    obtain ⟨st, hp', hu⟩ := hm
    obtain ⟨ht', st'⟩ := hL.pool_step hW ht hp hw st hp' j hu hpart
    obtain ⟨_, hv, hr⟩ := ih ht' hp' j
    exact ⟨_, hv, .step (.right st') hd hr⟩

theorem trace_pool {hs qs ms}
    (run : Trace M (M.threadEnv u Y) D c h (t, p, g) B N e k r hs qs ms)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) (hv : Join k r.2.2 v) :
    M.PReaches D c t w e r.1 v := by
  obtain ⟨_, jv, hr⟩ := assemble hW hL run.runs ht hp hw
  exact join_func jv hv ▸ hr

theorem fault_pool (hf : FaultAt M (M.threadEnv u Y) D c h (t, p, g) r)
    (hW : NomSepAlg.W1 𝔸 W) (hL : M.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) : PoolFault M false D c t w := by
  obtain ⟨_, _, _, _, _, a, κ, run, hv, he, hf⟩ := hf
  obtain ⟨_, jv, hr⟩ := assemble hW hL run ht hp hw
  obtain rfl := join_func jv hv
  exact ⟨_, _, _, hr, by simp, .inl ⟨a, κ, he, hf⟩⟩

/-- Only preservation of the peer and outer frame is required on the left. -/
theorem trace_of_pool {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (run : M.PReaches D c t w e t' v)
    (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    ∃ k p' g' B N hs qs ms, J e k ∧ L t' p' ∧ Join p' u g' ∧ Join k g' v ∧
      Trace M (M.threadEnv u Y) D c h (t, p, g) B N e k (t', p', g') (h :: hs)
        ((t, p, g) :: qs) ms := by
  induction run generalizing h p g with
  | refl =>
    exact ⟨_, _, _, _, _, [], [], [], hc, ht, hp, hw, .refl _ _ ⟨_, hw⟩⟩
  | step st hd _ ih =>
    cases st with
    | left s =>
      obtain ⟨_, hw', hc'⟩ := frame hc hw s
      obtain ⟨_, _, _, _, _, _, _, _, he, hf, hj, hv, next⟩ := ih hc' ht hp hw'
      exact ⟨_, _, _, _, _, _, _, _, he, hf, hj, hv, .step hw s hw' hd next⟩
    | right s =>
      obtain ⟨_, _, ht', sa, hp', hw', hu, hh⟩ := hL.right_step hW ht hp hw s
      obtain ⟨_, _, _, _, _, _, _, _, he, hf, hj, hv, next⟩ := ih hc ht' hp' hw'
      exact ⟨_, _, _, _, _, _, _, _, he, hf, hj, hv,
        .move (acc := true) ⟨_, hw⟩ ⟨sa, hp', hu⟩ hw' hd hh next⟩

theorem poolFault_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    PoolFault M false D c t w ↔ ∃ r, FaultAt M (M.threadEnv u Y) D c h (t, p, g) r := by
  constructor
  · rintro ⟨_, _, _, hr, _, fault⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hf, hj, hv, tr⟩ := trace_of_pool hW frame hL hr hc ht hp hw
    rcases fault with ⟨a, κ, node, bad⟩ | ⟨a, κ, node, bad⟩
    · exact ⟨_, _, _, _, _, _, a, κ, tr.runs, hv, node, bad⟩
    · obtain ⟨_, _, hv'⟩ := join_swap hj hv
      exact (hL.safe hf hv' node bad).elim
  · rintro ⟨_, fault⟩
    exact fault_pool fault hW hL ht hp hw

end SSA.MergeRuns.Proofs

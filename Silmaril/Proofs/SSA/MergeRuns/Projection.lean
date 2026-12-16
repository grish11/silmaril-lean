module

public import Silmaril.SSA.MergeRuns.Thms
public import Silmaril.SSA.SpawnLaws.Thms

/-!
# A peer as a changing frame

Silmaril adaptations of Neel Krishnaswami's `PExits.along`, `AExits.pool`,
`PDiv.joined` and `PDiv.shows` in *ssa-v2*, `lean/SSA/Par/Along.lean`.
Only the frame field is needed on the left, even for divergence.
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

theorem poolExits_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w)
    {y : X} {z : Y} :
    M.PExits D c t w B y z v ↔ ∃ B₁ N k p' g' hs qs ms,
      Trace M (M.threadEnv u Y) D c h (t, p, g) B₁ N (Tree.ret y) k (Tree.ret z, p', g')
        (h :: hs) ((t, p, g) :: qs) ms ∧ Join k g' v ∧ B = B₁ ∪ N := by
  constructor
  · intro ex
    induction ex generalizing h p g with
    | ret =>
      exact ⟨_, _, _, _, _, [], [], [], .refl _ _ ⟨_, hw⟩, hw, by simp⟩
    | step st hd _ ih =>
      cases st with
      | left s =>
        obtain ⟨_, hw', hc'⟩ := frame hc hw s
        obtain ⟨_, _, _, _, _, _, _, _, tr, hv, rfl⟩ := ih hc' ht hp hw'
        exact ⟨_, _, _, _, _, _, _, _, .step hw s hw' hd tr, hv, (Finset.union_assoc _ _ _).symm⟩
      | right s =>
        obtain ⟨_, _, ht', sa, hp', hw', hu, hh⟩ := hL.right_step hW ht hp hw s
        obtain ⟨_, _, _, _, _, _, _, _, tr, hv, rfl⟩ := ih hc ht' hp' hw'
        exact ⟨_, _, _, _, _, _, _, _,
          .move (acc := true) ⟨_, hw⟩ ⟨sa, hp', hu⟩ hw' hd hh tr, hv, Finset.union_left_comm _ _ _⟩
  · rintro ⟨_, _, _, _, _, _, _, _, tr, hv, rfl⟩
    obtain ⟨_, jv, ex⟩ := (tr.runs.exits rfl).pool hW hL rfl rfl ht hp hw
    exact join_func jv hv ▸ ex

theorem poolDiv_iff {J : Tree S.R X → W → Prop} (hW : NomSepAlg.W1 𝔸 W)
    (frame : ∀ {c h g w B d v}, J c h → Join h g w → M.Step c w B d v →
      ∃ i, Join i g v ∧ J d i)
    (hL : M.PersInv L) (hc : J c h) (ht : L t p) (hp : Join p u g) (hw : Join h g w) :
    M.PDiv D c t w ↔
      (∃ r, M.ADivAt (M.threadEnv u Y) D c h (t, p, g) r) ∨
      (∃ r, M.ACovers (M.threadEnv u Y) D c h (t, p, g) r ∧ r.1 = ⊥) ∨
      M.AInfs (M.threadEnv u Y) D c h (t, p, g) := by
  constructor
  · intro div
    have hd : (M.tsys X u Y).joined.Div (D, c, h, (t, p, g)) := by
      refine ⟨fun (T, c, h, t, p, g) =>
        ∃ w, J c h ∧ L t p ∧ Join p u g ∧ Join h g w ∧ M.PDiv T c t w,
        ⟨w, hc, ht, hp, hw, div⟩, ?_⟩
      rintro ⟨T, c, h, t, p, g⟩ ⟨w, hc, ht, hp, hw, run⟩
      rcases run.unfold with hb | hb | ⟨B, d, t', v, st, fresh, tail⟩
      · exact .inl (.inl hb)
      · exact .inl (.inr hb)
      cases st with
      | left s =>
        obtain ⟨i, j, hi⟩ := frame hc hw s
        exact .inr ⟨(T ∪ B, d, i, t, p, g),
          .inl (asys_step_iff.mpr ⟨_, _, _, hw, s, j, fresh, rfl, rfl⟩), v, hi, ht, hp, j, tail⟩
      | right s =>
        obtain ⟨p', g', ht', sa, hp', j, hu, hh⟩ := hL.right_step hW ht hp hw s
        exact .inr ⟨(T ∪ B, c, h, t', p', g'),
          .inr ((asys_move_iff (M := M)).mpr ⟨_, _, ⟨sa, hp', hu⟩, j, fresh, hh, rfl, rfl, rfl⟩),
          v, hc, ht', hp', j, tail⟩
    rcases Sys3.div_cases (fun _ => True) hd with
      ⟨⟨T, e, k, r⟩, hr, tail⟩ | ⟨⟨T, e, k, r⟩, hr, bot⟩ | hi
    · exact .inl ⟨r, T, e, k, tsys_reach hr, tsys_sim'.div rfl tail⟩
    · exact .inr (.inl ⟨r, ⟨T, e, k, tsys_reach hr⟩, bot⟩)
    · exact .inr (.inr (tsys_sim'.inf rfl
        (Sys3.inf_apart_of_infB (F := fun _ => True) (fun _ _ _ _ => trivial) trivial hi)))
  · rintro (⟨_, hd⟩ | ⟨_, cv, hb⟩ | hi)
    · exact PDiv.of_divAt hW hL ht hp hw hd
    · exact PDiv.of_covers hW hL ht hp hw cv hb
    · exact PDiv.of_infs hW hL ht hp hw hi

end SSA.MergeRuns.Proofs

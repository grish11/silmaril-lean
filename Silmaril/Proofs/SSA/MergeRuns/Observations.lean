module

public import Silmaril.SSA.MergeRuns.Thms

/-!
# Progress between consecutive finite traces

New Silmaril proofs for Neel Krishnaswami's two-thread machine in *ssa-v2*.
A marked move can occur anywhere inside a trace. Splitting there and
closing the invariant backwards under reachability allows arbitrary finite
rescheduling between marks. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
  {D B N : Finset 𝔸} {hs : List W} {qs : List E.Q} {ms : List (Finset 𝔸 × Bool)}
  {J : Tree S.R X → W → Prop}

theorem exits_iff (hf : E.Fits h q) {y : X} :
    M.AExits E D c h q B N y k r ↔
      ∃ hs qs ms, Trace M E D c h q B N (Tree.ret y) k r hs qs ms := by
  constructor
  · intro ex
    obtain ⟨_, _, _, t⟩ := trace_of_runs ex.runs hf
    exact ⟨_, _, _, t⟩
  · rintro ⟨_, _, _, t⟩
    exact t.runs.exits rfl

theorem covers_iff (hf : E.Fits h q) :
    M.ACovers E D c h q r ↔ ∃ B N e k hs qs ms, Trace M E D c h q B N e k r hs qs ms := by
  constructor
  · intro cv
    obtain ⟨_, _, _, _, run⟩ := aCovers_iff.mp cv
    obtain ⟨_, _, _, t⟩ := trace_of_runs run hf
    exact ⟨_, _, _, _, _, _, _, t⟩
  · rintro ⟨_, _, _, _, _, _, _, t⟩
    exact t.runs.covers

theorem faultAt_iff (hf : E.Fits h q) :
    FaultAt M E D c h q r ↔ ∃ B N a κ k w hs qs ms,
      Trace M E D c h q B N (Tree.node a κ) k r hs qs ms ∧
      Join k (E.frame r) w ∧ M.step a w = none := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, run, j, rfl, fault⟩
    obtain ⟨_, _, _, t⟩ := trace_of_runs run hf
    exact ⟨_, _, _, _, _, _, _, _, _, t, j, fault⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, t, j, fault⟩
    exact ⟨_, _, _, _, _, _, _, t.runs, j, rfl, fault⟩

theorem divAt_iff (hf : E.Fits h q) :
    M.ADivAt E D c h q r ↔ ∃ B N e k hs qs ms,
      Trace M E D c h q B N e k r hs qs ms ∧ M.ADiv E (D ∪ B ∪ N) e k r := by
  constructor
  · intro div
    obtain ⟨_, _, _, _, run, hd⟩ := aDivAt_iff.mp div
    obtain ⟨_, _, _, t⟩ := trace_of_runs run hf
    exact ⟨_, _, _, _, _, _, _, t, hd⟩
  · rintro ⟨_, _, _, _, _, _, _, t, hd⟩
    exact t.runs.divAt hd

private theorem thread_steps (t : Trace M E D c h q B N e k r hs qs ms) (hm : ms = []) :
    (M.asys E).SReach (D, c, h, q) (D ∪ B, e, k, r) := by
  induction t with
  | refl => rw [Finset.union_empty]; exact .refl
  | move => cases hm
  | step j st j' hd _ ih =>
    rw [← Finset.union_assoc]
    exact (ih hm).head (asys_step_iff.mpr ⟨_, _, _, j, st, j', hd, rfl, rfl⟩)

private theorem progress (t : Trace M E D c h q B N e k q hs [q] []) (hp : 2 ≤ hs.length) :
    ∃ s, (M.asys E).step (D, c, h, q) s ∧ (M.asys E).SReach s (D ∪ B, e, k, q) := by
  cases t with
  | refl => simp at hp
  | step j st j' hd rest =>
    rw [← Finset.union_assoc]
    exact ⟨_, asys_step_iff.mpr ⟨_, _, _, j, st, j', hd, rfl, rfl⟩, thread_steps rest rfl⟩

theorem div_iff :
    M.ADiv E D c h q ↔ ∃ I : Finset 𝔸 → Tree S.R X → W → Prop, I D c h ∧
      ∀ T d i, I T d i → d = ⊥ ∨ ∃ B e k hs,
        Trace M E T d i q B ∅ e k q hs [q] [] ∧ 2 ≤ hs.length ∧ I (T ∪ B) e k := by
  constructor
  · intro hd
    refine ⟨fun T d i => M.ADiv E T d i q, hd, ?_⟩
    intro T d i step
    rcases ADiv.unfold step with bot | ⟨_, B, e, _, k, j, st, j', hB, tail⟩
    · exact .inl bot
    refine .inr ⟨B, e, k, [i, k], ?_, by simp, tail⟩
    simpa only [Finset.union_empty] using Trace.step j st j' hB (.refl _ _ ⟨_, j'⟩)
  · rintro ⟨I, init, next⟩
    let R := fun s => ∃ T d i, (M.asys E).SReach s (T, d, i, q) ∧ I T d i
    refine ⟨R, ⟨_, _, _, .refl, init⟩, ?_⟩
    rintro s ⟨T, d, i, reach, hd⟩
    rcases Relation.ReflTransGen.cases_head reach with rfl | ⟨_, st, tail⟩
    · rcases next _ _ _ hd with bot | ⟨_, _, _, _, t, hp, ht⟩
      · exact .inl bot
      obtain ⟨_, st, rest⟩ := progress t hp
      exact .inr ⟨_, st, _, _, _, rest, ht⟩
    · exact .inr ⟨_, st, _, _, _, tail, hd⟩

private theorem extend_mark (t : Trace M E D c h q B N e k r hs qs ms)
    {N₀ : Finset 𝔸} {z : E.Q} {w : W} (mv : E.move r N₀ true z) (j : Join k (E.frame z) w)
    (hn : Disjoint N₀ (D ∪ B ∪ N)) (hk : Disjoint N₀ (supp k)) :
    Trace M E D c h q B (N ∪ N₀) e k z hs (qs ++ [z]) (ms ++ [(N₀, true)]) := by
  induction t with
  | refl _ _ fit =>
    simp only [Finset.union_empty] at hn
    simpa only [List.cons_append, List.nil_append, Finset.empty_union, Finset.union_empty] using
      Trace.move fit mv j hn hk (.refl _ _ ⟨_, j⟩)
  | step ji st ji' hd _ ih =>
    rw [← Finset.union_assoc] at hn
    exact .step ji st ji' hd (ih mv j hn hk)
  | @move D B N _ _ _ _ _ _ _ _ _ _ _ _ _ fit m ji hd ha _ ih =>
    rw [← Finset.union_assoc, Finset.union_right_comm D B N] at hn
    rw [Finset.union_assoc]
    exact .move fit m ji hd ha (ih mv j hn hk)

private theorem split_mark (t : Trace M E D c h q B N e k r hs qs ms)
    {N₀ : Finset 𝔸} (mark : (N₀, true) ∈ ms) :
    ∃ s s', (M.asys E).Reach (D, c, h, q) s ∧ (M.asys E).move s true s' ∧
      (M.asys E).Reach s' (D ∪ B ∪ N, e, k, r) := by
  induction t with
  | refl => simp at mark
  | step j st j' hd _ ih =>
    rw [← Finset.union_assoc]
    obtain ⟨_, _, pre, m, post⟩ := ih mark
    exact ⟨_, _, (Sys.Reach.step (asys_step_iff.mpr ⟨_, _, _, j, st, j', hd, rfl, rfl⟩)).trans pre,
      m, post⟩
  | @move D B N N' c e h k w q p r acc hs qs ms _ m j hd ha t ih =>
    rw [← Finset.union_assoc, Finset.union_right_comm D B N]
    have move : (M.asys E).move (D, c, h, q) acc (D ∪ N, c, h, p) :=
      asys_move_iff.mpr ⟨_, _, m, j, hd, ha, rfl, rfl, rfl⟩
    rcases List.mem_cons.mp mark with eq | rest
    · obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ⟨_, _, .refl _, move, t.runs.reach⟩
    · obtain ⟨_, _, pre, m', post⟩ := ih rest
      exact ⟨_, _, (Sys.Reach.move move).trans pre, m', post⟩

theorem infs_iff (hf : E.Fits h q) :
    M.AInfs E D c h q ↔ ∃ I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop, I D c h q ∧
      ∀ T d i p, I T d i p → ∃ B N e k r hs qs ms N₀,
        Trace M E T d i p B N e k r hs qs ms ∧ (N₀, true) ∈ ms ∧ I (T ∪ B ∪ N) e k r := by
  constructor
  · intro inf
    refine ⟨fun T d i p => E.Fits i p ∧ M.AInfs E T d i p, ⟨hf, inf⟩, ?_⟩
    rintro T d i p ⟨fit, step⟩
    obtain ⟨_, _, _, _, _, N₀, _, _, run, m, j, hd, hk, next⟩ := step.unfold
    obtain ⟨_, _, _, t⟩ := trace_of_runs run fit
    refine ⟨_, _, _, _, _, _, _, _, N₀, extend_mark t m j hd hk, by simp, ⟨_, j⟩, ?_⟩
    rwa [← Finset.union_assoc]
  · rintro ⟨I, init, next⟩
    let R := fun s => ∃ T d i p, (M.asys E).Reach s (T, d, i, p) ∧ I T d i p
    refine ⟨R, ⟨_, _, _, _, .refl _, init⟩, ?_⟩
    rintro _ ⟨_, _, _, _, reach, hI⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, t, mark, ht⟩ := next _ _ _ _ hI
    obtain ⟨_, _, pre, m, post⟩ := split_mark t mark
    exact ⟨_, _, reach.trans pre, m, _, _, _, _, post, ht⟩

end SSA.MergeRuns.Proofs

module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Replay
import Silmaril.Proofs.SSA.RAMovingFrame.History
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes
import Silmaril.Proofs.SSA.RAMovingFrame.Order

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {U : View A} {H : Hist A V}

omit [Infinite A] [Nominal A V] in
theorem sameCell {w : Store A V} {a : Cell A V} (key : w.val x = some a) :
    w.put x (some a) = w := by
  apply Store.ext_val
  funext y
  by_cases eq : y = x
  · subst y; rw [Store.put_val_self, key]
  · exact Store.put_val_ne _ _ eq

theorem readInv (st : (raW A V).Step (ignoreRead τ x c) h B d k) :
    B = ∅ ∧ d = c ∧ ∃ U H t v M, h.val.val τ = some (.view U) ∧ h.val.val x = some (.hist H) ∧
      U.ts x ≤ t ∧ H.msg t = some (v, M) ∧ k.val = h.val.put τ (some (.view (U ⊔ M))) := by
  obtain ⟨O, z, s, m, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, _, _, _, _, _, a, b, ⟨U, H, t, M, rfl, rfl, le, hit, rfl, rfl⟩, out⟩ :=
    relStep_mem s m sub
  rw [sameCell b] at out
  exact ⟨rfl, eq, U, H, t, z, M, a, b, le, hit, out⟩

private theorem advances (st : (raW A V).Step (ignoreRead τ x c) h B d k) :
    B = ∅ ∧ d = c ∧ Tracks (unshifted (fun _ => True)) k.val h.val := by
  obtain ⟨eb, ed, U, _, _, _, M, a, _, _, _, eq⟩ := readInv st
  refine ⟨eb, ed, ?_⟩
  have b : Behind (unshifted (fun _ => True)) (U ⊔ M) U :=
    fun _ => ⟨le_max_left .., fun n => (n trivial).elim⟩
  have e := tracks_put (x := τ) (tracks_refl (fun _ => True) h.val) (.view (fun _ => rfl) b)
  rwa [sameCell a, ← eq] at e

/-- Introduce an unused read before any continuation, up to movement of views alone. -/
theorem introduce_read (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H)) :
    LogRefAt false (ignoreRead τ x c) c h := by
  by_cases err : (raW A V).Faults c h
  · exact .inl err
  refine .inr ⟨?_, ?_, ?_⟩
  · intro bad
    rcases faults_node bad with fault | ⟨_, _, _, s, f⟩
    · exact sub_step_ne_none.mpr (read_ne_none_of_wf h.wf key hist) fault
    obtain ⟨_, rfl, e⟩ := advances s
    exact err (tracks_faults e f)
  · rintro _ ⟨_, z, l, run, rfl⟩
    obtain ⟨_, N, _, _, st, r, rfl⟩ := exits_node run
    obtain ⟨rfl, rfl, e⟩ := advances st
    obtain ⟨m, r', em⟩ := tracks_exits e r
    rw [Finset.empty_union]
    exact ⟨_, ⟨N, z, m, r', rfl⟩, N, z, l, m, rfl, rfl, _, fun _ _ _ => rfl, em⟩
  · intro dv
    obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
    obtain ⟨_, rfl, e⟩ := advances st
    exact tracks_diverges e tail

omit [Infinite A] in
/-- A downward-pointing thread view can reread its current message. -/
theorem downward_quiet (down : Downward h.val) (key : h.val.val τ = some (.view U))
    (hist : h.val.val x = some (.hist H)) : QuietRead h.val τ x := by
  obtain ⟨⟨v, M⟩, msg⟩ := Option.ne_none_iff_exists'.mp (h.wf τ _ U key rfl x H hist)
  exact ⟨U, H, _, v, M, key, hist, le_rfl, msg, down τ _ U key rfl x H v M hist msg⟩

omit [Infinite A] in
private theorem quietFrame (q : QuietRead h.val τ x) (j : Join h k l) : QuietRead l.val τ x := by
  obtain ⟨U, H, t, v, M, a, b, rest⟩ := q
  exact ⟨U, H, t, v, M, Store.join_val j a, Store.join_val j b, rest⟩

theorem quietStep (q : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    (raW A V).Step (ignoreRead τ x c) h ∅ c h := by
  obtain ⟨U, H, t, v, M, a, b, le, m, dom⟩ := q
  have ne : τ ≠ x := by rintro rfl; rw [a] at b; cases b
  have id : U ⊔ M = U := View.ext_ts (funext fun y => max_eq_left (dom y))
  have out : Out τ x (readF x) h.val v h.val :=
    ⟨ne, _, _, _, _, a, b, ⟨U, H, t, M, rfl, rfl, le, m, rfl, rfl⟩, by rw [sameCell b, id, sameCell a]⟩
  let act : (raSig A V).Act := ⟨.read, (τ, x)⟩
  have st : (raMachine A V).Step (ignoreRead τ x c) h.val ∅ c h.val :=
    Step.node_fin (Tree.finSupp_node_const act hc) (b := v) (relStep_some ⟨v, _, out⟩)
      ⟨v, _, out, rfl⟩
  obtain ⟨_, eq, st'⟩ := st.sub ra_keeps
  rwa [Subtype.ext eq] at st'

/-- Eliminate a readable, dominated message in every compatible fixed frame. -/
theorem eliminate_read (q : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    (raW A V).Refines c (ignoreRead τ x c) {h} := by
  rintro h rfl k l j
  have st := quietStep (quietFrame q j) hc
  by_cases f : (raW A V).Faults c l
  · exact .inl (Halts.step st f)
  refine .inr ⟨f, ?_, Diverges.step st⟩
  rintro _ ⟨B, z, m, r, rfl⟩
  exact ⟨B, z, m, by simpa using Exits.step st r, rfl⟩

/-- Eliminate the same read beside *arbitrary* changing frames, for the
upstream exact order and all four of its observations. -/
theorem eliminate_read_along (q : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    (raW A V).RefAlong c (ignoreRead τ x c) h := by
  have first (E : Env A (WStore A V)) (D : Finset A) (s : E.Q) (fit : E.Fits h s) :
      (raW A V).ARuns E D (ignoreRead τ x c) h s ∅ ∅ c h s := by
    obtain ⟨w, j⟩ := fit
    have st := quietStep (quietFrame q j) hc
    simpa using ARuns.step (E := E) j st j (Finset.disjoint_empty_left D) (.refl ..)
  constructor
  · rintro E D s fit N s' _ ⟨B, z, k, r, rfl⟩
    have run := (first E D s fit).trans (by simpa using r.runs)
    exact ⟨B, z, k, by simpa using run.exits rfl, rfl⟩
  · intro E D s fit _ r
    exact (first E D s fit).covers_of (by simpa using r)
  · intro E D s fit _ r
    exact (first E D s fit).divAt_of (by simpa using r)
  · intro E D s fit r
    exact (first E D s fit).infs (by simpa using r)

/-- For the standalone discarded read at an enabled key, the local
visibility premise is also necessary, even for the weaker view order. -/
theorem eliminate_read_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H)) :
    LogRefAt false (Tree.ret ()) (ignoreRead τ x (Tree.ret ())) h ↔ QuietRead h.val τ x := by
  constructor
  · intro r
    have safe : ¬ (raW A V).Faults (ignoreRead τ x (Tree.ret ())) h := by
      intro f
      rcases faults_node f with err | ⟨_, _, _, st, bad⟩
      · exact sub_step_ne_none.mpr (read_ne_none_of_wf h.wf key hist) err
      rw [(readInv st).2.1] at bad
      exact (raW A V).not_faults_ret bad
    obtain ⟨_, ⟨_, _, _, run, rfl⟩, rel⟩ := (r.resolve_left safe).2.1 _ ⟨∅, (), h, .ret .., rfl⟩
    obtain ⟨m, eq, C, plain, e⟩ := logOrder_rep rel
    have same := (Prod.mk.inj (Res.mk_empty_eq eq.symm)).2
    obtain ⟨_, _, _, _, st, tail, _⟩ := exits_node run
    obtain ⟨_, rfl, T, K, t, v, M, a, b, le, hit, out⟩ := readInv st
    rw [← ((raW A V).exits_ret_iff.mp tail).2.2, same] at out
    obtain ⟨_, ak, behind, _⟩ := tracks_view e a
    rw [out, Store.put_val_self] at ak
    cases ak
    refine ⟨T, K, t, v, M, a, b, le, hit, fun y => ?_⟩
    have cmp := (behind y).1
    rw [plain rfl] at cmp
    exact (le_max_right _ _).trans cmp
  · intro q
    exact refAt_log false (eliminate_read q (Tree.finSupp_ret ()) h rfl _ _ (join_emp h))

/-- Elimination preserves concrete private names, so it can be used in
the same rounds as overwrite elimination. -/
theorem named_read {s : Finset A} {F : WStore A V → Prop}
    (quiet : QuietRead h.val τ x) (hc : Tree.FinSupp A c) :
    NamedReplay F s c (ignoreRead τ x c) h := by
  intro E _ _ D q _ _ _ _ fit
  have r := eliminate_read_along quiet hc
  refine ⟨?_, fun f => r.covers E D q fit _ f, fun f => r.divAt E D q fit _ f, r.infs E D q fit⟩
  intro B N z l q' ex
  obtain ⟨w, j⟩ := fit
  refine ⟨_, l, ?_, tracks_refl (fun _ => False) l.val,
    fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => id⟩⟩
  have step := quietStep (quietFrame quiet j) hc
  simpa using AExits.step j step j (Finset.disjoint_empty_left D) (by simpa using ex)

end Silmaril.Proofs.SSA.RAMovingFrame

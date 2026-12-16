module

public import Silmaril.SSA.RARelease.Defs

/-! Characterize concrete machine runs of a batch, with empty binders. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RA Machine Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X] {h k l : WStore ℕ V}
  {e : Event n V} {es : List (Event n V)} {i : Fin n} {v : V} {U : View ℕ}
  {H : Hist ℕ V} {ws : List (Fin n × V)} {x y : X} {B : Finset ℕ}

theorem issue (key : h.val.val n = some (.view U)) (hist : h.val.val i.val = some (.hist H))
    {t : ℕ} (lt : U.ts i.val < t) (vacant : H.msg t = none) (v : V) :
    ∃ k, Adds h ⟨i, v, U.set i.val t⟩ k := by
  let M := U.set i.val t
  let k := (h.val.put i.val (some (.hist (H.add t (v, M))))).put n (some (.view M))
  have w : Out n i.val (writeF i.val v) h.val () k :=
    ⟨(ne_of_lt i.isLt).symm, _, _, _, _, key, hist, ⟨U, H, t, rfl, rfl, lt, vacant, rfl, rfl⟩, rfl⟩
  refine ⟨⟨k, h.wf.write w⟩, U, H, key, hist, ?_⟩
  simp only [Event.time, View.set_ts_self]
  exact ⟨lt, vacant, True.intro, rfl⟩

private theorem invert {d} (st : (raW ℕ V).Step (emit x ((i, v) :: ws)) h B d k) :
    B = ∅ ∧ d = emit x ws ∧ ∃ M, Adds h ⟨i, v, M⟩ k := by
  obtain ⟨_, _, s, hit, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, _, _, _, _, _, key, hist, ⟨U, H, t, rfl, rfl, lt, vacant, rfl, rfl⟩, post⟩ :=
    relStep_mem s hit sub
  refine ⟨rfl, eq, U.set i.val t, U, H, key, hist, ?_⟩
  simp only [Event.time, View.set_ts_self]
  exact ⟨lt, vacant, True.intro, post⟩

private theorem supported (x : X) (ws : List (Fin n × V)) : Tree.FinSupp ℕ (emit x ws) := by
  induction ws with
  | nil => exact Tree.finSupp_ret x
  | cons p ws ih => exact Tree.finSupp_node_const _ ih

private theorem step (w : Adds h e k) (x : X) (ws : List (Fin n × V)) :
    (raW ℕ V).Step (emit x (e.op :: ws)) h ∅ (emit x ws) k := by
  obtain ⟨U, H, key, hist, lt, vacant, pub, eq⟩ := w
  have out : Out n e.loc.val (writeF e.loc.val e.value) h.val () k.val :=
    ⟨(ne_of_lt e.loc.isLt).symm, _, _, _, _, key, hist,
      ⟨U, H, e.time, rfl, rfl, lt, vacant, rfl, rfl⟩, by rw [← pub, eq]⟩
  have st : (raMachine ℕ V).Step (emit x (e.op :: ws)) h.val ∅ (emit x ws) k.val :=
    Step.node_fin (supported x (e.op :: ws)) (b := ()) (relStep_some ⟨(), _, out⟩) ⟨(), _, out, rfl⟩
  obtain ⟨_, same, run⟩ := st.sub ra_keeps
  rwa [Subtype.ext same] at run

theorem perform (run : Batch h es l) (x : X) :
    (raW ℕ V).Exits (emit x (es.map Event.op)) h ∅ x l := by
  induction run with
  | nil => exact .ret ..
  | cons w _ ih => exact Exits.step_empty (step w x _) ih

theorem collect (run : (raW ℕ V).Exits (emit x ws) h B y l) :
    B = ∅ ∧ y = x ∧ ∃ es, es.map Event.op = ws ∧ Batch h es l := by
  induction ws generalizing h B with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := (raW ℕ V).exits_ret_iff.mp run
    exact ⟨rfl, rfl, [], rfl, .nil⟩
  | cons p ws ih =>
    obtain ⟨i, v⟩ := p
    obtain ⟨_, _, _, _, s, tail, rfl⟩ := exits_node run
    obtain ⟨rfl, rfl, M, add⟩ := invert s
    obtain ⟨rfl, rfl, es, ops, batch⟩ := ih tail
    exact ⟨Finset.empty_union _, rfl, ⟨i, v, M⟩ :: es, by simp [ops, Event.op], .cons add batch⟩

def Owns (n : ℕ) (h : WStore ℕ V) : Prop :=
  (∃ U, h.val.val n = some (.view U)) ∧ ∀ i : Fin n, ∃ H, h.val.val i.val = some (.hist H)

theorem owns {c μ a} (rep : RADKL.Represents (n := n) c μ a h) : Owns n h :=
  ⟨⟨_, rep.reader⟩, fun i => let ⟨H, key, _⟩ := rep.cells i; ⟨H, key⟩⟩

theorem keeps (pre : Owns n h) (w : Adds h e k) : Owns n k := by
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := w
  refine ⟨⟨_, eq ▸ Store.put_val_self ..⟩, fun i => ?_⟩
  rw [eq, Store.put_val_ne _ _ (ne_of_lt i.isLt)]
  by_cases same : i.val = e.loc.val
  · rw [same, Store.put_val_self]; exact ⟨_, rfl⟩
  · rw [Store.put_val_ne _ _ same]; exact pre.2 i

theorem can_emit (pre : Owns n h) (ws : List (Fin n × V)) :
    ∃ es l, es.map Event.op = ws ∧ Batch h es l := by
  induction ws generalizing h with
  | nil => exact ⟨[], h, rfl, .nil⟩
  | cons p ws ih =>
    obtain ⟨i, v⟩ := p
    obtain ⟨U, key⟩ := pre.1
    obtain ⟨H, hist⟩ := pre.2 i
    obtain ⟨t, lt, vacant⟩ := H.exists_fresh (U.ts i.val)
    obtain ⟨k, w⟩ := issue key hist lt vacant v
    obtain ⟨es, l, eq, r⟩ := ih (keeps pre w)
    exact ⟨_ :: es, l, by simp [eq, Event.op], .cons w r⟩

theorem safe_emit (pre : Owns n h) (x : X) (ws : List (Fin n × V)) :
    ¬ (raW ℕ V).Faults (emit x ws) h ∧ ¬ (raW ℕ V).Diverges (emit x ws) h := by
  induction ws generalizing h with
  | nil => exact ⟨(raW ℕ V).not_faults_ret, (raW ℕ V).not_diverges_ret⟩
  | cons p ws ih =>
    obtain ⟨i, v⟩ := p
    constructor
    · intro f
      rcases faults_node f with err | ⟨_, _, _, st, tail⟩
      · obtain ⟨U, key⟩ := pre.1
        obtain ⟨H, hist⟩ := pre.2 i
        exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, key, hist⟩) err
      obtain ⟨_, rfl, _, w⟩ := invert st
      exact (ih (keeps pre w)).1 tail
    · intro dv
      obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
      obtain ⟨_, rfl, _, w⟩ := invert st
      exact (ih (keeps pre w)).2 tail

end SSA.RARelease.Proofs

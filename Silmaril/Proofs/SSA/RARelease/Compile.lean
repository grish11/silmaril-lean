module

public import Silmaril.Proofs.SSA.RARelease.Emit
import Mathlib.Data.Fintype.Prod

/-! Read prefixes and finite tails under actual nominal bind. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RADKL Machine
open scoped Pointwise

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X] [Finite V]
  {μ : Mem n V} {a : View n} {c : Tick n} {h l : RA.WStore ℕ V}
  {p q : Program n V X} {r : X}

theorem safe (p : Program n V X) (rep : Represents c μ a h) :
    ¬ (raW ℕ V).Faults (compile p) h ∧ ¬ (raW ℕ V).Diverges (compile p) h := by
  obtain ⟨s, hs⟩ := RADKL.supported p
  constructor
  · intro err
    rcases Halts.of_bind raW_equivariant raW_equivariant.fault hs err ∅ with
      bad | ⟨_, plan, _, run, _, bad⟩
    · exact (RADKL.safe p rep).1 bad
    obtain ⟨_, _, _, post, _⟩ := (exits_iff rep).mp run
    exact (safe_emit (owns post) plan.result plan.writes).1 bad
  · intro dv
    rcases dv.of_bind raW_equivariant hs ∅ with bad | ⟨_, plan, _, run, _, bad⟩
    · exact (RADKL.safe p rep).2 bad
    obtain ⟨_, _, _, post, _⟩ := (exits_iff rep).mp run
    exact (safe_emit (owns post) plan.result plan.writes).2 bad

theorem decode (rep : Represents c μ a h) {o} (run : (raW ℕ V).ExitsTo (compile p) h o) :
    ∃ r l, o = Res.mk ∅ (r, l) ∧ Output p c μ a h r l := by
  obtain ⟨s, hs⟩ := RADKL.supported p
  obtain ⟨_, _, _, run, rfl⟩ := run
  obtain ⟨_, ⟨ws, r⟩, k, _, y, l, rd, wr, _, eq⟩ := run.of_bind raW_equivariant hs ∅
  obtain ⟨rfl, b, ev, rb, keep⟩ := (exits_iff rep).mp rd
  obtain ⟨rfl, rfl, es, ops, batch⟩ := collect wr
  change es.map Event.op = ws at ops
  subst ws
  exact ⟨_, _, by simpa using eq, b, es, k, ev, rb, keep, batch⟩

variable [Finite X]

theorem finish_support : ∃ s : Finset ℕ, FunSupports (↑s : Set ℕ) (finish (n := n) (V := V) (X := X)) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite X
  let act (iv : Fin n × V) : (raSig ℕ V).Act := ⟨.write, (n, iv.1.val, iv.2)⟩
  let s := (Finset.univ.biUnion fun iv => supp (𝔸 := ℕ) (act iv)) ∪
    (Finset.univ.biUnion fun x : X => supp (𝔸 := ℕ) x)
  have actions iv : Supports (↑s : Set ℕ) (act iv) :=
    (supp_supports (act iv)).mono fun j mem => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨iv, Finset.mem_univ _, mem⟩)
  have results (x : X) : Supports (↑s : Set ℕ) x :=
    (supp_supports x).mono fun j mem => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)
  have all (ws : List (Fin n × V)) (x : X) : Supports (↑s : Set ℕ) (emit x ws) := by
    induction ws with
    | nil => exact fun π fix => by rw [emit, Tree.smul_ret, results x π fix]
    | cons iv ws ih => exact Tree.supports_node_const (actions iv) ih
  exact ⟨s, fun π fix z => all z.writes z.result π fix⟩

theorem realize (rep : Represents c μ a h) (hit : Output p c μ a h r l) :
    (raW ℕ V).Exits (compile p) h ∅ r l := by
  obtain ⟨b, es, k, ev, rb, keep, batch⟩ := hit
  have rd := (exits_iff rep).mpr ⟨rfl, b, ev, rb, keep⟩
  obtain ⟨_, hd⟩ := finish_support (n := n) (V := V) (X := X)
  exact rd.bind hd (Finset.disjoint_empty_left _) (perform batch r)

theorem refAt_iff (rep : Represents c μ a h) :
    (raW ℕ V).RefAt (compile p) (compile q) h ↔
      ∀ r l, Output p c μ a h r l → Output q c μ a h r l := by
  constructor
  · intro ref r l out
    have hit := (ref.resolve_left (safe q rep).1).2.1 _ ⟨∅, r, l, realize rep out, rfl⟩
    obtain ⟨t, u, eq, ok⟩ := decode rep hit
    cases (Res.eq_of_mk_eq_mk_empty eq).1
    exact ok
  · intro sim
    refine .inr ⟨(safe p rep).1, fun _ ex => ?_, fun dv => ((safe p rep).2 dv).elim⟩
    obtain ⟨r, l, rfl, ev⟩ := decode rep ex
    exact ⟨∅, r, l, realize rep (sim _ _ ev), rfl⟩

end SSA.RARelease.Proofs

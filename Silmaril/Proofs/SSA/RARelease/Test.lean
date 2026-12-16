module

public import Silmaril.Proofs.SSA.RARelease.Replay

/-! Test the first release one tick after the implementation's view.
All subsequent releases can use arbitrary available slots. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RADKL

variable {n : ℕ} {V X : Type} {μ : Mem n V} {a b d : View n} {c : Tick n}

theorem spaced_ranks (μ : Mem n V) : Ranks (spaced μ) μ := by
  intro m hm l hl eq
  rw [← ranks_rank μ m hm l hl eq]
  unfold spaced
  omega

def Tight (c : Tick n) (b : View n) : List (Event n V) → Prop
  | [] => True
  | e :: _ => e.time = (encodeView c b).ts e.loc.val + 1

variable [Nominal ℕ V] {h k l : RA.WStore ℕ V} {es : List (Event n V)}

private theorem test_batch (rep : Represents (spaced μ) μ b h) (ws : List (Fin n × V)) :
    ∃ es l, es.map Event.op = ws ∧ Batch h es l ∧ Tight (spaced μ) b es := by
  cases ws with
  | nil => exact ⟨[], h, rfl, .nil, trivial⟩
  | cons op ws =>
    obtain ⟨i, v⟩ := op
    obtain ⟨H, hit, hist⟩ := rep.cells i
    let U := encodeView (spaced μ) b
    let t := U.ts i.val + 1
    have free : H.msg t = none := by
      by_contra ne
      obtain ⟨⟨val, M⟩, eq⟩ := Option.ne_none_iff_exists'.mp ne
      obtain ⟨m, _, _, e, _⟩ := (hist t val M).mp eq
      simp only [t, U, at_key, spaced] at e
      omega
    obtain ⟨k, w⟩ := issue rep.reader hit (Nat.lt_succ_self _) free v
    obtain ⟨es, l, eq, run⟩ := can_emit (keeps (owns rep) w) ws
    exact ⟨_ :: es, l, by simp [Event.op, eq], .cons w run, RA.View.set_ts_self ..⟩

private theorem first {e : Event n V} (rb : Represents c μ b h) (w : Adds h e k) :
    (encodeView c b).ts e.loc.val < e.time ∧
      ∀ j : Fin n, j ≠ e.loc → (encodeView c b).ts j.val = e.view.ts j.val := by
  obtain ⟨U, _, key, _, lt, _, pub, _⟩ := w
  cases key.symm.trans rb.reader
  exact ⟨lt, fun j ne => by rw [pub, RA.View.set_ts_ne _ _ (fun eq => ne (Fin.ext eq))]⟩

theorem forced (rb : Represents c μ b h) (rd : Represents c μ d k)
    (p : Batch h es l) (q : Batch k es l) (bound : d ≤ b ∨ Tight c b es) :
    Fits (es.map Event.op) d b := by
  have same (i : Fin n) (eq : (encodeView c d).ts i.val = (encodeView c b).ts i.val) :
      d i = b i := le_antisymm ((compare rb.ranks rd.down rb.down i).mp eq.le)
        ((compare rb.ranks rb.down rd.down i).mp eq.ge)
  cases p with
  | nil =>
    cases q
    have eq := RA.Cell.view.inj (Option.some.inj (rd.reader.symm.trans rb.reader))
    exact funext fun i => same i (by rw [eq])
  | @cons _ e _ _ _ left _ =>
    cases q with
    | cons right _ =>
      obtain ⟨lt, remote⟩ := first rd right
      refine ⟨?_, fun i ne => same i ((remote i ne).trans ((first rb left).2 i ne).symm)⟩
      rcases bound with low | tight
      · exact low _
      change e.time = _ + 1 at tight
      rw [tight] at lt
      exact (compare rb.ranks rd.down rb.down _).mp (Nat.le_of_lt_succ lt)

variable [Nominal ℕ X] [Finite V] [Finite X] {p q : Program n V X} {z : Plan n V X}

theorem test (rep : Represents (spaced μ) μ a h)
    (ref : (raW ℕ V).RefAt (compile p) (compile q) h) (ev : Eval μ p a b z) :
    ∃ d, Eval μ q a d z ∧ Fits z.writes d b := by
  obtain ⟨k, _, rb, keep⟩ := RADKL.realize rep ev
  obtain ⟨es, l, ops, batch, tight⟩ := test_batch rb z.writes
  have hit : Output p (spaced μ) μ a h z.result l :=
    ⟨b, es, k, by rwa [ops], rb, keep, batch⟩
  obtain ⟨d, fs, u, run, rd, keep', batch'⟩ := (refAt_iff rep).mp ref _ _ hit
  have eq := unique batch batch' (overlap keep keep')
  subst fs
  rw [ops] at run
  exact ⟨d, run, ops ▸ forced rb rd batch batch' (.inr tight)⟩

theorem refines_iff : (raW ℕ V).Refines (compile p) (compile q) (compatible n V) ↔
    ∀ μ a b z, ValidMem μ → Down μ a → Eval μ p a b z → ∃ d, Eval μ q a d z ∧ Fits z.writes d b := by
  refine ⟨fun ref μ a b z hm ha ev => ?_, sufficient⟩
  obtain ⟨h, rep⟩ := represents_exists hm ha (spaced_ranks μ)
  exact test rep (ref h ⟨_, _, _, rep⟩ _ _ (SepAlg.join_emp h)) ev

theorem prefix_included (ref : (raW ℕ V).Refines (compile p) (compile q) (compatible n V)) :
    Included p q := by
  apply included_iff.mpr
  intro μ a b z hm ha ev
  obtain ⟨d, run, fit⟩ := refines_iff.mp ref μ a b z hm ha ev
  exact ⟨d, run, fits_le fit⟩

end SSA.RARelease.Proofs

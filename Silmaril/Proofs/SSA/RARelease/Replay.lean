module

public import Silmaril.Proofs.SSA.RARelease.Compile
public import Silmaril.Proofs.SSA.RARelease.History

/-! Exact replay across pre-release views. The release overwrites its
own coordinate and publishes all the others. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RADKL

variable {n : ℕ} {V X : Type} {a b d : View n} {μ : Mem n V} {c : Tick n}
  {ws : List (Fin n × V)}

theorem at_key (i : Fin n) : (encodeView c a).ts i.val = c i (a i) := by
  simp [encodeView, i.isLt]

theorem compare (ord : Ranks c μ) (hd : Down μ d) (hb : Down μ b) (i : Fin n) :
    (encodeView c d).ts i.val ≤ (encodeView c b).ts i.val ↔ d i ≤ b i := by
  obtain ⟨e, he, ek, et, _⟩ := hd i
  obtain ⟨f, hf, fk, ft, _⟩ := hb i
  have cmp := ord e he f hf (ek.trans fk.symm)
  simpa only [at_key, ek, fk, et, ft] using cmp

theorem fits_le (h : Fits ws d b) : d ≤ b := by
  cases ws with
  | nil => exact (show d = b from h).le
  | cons iv _ =>
    intro j
    by_cases same : j = iv.1
    · subst j; exact h.1
    · exact (h.2 j same).le

variable [Nominal ℕ V] {h k l u : RA.WStore ℕ V} {es : List (Event n V)}

theorem overlap (left : Unchanged n h k) (right : Unchanged n h l) : Unchanged n k l :=
  fun j ne => (right j ne).trans (left j ne).symm

private theorem reset {i : Fin n} {t : ℕ} (same : ∀ j, j ≠ i → d j = b j) :
    (encodeView c d).set i.val t = (encodeView c b).set i.val t := by
  apply RA.View.ext_ts
  funext j
  by_cases eq : j = i.val
  · subst j; simp
  rw [RA.View.set_ts_ne _ _ eq, RA.View.set_ts_ne _ _ eq]
  by_cases hj : j < n
  · have ne : (⟨j, hj⟩ : Fin n) ≠ i := fun h => eq (congrArg Fin.val h)
    simp [encodeView, hj, same _ ne]
  · simp [encodeView, hj]

theorem replay_add {e : Event n V} (rb : Represents c μ b h) (rd : Represents c μ d k)
    (same : Unchanged n h k) (w : Adds h e u) (lt : (encodeView c d).ts e.loc.val < e.time)
    (remote : ∀ j, j ≠ e.loc → d j = b j) : Adds k e u := by
  obtain ⟨U, H, key, hist, _, free, pub, out⟩ := w
  cases key.symm.trans rb.reader
  refine ⟨_, H, rd.reader, (same _ (ne_of_lt e.loc.isLt)).trans hist, lt,
    free, pub.trans (reset remote).symm, ?_⟩
  rw [out]
  apply RA.Store.ext_val
  funext j
  by_cases eq : j = n
  · subst j; simp
  by_cases key : j = e.loc.val
  · subst j; simp [RA.Store.put, eq]
  · simp [RA.Store.put, eq, key, same j eq]

theorem replay (rb : Represents c μ b h) (rd : Represents c μ d k) (same : Unchanged n h k)
    (r : Batch h es l) (fit : Fits (es.map Event.op) d b) : Batch k es l := by
  cases r with
  | nil =>
    have : d = b := fit
    subst d
    have eq : k = h := by
      apply Subtype.ext
      apply RA.Store.ext_val
      funext j
      by_cases e : j = n
      · subst j; exact rd.reader.trans rb.reader.symm
      · exact same j e
    subst k
    exact .nil
  | @cons _ e u _ _ w tail =>
    have lt : (encodeView c b).ts e.loc.val < e.time := by
      obtain ⟨U, _, key, _, lt, _⟩ := w
      cases key.symm.trans rb.reader
      exact lt
    have le := (compare rb.ranks rd.down rb.down e.loc).mpr fit.1
    exact .cons (replay_add rb rd same w (le.trans_lt lt) fit.2) tail

variable [Nominal ℕ X] [Finite X] [Finite V] {p q : Program n V X}

theorem sufficient (sim : ∀ μ a b z, ValidMem μ → Down μ a → Eval μ p a b z →
    ∃ d, Eval μ q a d z ∧ Fits z.writes d b) :
    (raW ℕ V).Refines (compile p) (compile q) (compatible n V) := by
  rintro _ ⟨c, μ, a, rep⟩ _ h j
  have rh := rep.frame j
  apply (refAt_iff rh).mpr
  rintro x l ⟨b, es, k, ev, rb, same, batch⟩
  obtain ⟨d, ev', fit⟩ := sim μ a b _ rep.valid rep.down ev
  obtain ⟨u, _, rd, keep⟩ := RADKL.realize rh ev'
  exact ⟨d, es, u, ev', rd, keep, replay rb rd (overlap same keep) batch fit⟩

end SSA.RARelease.Proofs

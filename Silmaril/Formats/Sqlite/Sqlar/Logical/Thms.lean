module

public import Silmaril.Formats.Sqlite.Sqlar.Logical.Spec
public import Silmaril.Formats.Sqlite.Sqlar.Logical.Eval
import Silmaril.Proofs.Formats.Sqlite.Sqlar.Logical.Core

public section
namespace Silmaril.Formats.Sqlite.Sqlar.Logical

theorem decode_iff (sz : Int) (d : Data) (c : Content) :
    decode sz d = some c ↔ Payload sz d c :=
  Proofs.Formats.Sqlite.Sqlar.Logical.decode_iff sz d c

theorem readRows_iff (rs : List Row) (es : List Entry) :
    readRows rs = some es ↔ Reads rs es :=
  Proofs.Formats.Sqlite.Sqlar.Logical.readRows_iff rs es

/-- Includes all errors, previews and proposed changes. -/
theorem eval_iff (l : Limits) (q : Request) (o : Observations) (out : Result) :
    eval l q o = out ↔ Spec l q o out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.eval_iff l q o out

theorem check_iff (l : Limits) (q : Request) (o : Observations) (out : Result) :
    check l q o out = true ↔ Spec l q o out := by
  simp only [check, decide_eq_true_eq, eval_iff]

theorem deterministic {l : Limits} {q : Request} {o : Observations} {a b : Result}
    (ha : Spec l q o a) (hb : Spec l q o b) : a = b :=
  ((eval_iff ..).mpr ha).symm.trans ((eval_iff ..).mpr hb)

/-- Listing, removal and previews cannot depend on filesystem evidence. -/
theorem archive_suffices (l : Limits) (q : Request) {a b : Observations}
    (same : a.archive = b.archive) (skip : q.op ≠ .extract ∨ q.dryrun = true) :
    eval l q a = eval l q b :=
  Proofs.Formats.Sqlite.Sqlar.Logical.archive_suffices l q same skip

/-- Each proposed write requires explicit negative evidence at its root. -/
theorem extract_vacant {l : Limits} {q : Request} {o : Observations} {names : List String}
    {writes : Filesystem} (h : Spec l q o (.ok (.extracted names writes)))
    {p : String} {n : Node} (hp : (p, n) ∈ writes) : top p ∈ o.vacant :=
  Proofs.Formats.Sqlite.Sqlar.Logical.extract_vacant h hp

/-- Given a valid lifetime view, the whole destination subtree is absent
and its root unreserved at every step of the pure invocation. -/
theorem extract_fresh {l : Limits} {q : Request} {o : Observations} {steps : Nat}
    {v : Fin (steps + 1) → View} (valid : Stable o v)
    {names : List String} {writes : Filesystem} (h : eval l q o = .ok (.extracted names writes))
    {p : String} {n : Node} (hp : (p, n) ∈ writes) (t : Fin (steps + 1)) :
    (v t).fs (top p) = none ∧ (v t).reserved (top p) = false ∧
      ∀ s, top s = top p → (v t).fs s = none := by
  obtain ⟨absent, free⟩ := valid.vacant t _ (extract_vacant ((eval_iff ..).mp h) hp)
  exact ⟨absent, free, fun s hs => valid.roots t s (hs ▸ absent)⟩

theorem within_unlimited (q : Request) (o : Observations) : Within unlimited q o := by
  simp [Within, PathFits, Fits, unlimited]
  intro r _
  cases h : r.data <;> simp [PayloadFits, PathFits, Fits, unlimited, h]

theorem limit_iff (l : Limits) (q : Request) (o : Observations) :
    Spec l q o (.error .limit) ↔ q.op.adds = false ∧ ¬Within l q o :=
  Proofs.Formats.Sqlite.Sqlar.Logical.limit_iff l q o

theorem unlimited_no_limit (q : Request) (o : Observations) : eval unlimited q o ≠ .error .limit := by
  rw [ne_eq, eval_iff, limit_iff]
  exact fun h => h.2 (within_unlimited q o)

theorem relaxes_unlimited (l : Limits) : Relaxes l unlimited := by
  intro k n _
  rfl

theorem within_mono {l k : Limits} (h : Relaxes l k) {q : Request} {o : Observations}
    (p : Within l q o) : Within k q o :=
  Proofs.Formats.Sqlite.Sqlar.Logical.within_mono h p

/-- Pointwise cap relaxation preserves every outcome except a resource rejection. -/
theorem spec_relax {l k : Limits} {q : Request} {o : Observations} {out : Result}
    (h : Relaxes l k) (s : Spec l q o out) (hn : out ≠ .error .limit) : Spec k q o out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.spec_relax h s hn

theorem eval_relax {l k : Limits} (h : Relaxes l k) (q : Request) (o : Observations)
    (hn : eval l q o ≠ .error .limit) : eval k q o = eval l q o :=
  (eval_iff ..).mpr (spec_relax h ((eval_iff ..).mp rfl) hn)

theorem supported_path (s : String) :
    relative s ↔ safePath s ∧ PathFits supported s :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_path s

/-- Within the adapter's logical caps, row admission agrees with the existing model. -/
theorem supported_member_iff {q : Request} {o : Observations} (bounds : Within supported q o) {r : Row}
    (mem : r ∈ o.archive) (c : Content) : shape r ∧ Payload r.sz r.data c ↔ Valid r c :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_member_iff bounds mem c

theorem picks_eq_selected (q : Request) (m : Member) :
    picks q m.row = selected q m := rfl

theorem pathNode_eq_member (m : Member) :
    Entry.pathNode ⟨m.row, m.content⟩ = (m.name, m.node) := rfl

end Silmaril.Formats.Sqlite.Sqlar.Logical

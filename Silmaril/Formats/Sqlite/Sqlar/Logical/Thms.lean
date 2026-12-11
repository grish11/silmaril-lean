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

/-- Includes all errors, previews and changes to the observed state. -/
theorem eval_iff (l : Limits) (i : Input) (out : Result) :
    eval l i = out ↔ Spec l i out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.eval_iff l i out

theorem check_iff (l : Limits) (i : Input) (out : Result) :
    check l i out = true ↔ Spec l i out := by
  simp only [check, decide_eq_true_eq, eval_iff]

theorem deterministic {l : Limits} {i : Input} {a b : Result}
    (ha : Spec l i a) (hb : Spec l i b) : a = b :=
  ((eval_iff ..).mpr ha).symm.trans ((eval_iff ..).mpr hb)

theorem within_unlimited (i : Input) : Within unlimited i := by
  simp [Within, PathFits, Fits, unlimited]
  intro r _
  cases h : r.data <;> simp [PayloadFits, PathFits, Fits, unlimited, h]

theorem limit_iff (l : Limits) (i : Input) :
    Spec l i (.error .limit) ↔ i.cmd.op.adds = false ∧ ¬Within l i :=
  Proofs.Formats.Sqlite.Sqlar.Logical.limit_iff l i

theorem unlimited_no_limit (i : Input) : eval unlimited i ≠ .error .limit := by
  rw [ne_eq, eval_iff, limit_iff]
  exact fun h => h.2 (within_unlimited i)

theorem relaxes_unlimited (l : Limits) : Relaxes l unlimited := by
  intro k n _
  rfl

theorem within_mono {l k : Limits} (h : Relaxes l k) {i : Input}
    (p : Within l i) : Within k i :=
  Proofs.Formats.Sqlite.Sqlar.Logical.within_mono h p

/-- Pointwise cap relaxation preserves every outcome except a resource rejection. -/
theorem spec_relax {l k : Limits} {i : Input} {out : Result}
    (h : Relaxes l k) (s : Spec l i out) (hn : out ≠ .error .limit) : Spec k i out :=
  Proofs.Formats.Sqlite.Sqlar.Logical.spec_relax h s hn

theorem eval_relax {l k : Limits} (h : Relaxes l k) (i : Input)
    (hn : eval l i ≠ .error .limit) : eval k i = eval l i :=
  (eval_iff ..).mpr (spec_relax h ((eval_iff ..).mp rfl) hn)

theorem supported_path (s : String) :
    relative s ↔ safePath s ∧ PathFits supported s :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_path s

/-- Within the adapter's logical caps, row admission agrees with the existing model. -/
theorem supported_member_iff {i : Input} (bounds : Within supported i) {r : Row}
    (mem : r ∈ i.archive) (c : Content) : shape r ∧ Payload r.sz r.data c ↔ Valid r c :=
  Proofs.Formats.Sqlite.Sqlar.Logical.supported_member_iff bounds mem c

theorem picks_eq_selected (q : Request) (m : Member) :
    picks q m.row = selected q m := rfl

theorem pathNode_eq_member (m : Member) :
    Entry.pathNode ⟨m.row, m.content⟩ = (m.name, m.node) := rfl

end Silmaril.Formats.Sqlite.Sqlar.Logical

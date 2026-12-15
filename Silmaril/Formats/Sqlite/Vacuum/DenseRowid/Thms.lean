module

public import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Defs

public section
namespace Silmaril.Formats.Sqlite.Vacuum.DenseRowid

open ReplayImage (Rows)

variable {xs ys : Rows}

theorem Ranked.length_eq (h : Ranked xs ys) : ys.length = xs.length := by
  simpa using congrArg List.length h.2.2

theorem Ranked.source_order (h : Ranked xs ys) :
    (xs.map (·.1.toInt)).Pairwise (· < ·) :=
  h.2.1.pairwise

/-- Lists have equal length. Each signed source position maps to its one-based
rank with exactly the same record bytes. The old key need not match. -/
theorem Ranked.at_rank (h : Ranked xs ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    ys[i].1.toInt = (↑(i+1) : Int) ∧ ys[i].2 = xs[i].2 := by
  have eq := List.getElem_of_eq h.2.2 (i := i) (by simpa using hy)
  simpa only [List.getElem_map, List.getElem_zipIdx, Prod.mk.injEq, Nat.add_comm 1] using eq

variable {source output : Bytes} {input obs : ResolvedPlan.Metadata} {limits : BTree.Wire.Tree.Limits}
variable {before : ResolvedPlan.Verified source input limits} {into? : Option String}

theorem Candidate.only_contents (c : Candidate before output obs into?) :
    c.after.db.observation = { before.db.observation with
      objects := before.db.observation.objects.map fun e =>
        { e with contents? := some (.table c.fresh.rows) } } := by
  rw [c.old.catalog]
  exact c.observation

theorem Single.no_metadata (s : Single before) : input = [] := by
  have h := before.plan.supplied
  rw [s.entries] at h
  exact List.perm_nil.mp h.symm

/-- With the same column and decoded field, changing the implicit key cannot
change this declared-column read. This says nothing about a key lookup. -/
theorem Single.read_eq (s : Single before) (i : Fin s.table.cols.length) (a b : Int64) (v : Value) :
    (s.table.cols.get i).read? a v = (s.table.cols.get i).read? b v := by
  have h := s.table.flags i
  simp [s.plain] at h
  simp [File.LeafCatalog.Column.read?, h]

theorem reject_into (path : String) :
    replay before output obs (some path) = .error .into := by
  rfl

end Silmaril.Formats.Sqlite.Vacuum.DenseRowid

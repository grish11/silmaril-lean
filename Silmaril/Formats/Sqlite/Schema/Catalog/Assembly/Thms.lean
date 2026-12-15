module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Defs
public import Silmaril.Formats.Sqlite.Schema.Catalog.Thms
public import Silmaril.Formats.Sqlite.BTree.Query.Assembly.Defs
public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.Catalog.Assembly.Read

public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

variable {count : Nat} {a : BTree.Wire.Tree.Assembly} {rows : Stored}

/-- Unlike the text-only projection, query rows retain every key and field. -/
theorem Stored.queryRows_injective : Function.Injective Stored.queryRows := by
  intro xs ys eq
  have h := congrArg (List.map (fun r : Int × List Value => (Int64.ofInt r.1, r.2))) eq
  simpa [Stored.queryRows, Function.comp_def] using h

/-- Equality on the complete ordered query projection, including NULL fields.
An arbitrary assembly carries no file provenance. -/
theorem ofAssembly?_query (ok : ofAssembly? count a = some rows) :
    a.root = 1 ∧ a.family = .table ∧
    BTree.Query.tableEntries? .utf8 a.entries = some rows.queryRows ∧
    rows.queryRows.Pairwise (fun x y => x.1 < y.1) :=
  Proofs.Formats.Sqlite.Schema.Catalog.query ok

variable {image : File.Image} {limits : BTree.Wire.Tree.Limits}

/-- Two independently certified assemblies of the same image and root
have identical projections, including simultaneous failure. -/
theorem ofAssembly?_eq_of_rooted {b : BTree.Wire.Tree.Assembly} {c d : Nat → Prop}
    (ha : BTree.Rooted.Assembles (BTree.Rooted.ImagePageAt image) 1 c a)
    (hb : BTree.Rooted.Assembles (BTree.Rooted.ImagePageAt image) 1 d b) :
    ofAssembly? image.pageCount a = ofAssembly? image.pageCount b :=
  congrArg (ofAssembly? image.pageCount) (ha.image_unique hb).1

/-- With reader evidence for the same image, the storage query yields exactly
the catalog projection. No column defaults or alias expansion are applied. -/
theorem ofAssembly?_readTable (t : Integrity.WholeImage.ReadTree image limits)
    (enc : image.header.encoding = .utf8) (ok : ofAssembly? image.pageCount t.assembly = some rows) :
    BTree.Query.readTable? image 1 limits = some (BTree.Query.ReadModel.ofList rows.queryRows) := by
  obtain ⟨root, family, decoded, _⟩ := ofAssembly?_query ok
  have read := t.read
  rw [root] at read
  simp [BTree.Query.readTable?, read, Except.toOption, family, enc, decoded]

/-- On the common domain, the assembly projection recognizes exactly the
structural catalog. Equality is needed only for keys and optional fields,
not for cell offsets and sizes, which WholeImage erases. -/
theorem ofAssembly?_iff (t : Integrity.WholeImage.ReadTree image limits)
    {h : Integrity.Header} {tree : Integrity.Tree.BTree} {cs : List Integrity.Cell}
    (enc : h.encoding = 1) (fmt : 1 ≤ h.schemaFormat ∧ h.schemaFormat ≤ 4)
    (countEq : image.pageCount = h.pageCount)
    (ht : Integrity.Tree.TableTree image.source h 1 tree)
    (root : t.assembly.root = 1) (number : t.assembly.tree.number = 1)
    (cells : Integrity.WholeImage.tableCells? t.assembly = some cs)
    (same : cs.map (fun c => (c.rowid, c.fields)) = tree.rows.map (fun c => (c.rowid, c.fields))) :
    ofAssembly? image.pageCount t.assembly = some rows ↔ RepresentsAt false rows image.source h := by
  rw [Proofs.Formats.Sqlite.Schema.Catalog.overlap t enc fmt countEq ht root number cells same,
    readAt?_iff]

end Silmaril.Formats.Sqlite.Schema.Catalog

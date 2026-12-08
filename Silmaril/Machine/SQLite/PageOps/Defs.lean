module

public import Silmaril.Machine.SqliteVfs.PageRead.Defs

/-! # Physical page operations (`Silmaril.Machine.SQLite.PageOps`)

A swappable monadic interface for reading and writing fixed-size database pages,
positioned between the byte-level VFS (`Silmaril.Machine.SqliteVfs`) and the
logical page store (`Silmaril.Semantics.Page`).

## Scope

PageOps operates at the **physical page boundary**: it addresses pages by 1-based
page number and a fixed page size (from the SQLite file header), and returns
typed errors for short reads, wrong page sizes, and ordinary I/O faults. It does
*not* interpret page content (B-tree nodes, overflow chains) — that is the
concern of the logical store layer above.

## Error discipline

`PageOps.Error` distinguishes:
- `shortRead`: the backing file is shorter than the requested page extent.
- `wrongPageSize`: the returned buffer length does not match the page size.
- `invalidPage`: the page number is out of the valid range (must be ≥ 1).
- `io`: an underlying I/O error from the VFS layer.

## Interpreters

- **`StateM` interpreter** (`PageOps.StateM`): a pure `Fin`-indexed page array.
  Writes update the array; reads return the stored content. No I/O errors are
  possible. Used for specification and testing.

- **`Free` interpreter** (`PageOps.Free`): a free-monad representation of page
  operations, suitable for equational reasoning and trace analysis.

- **VFS bridge** (future, coordinated with VFS task f53ad85a): lifts
  `SqliteVfs.PageRead.fill` and the write path into this interface.

## Roundtrip

`writeRead_roundtrip` (in `Thms`): writing page `p` with content `bs` and then
reading page `p` returns `bs`, in the `StateM` interpreter.

## Coordination

- Does not import or modify `Session/{Defs,Thms}`, `Vfs/{Defs,Thms}`, CLI, or
  the sparse storage core.
- The VFS bridge is a future obligation, coordinated with VFS task f53ad85a.
- The session-level integration is coordinated with session task 7fa92791.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.PageOps

open Silmaril.Machine.SqliteVfs

/-! ## Page addressing -/

/-- A page number and size for physical page I/O. Page numbers are 1-based
(SQLite convention). -/
structure PageAddr where
  /-- 1-based page number. -/
  number : Nat
  /-- Page size in bytes (from the file header). -/
  size : Nat
  deriving DecidableEq, Repr

/-- The byte offset of a page in the database file. -/
def PageAddr.offset (addr : PageAddr) : Nat := (addr.number - 1) * addr.size

/-- A page address is valid when the page number is positive and the size is
positive. This is the minimum admission criterion; the VFS layer imposes
additional range checks. -/
def PageAddr.Valid (addr : PageAddr) : Prop := 0 < addr.number ∧ 0 < addr.size

instance (addr : PageAddr) : Decidable addr.Valid := by
  unfold PageAddr.Valid; infer_instance

/-! ## Error type -/

/-- Typed errors for page-level I/O. These are distinct from the byte-level
VFS errors and from the logical page-store faults. -/
inductive Error where
  /-- The backing file is shorter than the requested page extent. -/
  | shortRead
  /-- The returned buffer length does not match the expected page size. -/
  | wrongPageSize
  /-- The page number is not in the valid range (must be ≥ 1). -/
  | invalidPage
  /-- An underlying I/O error propagated from the VFS layer. -/
  | io (reason : SqliteVfs.Error)
  deriving DecidableEq, Repr

/-! ## Free monad -/

/-- Page-level operations as a simple request type. -/
inductive Op where
  /-- Read the page at the given address. -/
  | read (addr : PageAddr)
  /-- Write the given bytes to the page at the given address. -/
  | write (addr : PageAddr) (content : Bytes)
  /-- Query the number of pages (file size ÷ page size). -/
  | pageCount (pageSize : Nat)

/-- The result type of each operation. -/
def Op.Result : Op → Type
  | .read _ => Except Error Bytes
  | .write .. => Except Error Unit
  | .pageCount _ => Except Error Nat

/-- A free monad over page operations. Suitable for equational reasoning
and trace analysis without committing to a concrete backing. -/
inductive Free (α : Type) where
  | ret (value : α)
  | step (op : Op) (next : Op.Result op → Free α)

namespace Free

instance : Pure Free := ⟨.ret⟩

def seq {α β : Type} (p : Free α) (f : α → Free β) : Free β :=
  match p with
  | .ret v => f v
  | .step op next => .step op (fun r => Free.seq (next r) f)

instance : Bind Free := ⟨Free.seq⟩

/-- Read a page. -/
def read (addr : PageAddr) : Free (Except Error Bytes) :=
  .step (.read addr) .ret

/-- Write a page. -/
def write (addr : PageAddr) (content : Bytes) : Free (Except Error Unit) :=
  .step (.write addr content) .ret

/-- Query the page count. -/
def pageCount (pageSize : Nat) : Free (Except Error Nat) :=
  .step (.pageCount pageSize) .ret

end Free

/-! ## Pure state interpreter -/

/-- A finite page store: a total function from page number to optional content.
Pages outside the domain are `none`. -/
structure PageStore where
  /-- The fixed page size in bytes for this store. -/
  pageSize : Nat
  /-- Number of allocated pages. -/
  count : Nat
  /-- Page content by 1-based page number. `none` for absent/uninitialized pages. -/
  pages : Nat → Option Bytes

namespace PageStore

/-- An empty store with no pages. -/
def empty (pageSize : Nat) : PageStore :=
  ⟨pageSize, 0, fun _ => none⟩

/-- A store with `n` pages, all initialized to `init`. -/
def uniform (pageSize : Nat) (n : Nat) (init : Bytes) : PageStore :=
  ⟨pageSize, n, fun k => if 1 ≤ k ∧ k ≤ n then some init else none⟩

/-- Read a page. Returns an error for invalid addresses, absent pages, or
wrong-sized content. -/
def readPage (store : PageStore) (addr : PageAddr) : Except Error Bytes :=
  if ¬ addr.Valid then .error .invalidPage
  else if addr.size ≠ store.pageSize then .error .wrongPageSize
  else match store.pages addr.number with
    | none => .error .shortRead
    | some bytes =>
      if bytes.length = addr.size then .ok bytes
      else .error .wrongPageSize

/-- Write a page. Returns an error for invalid addresses, wrong-sized content,
or page numbers beyond the current extent. -/
def writePage (store : PageStore) (addr : PageAddr) (content : Bytes) :
    Except Error PageStore :=
  if ¬ addr.Valid then .error .invalidPage
  else if addr.size ≠ store.pageSize then .error .wrongPageSize
  else if content.length ≠ addr.size then .error .wrongPageSize
  else if addr.number > store.count then .error .shortRead
  else .ok { store with
    pages := fun k => if k = addr.number then some content else store.pages k }

/-- Query the page count. -/
def queryPageCount (store : PageStore) (pageSize : Nat) : Except Error Nat :=
  if pageSize = 0 then .error .invalidPage
  else if pageSize ≠ store.pageSize then .error .wrongPageSize
  else .ok store.count

end PageStore

/-- Run a `Free` program against a `PageStore`, threading state. -/
def Free.runState {α : Type} : Free α → PageStore → Except Error α × PageStore
  | .ret v, store => (.ok v, store)
  | .step (.read addr) next, store =>
    let result := store.readPage addr
    Free.runState (next result) store
  | .step (.write addr content) next, store =>
    match store.writePage addr content with
    | .error e =>
      Free.runState (next (.error e)) store
    | .ok newStore =>
      Free.runState (next (.ok ())) newStore
  | .step (.pageCount pageSize) next, store =>
    let result := store.queryPageCount pageSize
    Free.runState (next result) store

/-! ## VFS adapter (read path) -/

/-- Lift a `SqliteVfs.PageRead.Page` to a `PageAddr`. -/
def PageAddr.ofPageRead (page : PageRead.Page) : PageAddr :=
  ⟨page.number, page.size⟩

/-- Lift the VFS `PageRead.FillError` to a `PageOps.Error`. -/
def Error.ofFillError : PageRead.FillError → Error
  | .unavailableSlot => .invalidPage
  | .invalidPage => .invalidPage
  | .shortRead => .shortRead
  | .wrongLength => .wrongPageSize
  | .vfs reason => .io reason

/-! ## Checked examples (definitions only; proofs in Thms) -/

/-- A store with two 4-byte pages for the roundtrip example. -/
def exampleStore : PageStore :=
  PageStore.uniform 4 2 [0, 0, 0, 0]

/-- The address of page 1 at size 4. -/
def exampleAddr : PageAddr := ⟨1, 4⟩

/-- The content to write in the roundtrip example. -/
def exampleContent : Bytes := [0x41, 0x42, 0x43, 0x44]

/-- Write then read: the program used in the roundtrip example. -/
def writeReadProgram (addr : PageAddr) (content : Bytes) :
    Free (Except Error Bytes) :=
  .step (.write addr content) fun
    | .error e => .ret (.error e)
    | .ok () => .step (.read addr) .ret

end Silmaril.Machine.SQLite.PageOps

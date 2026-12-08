module

public import Silmaril.Machine.SQLite.PageOps.Defs

/-! # PageOps roundtrip proof

The write→read roundtrip for the pure `PageStore` interpreter: writing
content to a valid page and then reading it back yields the same content.

Also: checked examples demonstrating short read, wrong page size, and
invalid page errors.
-/

public section

namespace Silmaril.Proofs.Machine.SQLite.PageOps

open Silmaril.Machine.SQLite.PageOps
open Silmaril.Machine.SqliteVfs (Bytes)

/-! ## Helper lemma: writePage succeeds under the stated preconditions -/

private theorem writePage_ok
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    store.writePage addr content =
      .ok { pageSize := store.pageSize, count := store.count,
            pages := fun k => if k = addr.number then some content else store.pages k } := by
  unfold PageStore.writePage
  simp [hValid, hSizeMatch, hContentLen, Nat.not_lt.mpr hInRange]

/-! ## General roundtrip -/

/-- After a successful write, reading the same address returns the written content. -/
theorem writeRead_roundtrip
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    ∃ newStore,
      store.writePage addr content = .ok newStore ∧
      newStore.readPage addr = .ok content := by
  refine ⟨_, writePage_ok store addr content hValid hSizeMatch hContentLen hInRange, ?_⟩
  unfold PageStore.readPage
  simp [hValid, hSizeMatch, hContentLen]

/-! ## Checked examples: readPage errors -/

/-- Reading an absent page (number 5 in a 2-page store) yields `shortRead`. -/
theorem readPage_absent :
    exampleStore.readPage ⟨5, 4⟩ = .error .shortRead := rfl

/-- Reading with the wrong page size yields `wrongPageSize`. -/
theorem readPage_wrongSize :
    exampleStore.readPage ⟨1, 8⟩ = .error .wrongPageSize := rfl

/-- Reading page 0 (invalid in SQLite's 1-based numbering) yields `invalidPage`. -/
theorem readPage_zero :
    exampleStore.readPage ⟨0, 4⟩ = .error .invalidPage := rfl

/-! ## Checked examples: writePage errors -/

/-- Writing a buffer of the wrong length yields `wrongPageSize`. -/
theorem writePage_wrongLen :
    exampleStore.writePage exampleAddr [0x41, 0x42] = .error .wrongPageSize := rfl

/-- Writing beyond the page count yields `shortRead` (file too short). -/
theorem writePage_beyond :
    exampleStore.writePage ⟨5, 4⟩ [0, 0, 0, 0] = .error .shortRead := rfl

/-! ## Free interpreter roundtrip -/

/-- Writing `[0x41, 0x42, 0x43, 0x44]` to page 1 of a 2-page store and reading
it back yields the written bytes. Exercises the `Free.runState` interpreter. -/
theorem writeRead_free_roundtrip :
    let (result, _) := (writeReadProgram exampleAddr exampleContent).runState exampleStore
    result = .ok (.ok exampleContent) := by
  unfold writeReadProgram exampleAddr exampleContent exampleStore
  simp [Free.runState, PageStore.writePage, PageStore.readPage, PageAddr.Valid, PageStore.uniform]

/-! ## VFS error adapter -/

/-- The VFS fill-error adapter maps each variant correctly. -/
example : Error.ofFillError .shortRead = .shortRead := rfl
example : Error.ofFillError .wrongLength = .wrongPageSize := rfl
example : Error.ofFillError .invalidPage = .invalidPage := rfl
example : Error.ofFillError .unavailableSlot = .invalidPage := rfl
example : Error.ofFillError (.vfs .ioRead) = .io .ioRead := rfl

end Silmaril.Proofs.Machine.SQLite.PageOps

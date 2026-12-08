module

public import Silmaril.Machine.SQLite.PageOps.Defs
import Silmaril.Proofs.Machine.SQLite.PageOps.Roundtrip

public section

namespace Silmaril.Machine.SQLite.PageOps

open Silmaril.Machine.SqliteVfs (Bytes)

/-- After a successful write, reading the same address returns the written content.

Preconditions:
- The page address is valid (number ≥ 1, size > 0).
- The page size matches the store's configured page size.
- The content length equals the page size.
- The page number is within the store's current page count.

This is the fundamental soundness property of the `PageStore` interpreter:
the write path and read path agree on page content. -/
theorem writeRead_roundtrip
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    ∃ newStore,
      store.writePage addr content = .ok newStore ∧
      newStore.readPage addr = .ok content :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeRead_roundtrip store addr content
    hValid hSizeMatch hContentLen hInRange

/-- Reading an absent page yields `shortRead`. -/
theorem readPage_absent :
    exampleStore.readPage ⟨5, 4⟩ = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_absent

/-- Reading with the wrong page size yields `wrongPageSize`. -/
theorem readPage_wrongSize :
    exampleStore.readPage ⟨1, 8⟩ = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_wrongSize

/-- Reading page 0 (invalid 1-based number) yields `invalidPage`. -/
theorem readPage_zero :
    exampleStore.readPage ⟨0, 4⟩ = .error .invalidPage :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_zero

/-- Writing a buffer of the wrong length yields `wrongPageSize`. -/
theorem writePage_wrongLen :
    exampleStore.writePage exampleAddr [0x41, 0x42] = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writePage_wrongLen

/-- Writing beyond the page count yields `shortRead`. -/
theorem writePage_beyond :
    exampleStore.writePage ⟨5, 4⟩ [0, 0, 0, 0] = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writePage_beyond

/-- The free interpreter's write→read roundtrip returns the written bytes. -/
theorem writeRead_free_roundtrip :
    let (result, _) := (writeReadProgram exampleAddr exampleContent).runState exampleStore
    result = .ok (.ok exampleContent) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeRead_free_roundtrip

end Silmaril.Machine.SQLite.PageOps

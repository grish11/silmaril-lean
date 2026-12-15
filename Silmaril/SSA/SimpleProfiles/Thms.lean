module

public import Silmaril.SSA.SimpleProfiles.SQLite
public import Silmaril.SSA.SimpleProfiles.Memory
public import Silmaril.SSA.SimpleProfiles.Calls

/-! # Rewrites and footprints for simple SSA functions -/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI hiding Ty pthreadMutexEnter
open SQLite.CallsABI renaming Ty → Scalar

variable {α β : Type}

/-- Every pure tree is exactly one leaf. In particular, it cannot issue
a request whose interpretation might depend on or change ambient state. -/
theorem scalar_done (p : Tree scalar α) : p = .done p.value := by
  cases p with
  | done => rfl
  | ask op => exact Empty.elim op

theorem version_tree : versionBody.tree () = sqlite3_libversion_number := rfl

theorem length_tree (p : BitVec 64) :
    lengthBody.tree (p, ()) = sqlite3_str_length p := by
  by_cases h : p = 0#64 <;>
    simp [Body.tree, lengthBody, denote, inputs, lookup, Tree.bind, PureOp.eval,
      sqlite3_str_length, h] <;> rfl

theorem fileSize_tree (p out : BitVec 64) :
    fileSizeBody.tree (p, out, ()) = memjrnlFileSize p out := rfl

theorem enter_tree (p : BitVec 64) :
    enterBody.tree (p, ()) = pthreadMutexEnter p := rfl

end Silmaril.SSA.SimpleProfiles

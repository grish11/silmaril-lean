module

public import Silmaril.SSA.SimpleProfiles.Syntax

/-! # SQLite 3.54.1 as terms of Neel Krishnaswami's typed λ_iter

These four bodies are hand-lifted. The public theorems connect their
interpretations to the normal forms in `SimpleProfiles.Defs`.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI

def versionBody : Body scalar .pure ⟨[], some .i32⟩ where
  term := .pop (S := scalar.ssa) (PureOp.lit .i32 3054001#32) .unit
  finite := by simp [acyclic]

/-- The case payload binds a unit. The original pointer is one slot deeper. -/
def lengthBody : Body memory .imp ⟨[.ptr], some .i32⟩ where
  term := .case (.pop (S := memory.ssa) PureOp.isNull (.var .z))
    (.pop (S := memory.ssa) (PureOp.lit .i32 0#32) .unit)
    (.eop (S := memory.ssa) (Access.load .i32 24) (.pair (.var (.s .z)) .unit))
  finite := by simp [acyclic]

/-- The load binds an immutable snapshot before the output store. -/
def fileSizeBody : Body memory .imp ⟨[.ptr, .ptr], some .i32⟩ where
  term := .let_ (.eop (S := memory.ssa) (Access.load .i64 24) (.pair (.var .z) .unit))
    (.let_ (.eop (S := memory.ssa) (Access.store .i64 0) (.pair (.var (.s (.s .z))) (.pair (.var .z) .unit)))
      (.pop (S := memory.ssa) (PureOp.lit .i32 0#32) .unit))
  finite := by simp [acyclic]

/-- The foreign call binds an int. The SQLite wrapper returns void. -/
def enterBody : Body (wrappers [pthreadMutexLock]) .imp ⟨[.ptr], none⟩ where
  term := .let_ (.eop lockSite (.pair (.var .z) .unit)) .unit
  finite := by simp [acyclic]

end Silmaril.SSA.SimpleProfiles

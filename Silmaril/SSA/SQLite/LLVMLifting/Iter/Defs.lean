module

public import Silmaril.SSA.SQLite.LLVMLifting.Defs
public import Silmaril.SSA.SimpleProfiles.Thms

/-! # Proof-producing translation into Neel Krishnaswami's λ_iter

The target is a closed function body with exactly the original prototype.
It can be used on every argument satisfying the LLVM erasure conditions.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting

open CallsABI (Env Site)
open SimpleProfiles (scalar memory wrappers PureOp Access acyclic)

def Kind.effect : Kind → _root_.SSA.Eff
  | .pure => .pure
  | .mem | .helper => .imp

structure Program (b : Body) (env : Env) where
  permit : b.Permitted env
  target : SimpleProfiles.Body (b.kind.dialect env) b.kind.effect b.sig
  agrees : ∀ a, target.tree a = b.lower env permit a

def literalBody (v : BitVec 32) : SimpleProfiles.Body scalar .pure ⟨[], some .i32⟩ where
  term := .pop (S := scalar.ssa) (PureOp.lit .i32 v) .unit
  finite := by simp [acyclic]

def fieldBody (off : Nat) : SimpleProfiles.Body memory .imp ⟨[.ptr], some .i32⟩ where
  term := .eop (S := memory.ssa) (Access.load .i32 off) (.pair (.var .z) .unit)
  finite := by simp [acyclic]

def Output.arg : (o : Output) → _root_.SSA.Var (S := memory.ssa) (o.params.map .base) (.base .ptr)
  | .second => .s .z
  | .fourth => .s (.s (.s .z))

def clearBody (o : Output) : SimpleProfiles.Body memory .imp ⟨o.params, some .i32⟩ where
  term := .let_ (.eop (S := memory.ssa) (Access.store .i32 0)
      (.pair (.var o.arg) (.pair (.pop (S := memory.ssa) (PureOp.lit .i32 0#32) .unit) .unit)))
    (.pop (S := memory.ssa) (PureOp.lit .i32 0#32) .unit)
  finite := by simp [acyclic]

def discardBody (c : Mutex) {env : Env} (ok : CallsABI.Admits env c.decl) :
    SimpleProfiles.Body (wrappers env) .imp ⟨[.ptr], none⟩ where
  term := .let_ (.eop (S := (wrappers env).ssa) (Site.mk c.decl ok) (.pair (.var .z) .unit)) .unit
  finite := by simp [acyclic]

/-- The shared scalar signature does not include bitwise AND.
Use the existing nullable field and file-size terms for those shapes. -/
def Body.compile? (env : Env) : (b : Body) → Option (Program b env)
  | .constant _ v => some ⟨trivial, literalBody v, fun _ => rfl⟩
  | .roundup => none
  | .read _ f => some ⟨trivial, fieldBody f.offset, fun _ => rfl⟩
  | .readOrZero f =>
    if same : f.offset = 24 then
      some ⟨trivial, SimpleProfiles.lengthBody, by
        rintro ⟨p, ⟨⟩⟩
        cases f; cases same
        exact SimpleProfiles.length_tree p⟩
    else none
  | .clear out => some ⟨trivial, clearBody out, by cases out <;> intro a <;> rfl⟩
  | .copySize => some ⟨trivial, SimpleProfiles.fileSizeBody, fun _ => rfl⟩
  | .discard c =>
    if ok : CallsABI.Admits env c.decl then some ⟨ok, discardBody c ok, fun _ => rfl⟩
    else none

end Silmaril.SSA.SQLite.LLVMLifting

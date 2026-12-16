module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

/-!
# Two concurrent writes without a lock

New client of Neel Krishnaswami's standard CSL. The child is the
two-input version of `Std.child1`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

abbrev inputs : Ctx sig := [Ty.base SBase.loc, Ty.base SBase.loc]

def child : CTm (thr A) inputs (.arr .unit) .reg :=
  .op SEOp.write (.pair (.var .z) (numT 1)) (.app .stoup .unit)

/-- Give the first location to the child. Write the second before join,
then read the recovered first byte. -/
def program : CTm (thr A) inputs (.arr (Ty.base SBase.val)) .reg :=
  .fork (cellF .z 0) (cellF .z 1) child
    (.op SEOp.write (.pair (.var (.s (.s .z))) (numT 2))
      (.join (.var (.s .z))
        (.op SEOp.read (.var (.s (.s .z))) (.app .stoup (.var .z)))))

def pre : CAssn (thr A) inputs :=
  (cellF .z 0).assn.star ((cellF (.s .z) 0).assn.star (obsA (thr A) _ ⊤ ∅))

/-- The result is 1 and the root gets both updated locations back. -/
def post : CAssn (thr A) (Ty.base SBase.val :: inputs) :=
  ((liftA (thr A) (isNum (.var .z) 1)).star (cellF (.s .z) 1).assn).star
    ((obsA (thr A) _ ⊤ ∅).star (cellF (.s (.s .z)) 2).assn)

def effect : Fx :=
  Fx.both Fx.nbOnly (Fx.both eff1c (Fx.both Fx.detNb (Fx.both Fx.none (Fx.both Fx.one Fx.one))))

/-- Initial bytes at a pair of consecutive addresses. -/
def heap (a : Nat) : Heap Nat := (Heap.single a (.num 0)).set (a + 1) (.num 0)

def bytes (a : Nat) : Silmaril.X86.MemoryModel.Tso.Mem :=
  fun x => if x = a ∨ x = a + 1 then some 0 else none

/-- Location terms for the initial two-byte range. -/
def locations (a : Nat) : Bytes.Locations inputs :=
  fun x => if x = a then .var .z else .var (.s .z)

def env (a : Nat) : (model Nat).env inputs := ((PUnit.unit, a + 1), a)

def source (a : Nat) : MixedScheduler.Source (Val Nat) :=
  RAModelBridge.start 0 (program.den (env a)) (heap a)

def initial (a : Nat) : InfiniteScheduler.RawState (Val Nat) :=
  (MixedScheduler.site (source a), RaceUB.Protocol.initial (fun t => t == 0))

/-- Either write can go first. Choose a child name fresh for both bytes and the root. -/
def word (a : Nat) (childFirst : Bool) : List (RaceUB.Action Nat) :=
  let t := a + 2
  let c := RaceUB.Action.mem (.store t a [1])
  let p := RaceUB.Action.mem (.store 0 (a + 1) [2])
  .sync 0 (.spawn t) :: (if childFirst then [c, p] else [p, c]) ++
    [.sync t .finish, .sync 0 (.join t), .mem (.load 0 a [1])]

def result (a : Nat) : Silmaril.X86.MemoryModel.Tso.Mem :=
  fun x => if x = a then some 1 else if x = a + 1 then some 2 else none

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent

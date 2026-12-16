module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

/-!
# Copying a byte range in Neel Krishnaswami's standard concurrent SSA

A new client of *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. There is no new atomic copy primitive.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

/-- Physical addresses index a table of source variables. Arithmetic on
nominal locations is not a primitive of the standard signature. -/
abbrev Vars (Γ : Ctx sig) := Nat → Var Γ (.base SBase.loc)
variable {Γ : Ctx sig}

def terms (l : Vars Γ) : Bytes.Locations Γ := fun x => .var (l x)

/-- Pass the same address table through two result binders. -/
def lift (l : Vars Γ) : Vars (.unit :: .base SBase.val :: Γ) := fun x => (l x).s.s

/-- Statically unroll from the last offset down. The value stored is
the bound reply of the read, including on tentative replies. -/
def loop {Γ : Ctx sig} (l : Vars Γ) (s d : Nat) : Nat → CTm (thr Nat) Γ (.arr .unit) .reg
  | 0 => .app .stoup .unit
  | n + 1 =>
    .op SEOp.read (.var (l (s + n)))
      (.op SEOp.write (.pair (.var (l (d + n)).s) (.var .z)) (loop (lift l) s d n))

/-- Two separated ranges and a third cell. Byte contents in `before`
supply logical annotations and are absent from the copier's code. -/
structure Job where
  src : Nat
  dst : Nat
  peer : Nat
  before : Nat → Byte
  put : Byte

def copied (j : Job) (x : Nat) : Byte := j.before (j.src + (x - j.dst))

/-- The child takes and returns both entire ranges. -/
def ranges (l : Vars Γ) (j : Job) (v : Nat → Byte) (n : Nat) : FmlIn (thr Nat) Γ :=
  ((Bytes.body (terms l) j.before j.src n).star (Bytes.body (terms l) v j.dst n)).fml 0

/-- While the child copies, its parent writes a separate cell and then joins. -/
def program (l : Vars Γ) (j : Job) (n : Nat) : CTm (thr Nat) Γ (.arr .unit) .reg :=
  .fork (ranges l j j.before n) (ranges l j (copied j) n) (loop l j.src j.dst n)
    (.op SEOp.write (.pair (.var (l j.peer).s) (numT j.put.toNat))
      (.join (.var (.s .z)) (.app .stoup .unit)))

def pre (l : Vars Γ) (j : Job) (n : Nat) : CAssn (thr Nat) Γ :=
  (ranges l j j.before n).assn.star
    ((cellF (l j.peer) (j.before j.peer).toNat).assn.star (Ref.obsA (thr Nat) Γ ⊤ ∅))

def post (l : Vars Γ) (j : Job) (n : Nat) : CAssn (thr Nat) (.unit :: Γ) :=
  (((Ref.obsA (thr Nat) Γ ⊤ ∅).star (ranges l j (copied j) n).assn).star
    (cellF (l j.peer) j.put.toNat).assn).wk

def loopEffect : Nat → Fx
  | 0 => Fx.one
  | n + 1 => Fx.both Fx.one (Fx.both Fx.detNb (loopEffect n))

def effect (n : Nat) : Fx :=
  Fx.both Fx.nbOnly (Fx.both (loopEffect n) (Fx.both Fx.detNb (Fx.both Fx.none Fx.one)))

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy

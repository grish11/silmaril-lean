module

public import Silmaril.SSA.RoundNames.Receipt.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs

/-! An original example on Neel Krishnaswami's standard machine of threads.
A lock caches a name. A finishing thread publishes a separate heap cell.
The observer holds the thread handle. -/

@[expose] public section
namespace SSA.Pool.RoundNames.Receipt.Cache
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

abbrev Formula := Std.Fml Nat
abbrev Resource := Part Nat (Heap Nat) Formula
noncomputable abbrev sig := (Designated.SC.Std.model Nat).sig
noncomputable abbrev machine := (Designated.SC.Std.model Nat).Mt
abbrev Code := Tree (thrSigF Nat Formula sig).R PUnit

/-- Thread 0, lock 1, cache address 2, output address 3, secret 4,
and alternative 5. Neither 4 nor 5 can be allocated. -/
def reserve : Finset Nat := {0, 1, 2, 3, 4, 5}

/-- The cache admits any value. -/
def invariant : Formula := ⟨.ptAny 2, 0⟩

/-- The thread must leave the output cell together with the lock share. -/
def result : Formula :=
  ⟨.star (.ptAny 3) (.lock 1 zero_lt_one le_rfl 1 (.ptAny 2) 0), 1⟩

def cache (v : Val Nat) : Resource := Std.statePart (Heap.single 2 v)
def key : Resource := cell (Heap Nat) 1 (LCell.full false invariant)
def output (v : Val Nat) : Resource := (Heap.single 3 v, key.2)
def frame : Resource := hdl (Heap Nat) 0 result

def table (v : Val Nat) : Tbl Nat (Heap Nat) Formula :=
  (Tbl.nil.thIns 0 (result, .running)).lkIns 1 (invariant, .free (cache v))

noncomputable def finish : Code := Tree.node ⟨.inr .stop, PUnit.unit⟩ fun _ => ⊥

/-- The source at v = name 4. The secret occurs in the code. -/
noncomputable def publish (v : Val Nat) : Code :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.write), (3, v)⟩ fun _ => finish

/-- The target's continuation uses the value actually read. -/
noncomputable def fetch : Code :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.read), (2 : Nat)⟩ fun v => releaseN 1 (publish v)

noncomputable def lookup : Code := acquireN 1 fetch

noncomputable def initial (v : Val Nat) (c : Code) :=
  Cfg.one (table v) 0 c (output (.num 0)) (some result)

def stopping : Finset Nat → Set Resource := fun _ => Std.Fml.sem result

/-- One public read, asking for the exact stopped payload. -/
def collect : PoolScripts.Script Nat (Heap Nat) Formula PUnit where
  frame i := if i = 0 then frame else output (.name 4)
  line _ := ⟨∅, ∅, .node (.join 0 (output (.name 4))), some true⟩
  active i := i = 0

/-- Only the cache entry may be edited. The publication goes to an
unmodified slot of a different kind. -/
def keys : Set (Slot Nat) := {.lock 1}

noncomputable def written (v : Val Nat) := Cfg.one (table v) 0 finish (output (.name 4)) (some result)

/-- The native stop transfers the part to the table and consumes the run token. -/
noncomputable def stopped (v : Val Nat) :=
  (((written v).withTbl ((table v).thIns 0 (result, .stopped (output (.name 4))))).dropThr 0).dropTok 0

/-- The write and stop schedule. Even if N includes 4, no part is received. -/
noncomputable def turns (v : Val Nat) (N : Finset Nat) : List (Turn Nat sig Formula PUnit) :=
  [⟨initial v (publish (.name 4)), 0, ∅, N, written v⟩, ⟨written v, 0, ∅, ∅, stopped v⟩]

end SSA.Pool.RoundNames.Receipt.Cache

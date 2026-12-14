module

public import Silmaril.Logic.PwTInstitution.Sparc.Defs
public import Silmaril.Semantics.SparcTso.Observation.Thms
import Silmaril.Proofs.Logic.PwTInstitution.Sparc.Translation
import Silmaril.Proofs.Logic.PwTInstitution.Sparc.Orders
import Silmaril.Proofs.Logic.PwTInstitution.Sparc.Buffered
import Silmaril.Proofs.Logic.PwTInstitution.Sparc.Execution

/-! # Exact label comparisons for literal stores and initialized copies -/

public section

namespace Silmaril.Logic.PwTInstitution.Sparc

open CategoryTheory Silmaril.Semantics
open PwT.Frontend (Shared Term)
open SparcTso (VExp)

/-- Every accepted command projects back to the original While syntax. -/
theorem decode_sound (scratch : List Bool → PwT.Reg) (p : Program) (s : Shared)
    (h : decode scratch p = some s) : program s = p :=
  Proofs.Logic.PwTInstitution.Sparc.decode_sound scratch p s h

/-- All common programs are accepted. The supplied scratch names may differ. -/
theorem decode_program (scratch : List Bool → PwT.Reg) (s : Shared) :
    ∃ t, decode scratch (program s) = some t :=
  Proofs.Logic.PwTInstitution.Sparc.decode_program scratch s

theorem decode_rename {S T : Signature} (f : S ⟶ T) (scratch : List Bool → PwT.Reg) (p : Program) :
    decode (resolve f.reg ∘ scratch) (p.rename (resolve f.loc)) =
      (decode scratch p).map (renameShared f) :=
  Proofs.Logic.PwTInstitution.Sparc.decode_rename f scratch p

theorem rename_source {S T : Signature} (f : S ⟶ T) (s : Shared) :
    (renameShared f s).source = rename f s.source :=
  Proofs.Logic.PwTInstitution.Sparc.rename_source f s

theorem rename_program {S T : Signature} (f : S ⟶ T) (s : Shared) :
    program (renameShared f s) = (program s).rename (resolve f.loc) :=
  Proofs.Logic.PwTInstitution.Sparc.rename_program f s

theorem rename_command {S T : Signature} (f : S ⟶ T) (s : Shared) :
    (renameShared f s).command = s.command.rename (Deep.names f) := by
  rw [Shared.command, Shared.command, Deep.rename_ofStmt, rename_source]

theorem query_iff (α : PwT.ThreadId) (s : Shared) (K : Set PwT.Model) :
    Deep.Satisfies ⟨inclusion concrete, K⟩ (query α s) ↔
      ∃ P ∈ K, PwT.Denotes α s.source P ∧ P.Complete :=
  Proofs.Logic.PwTInstitution.Sparc.query_iff α s K

/-! ## Expression values and effects -/

theorem literal_value (i : UInt8) (w : PwT.World) :
    ((VExp.val (integer i) : VExp PwT.Loc Int).evalPo .unit).2 =
      Int.ofNat ((Term.byte i).eval w) := rfl

/-- One SPARC read occurrence. Its chosen value must be present in the scratch register. -/
theorem read_value_iff (x : PwT.Loc) (v : Int) (r : PwT.Reg) (w : PwT.World) :
    ((VExp.var x : VExp PwT.Loc Int).evalPo v).2 = Int.ofNat ((Term.var r).eval w) ↔
      v = Int.ofNat (w.reg r) := Iff.rfl

/-- Value comparison only, with a matched byte input. The SPARC sum is unbounded. -/
theorem snapshot_add_iff (x : PwT.Loc) (r : PwT.Reg) (m : PwT.Loc → Int)
    (w : PwT.World) (a k : UInt8) (outside : Term)
    (mem : m x = integer a) (reg : w.reg r = a.toNat) :
    let e : VExp PwT.Loc Int := .bin (· + ·) (.var x) (.val (integer k))
    (e.evalPo (e.snapshot m)).2 = Int.ofNat (((Term.var r).byteAdd k outside).eval w) ↔
      a.toNat + k.toNat < 256 :=
  Proofs.Logic.PwTInstitution.Sparc.snapshot_add_iff x r m w a k outside mem reg

/-- Even without demanding completeness, a local assignment cannot witness a memory write. -/
theorem assign_no_store (α : PwT.ThreadId) (r : PwT.Reg) (t : Term) (x : PwT.Loc) (v : Nat) :
    ¬ Deep.Satisfies (storeModels α x v) (Deep.ofCommand α (.assign r t) false) :=
  Proofs.Logic.PwTInstitution.Sparc.assign_no_store α r t x v

/-! ## Label observations -/

theorem put_tso (x : PwT.Loc) (i : UInt8) (v : Int) (σ : PwT.Loc → Option Int) :
    tsoAllows (program (.put ⟨x⟩ i)) σ (writes x v) ↔ v = integer i :=
  Proofs.Logic.PwTInstitution.Sparc.put_tso x i v σ

theorem put_pwt (α : PwT.ThreadId) (x : PwT.Loc) (i : UInt8) (v : Nat) :
    Deep.Satisfies (storeModels α x v) (query α (.put ⟨x⟩ i)) ↔ v = i.toNat :=
  Proofs.Logic.PwTInstitution.Sparc.put_pwt α x i v

theorem put_agrees (α : PwT.ThreadId) (x : PwT.Loc) (i : UInt8) (v : Nat)
    (σ : PwT.Loc → Option Int) :
    tsoAllows (program (.put ⟨x⟩ i)) σ (writes x (Int.ofNat v)) ↔
      Deep.Satisfies (storeModels α x v) (query α (.put ⟨x⟩ i)) := by
  rw [put_tso, put_pwt]
  exact Int.ofNat_inj

/-- TSO forces both observed integers to equal the initializer, even for partial orders. -/
theorem initialized_tso (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst)
    (u v : Int) (σ : PwT.Loc → Option Int) :
    tsoAllows (program (initialized c i)) σ (copies c.src c.dst u v) ↔
      u = integer i ∧ v = integer i :=
  Proofs.Logic.PwTInstitution.Sparc.initialized_tso c i h u v σ

/-- PwT completeness with an observed unique read. The dependency bit matters. -/
theorem initialized_pwt (c : PwT.Copy) (i : UInt8) (edge : Bool) (h : c.src ≠ c.dst) :
    Deep.Satisfies (copyModels c edge) (query c.thread (initialized c i)) ↔
      c.loaded = c.stored ∧ (edge = true ∨ i.toNat = c.stored) :=
  Proofs.Logic.PwTInstitution.Sparc.initialized_pwt c i edge h

/-- The TSO label test agrees exactly with the edge-free PwT test.
This does not identify the TSO order with a PwT dependency relation. -/
theorem initialized_agrees (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst)
    (σ : PwT.Loc → Option Int) :
    tsoAllows (program (initialized c i)) σ
      (copies c.src c.dst (Int.ofNat c.loaded) (Int.ofNat c.stored)) ↔
      Deep.Satisfies (copyModels c false) (query c.thread (initialized c i)) := by
  rw [initialized_tso c i h, initialized_pwt c i false h]
  simp only [integer, Bool.false_eq_true, false_or]
  grind

/-- Exact criterion for PwT admission with no matching TSO labels. -/
theorem initialized_gap (c : PwT.Copy) (i : UInt8) (edge : Bool) (h : c.src ≠ c.dst)
    (σ : PwT.Loc → Option Int) :
    (Deep.Satisfies (copyModels c edge) (query c.thread (initialized c i)) ∧
      ¬ tsoAllows (program (initialized c i)) σ
        (copies c.src c.dst (Int.ofNat c.loaded) (Int.ofNat c.stored))) ↔
      edge = true ∧ c.loaded = c.stored ∧ c.stored ≠ i.toNat := by
  rw [initialized_agrees c i h, initialized_pwt c i edge h, initialized_pwt c i false h]
  grind

/-- A §3.3 closed-buffer denotation with forwarding and two FIFO flushes. -/
theorem initialized_buffered (c : PwT.Copy) (i : UInt8) :
    ∃ P ∈ (program (initialized c i)).ptso,
      P.IsLinearization [.skip, .bufWrite c.src (integer i), .read c.src (integer i),
        .bufWrite c.dst (integer i), .write c.src (integer i), .write c.dst (integer i)] :=
  Proofs.Logic.PwTInstitution.Sparc.initialized_buffered c i

/-! ## Finite executions -/

/-- An isolated store can flush and leave the other location unchanged. -/
theorem put_exec (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst) (u v : Int) :
    (memory c u v, memory c (integer i) v) ∈ (program (.put ⟨c.src⟩ i)).exec :=
  Proofs.Logic.PwTInstitution.Sparc.put_exec c i h u v

/-- Flush after each assignment. Both endpoints have empty buffers. -/
theorem initialized_exec (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst) (u v : Int) :
    (memory c u v, memory c (integer i) (integer i)) ∈ (program (initialized c i)).exec :=
  Proofs.Logic.PwTInstitution.Sparc.initialized_exec c i h u v

/-- Every edge-free label pair admitted by PwT is realized as global values
at the endpoint of a single SPARC execution phase. -/
theorem initialized_phase_of_pwt (c : PwT.Copy) (i : UInt8) (h : c.src ≠ c.dst)
    (sat : Deep.Satisfies (copyModels c false) (query c.thread (initialized c i))) (u v : Int) :
    ∃ Q, Pomset.single (memory c u v, Q, memory c (Int.ofNat c.loaded) (Int.ofNat c.stored)) ∈
      SparcTso.Phased.chainsFrom (program (initialized c i)).ptso (memory c u v) := by
  obtain ⟨eq, rhs⟩ := (initialized_pwt c i false h).mp sat
  rw [eq, ← rhs.resolve_left Bool.false_ne_true, ← SparcTso.Cmd.exec_iff_single]
  exact initialized_exec c i h u v

end Silmaril.Logic.PwTInstitution.Sparc

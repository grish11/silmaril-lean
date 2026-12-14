module

public import Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ByteWhile.Correspondence

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ByteWhile

open Silmaril.Semantics.While (VExpr BExpr Atom Program PProgram)
open Silmaril.Semantics.While.Syntax (PCmd)
open Free (FreeI)
open CategoryTheory Fence FenceKind
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread adapt translate)

variable {I J : Interface.{0, 0}} {A B C ι : Type} {base : BaseConfig} {K L : FenceKindCat}

/-- Renaming fences in the shared syntax translates the complete computation. -/
theorem parallel_map (ρ : K ⟶ L) (m : Layout base ι) (p : PProgram ι UInt8 K) :
    translate (fenceHom base ρ) (parallel m p) =
      parallel m (p.map (Atom.map id ρ.fn) id) :=
  Proofs.parallel_map ρ m p

theorem sequential_map (ρ : K ⟶ L) (m : Layout base ι) (p : Program ι UInt8 K) :
    translate (fenceHom base ρ) (sequential m p) =
      sequential m (p.map (Atom.map id ρ.fn) id) :=
  Proofs.sequential_map ρ m p

/-- Exact terminating SC observations. Sequential input uses `p.toPar`. -/
theorem sc_complete (addr : ι → BitVec 64) (p : PProgram ι UInt8 X86FenceKind)
    (s : Mem) (zs : List (Control.Tick Thread (XEvent Thread))) (s' : Mem) :
    ((While.program x86Interface).run Control.sc Control.noEnv).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    (While.program x86Interface).schedule.MTr (parallel (x86 addr) p) zs .skip ∧
      (Control.memory SCStep Control.noEnv).MTr s zs s' :=
  Proofs.sc_complete addr p s zs s'

/-- Exact terminating weak TSO observations. Set the endpoints to `xembed`
to require empty buffers there. Execution may buffer stores in between. -/
theorem tso_complete (addr : ι → BitVec 64) (p : PProgram ι UInt8 X86FenceKind)
    (s : XState Thread) (zs : List (Control.Tick Thread (XEvent Thread))) (s' : XState Thread) :
    ((While.program x86Interface).run Control.tso XFlush).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    (While.program x86Interface).schedule.MTr (parallel (x86 addr) p) zs .skip ∧
      (Control.memory XWeakStep XFlush).MTr s zs s' :=
  Proofs.tso_complete addr p s zs s'

/-- The initial arrow preserves and reflects completion of the original
no-fence tree, with the same memory endpoints and observations. -/
theorem noFence_complete {S E : Type} (addr : ι → BitVec 64) (p : PProgram ι UInt8 PEmpty)
    (H : Control.Handler x86Interface Thread E S) (env : S → S → Prop)
    (s : S) (zs : List (Control.Tick Thread E)) (s' : S) :
    ((While.program noFenceInterface).run (Control.restrict noFenceToX86 H) env).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    ((While.program x86Interface).run H env).MTr
      (parallel (x86 addr) (p.map (Atom.map id noFenceToX86FenceKind.fn) id), s)
      zs (.skip, s') :=
  Proofs.noFence_complete addr p H env s zs s'

end Silmaril.Machine.MemInterface.V2.Sail.ByteWhile

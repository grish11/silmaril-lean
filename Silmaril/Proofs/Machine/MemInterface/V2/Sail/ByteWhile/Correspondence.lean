module

public import Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Defs
import Silmaril.Semantics.While.Syntax.Thms
import Silmaril.Semantics.While.Expressions.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Proofs

open Silmaril.Semantics.While (VExpr BExpr Atom Program PProgram)
open Silmaril.Semantics.While.Syntax (PCmd)
open Free (FreeI)
open CategoryTheory Fence FenceKind
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread adapt translate)

variable {I J : Interface.{0, 0}} {A B C ι : Type} {base : BaseConfig} {K L : FenceKindCat}

private theorem adapt_bindSome (f : Interface.Hom I J)
    (a : FreeI I (Option A)) (k : A → FreeI I (Option B)) :
    adapt f (bindSome a k) = bindSome (adapt f a) (fun v => adapt f (k v)) := by
  unfold bindSome
  rw [While.adapt_bind]
  congr 1
  funext v
  cases v <;> rfl

private theorem adapt_binary (f : Interface.Hom I J) (op : A → B → C)
    (l : FreeI I (Option A)) (r : FreeI I (Option B)) :
    adapt f (binary op l r) = binary op (adapt f l) (adapt f r) := by
  simp only [binary, adapt_bindSome]
  rfl

private theorem adapt_request (f : Interface.Hom I J) (c : I.Cmd) (k : I.Reply c → FreeI I A) :
    adapt f (.request c k) = .request (f.cmdMap c) (fun r => adapt f (k (f.replyMap c r))) :=
  rfl

private theorem adapt_value (ρ : K ⟶ L) (m : Layout base ι) (e : VExpr ι UInt8) :
    adapt (fenceHom base ρ) (value m e) = value m e := by
  induction e with
  | val _ => rfl
  | var x =>
    simp only [value, load, adapt_request]
    congr 1
    funext r
    cases r <;> rfl
  | bin _ _ _ hl hr => simp only [value, adapt_binary, hl, hr]

private theorem adapt_guard (ρ : K ⟶ L) (m : Layout base ι) (b : BExpr ι UInt8) :
    adapt (fenceHom base ρ) (guard m b) = guard m b := by
  induction b with
  | lit _ => rfl
  | rel _ _ _ => simp only [guard, adapt_binary, adapt_value]
  | not _ ih =>
    simp only [guard, adapt_bindSome, ih]
    rfl
  | conn _ _ _ hl hr => simp only [guard, adapt_binary, hl, hr]

private theorem adapt_atom (ρ : K ⟶ L) (m : Layout base ι) (a : Atom ι UInt8 K) :
    adapt (fenceHom base ρ) (atom m a) = atom m (a.map id ρ.fn) := by
  cases a with
  | extra _ => rfl
  | assign x e =>
    simp only [atom, Atom.map, id_eq, VExpr.map_id, adapt_bindSome, adapt_value]
    congr 1
    funext v
    simp only [store, adapt_request]
    congr 1
    funext r
    cases r <;> rfl

/-- Renaming fences in the shared syntax translates the complete computation. -/
theorem parallel_map (ρ : K ⟶ L) (m : Layout base ι) (p : PProgram ι UInt8 K) :
    translate (fenceHom base ρ) (parallel m p) =
      parallel m (p.map (Atom.map id ρ.fn) id) := by
  unfold parallel
  rw [While.translate_lower]
  unfold While.lower
  rw [PCmd.map_comp]
  congr 1
  · exact funext (adapt_atom ρ m)
  · exact funext (adapt_guard ρ m)

theorem sequential_map (ρ : K ⟶ L) (m : Layout base ι) (p : Program ι UInt8 K) :
    translate (fenceHom base ρ) (sequential m p) =
      sequential m (p.map (Atom.map id ρ.fn) id) := by
  unfold sequential
  rw [Silmaril.Semantics.While.Syntax.Cmd.toPar_map]
  exact parallel_map ρ m p.toPar

/-- Exact terminating SC observations. Sequential input uses `p.toPar`. -/
theorem sc_complete (addr : ι → BitVec 64) (p : PProgram ι UInt8 X86FenceKind)
    (s : Mem) (zs : List (Control.Tick Thread (XEvent Thread))) (s' : Mem) :
    ((While.program x86Interface).run Control.sc Control.noEnv).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    (While.program x86Interface).schedule.MTr (parallel (x86 addr) p) zs .skip ∧
      (Control.memory SCStep Control.noEnv).MTr s zs s' := by
  exact (Control.sc_factors (While.program x86Interface)).finite ..

/-- Exact terminating weak TSO observations. Set the endpoints to `xembed`
to require empty buffers there. Execution may buffer stores in between. -/
theorem tso_complete (addr : ι → BitVec 64) (p : PProgram ι UInt8 X86FenceKind)
    (s : XState Thread) (zs : List (Control.Tick Thread (XEvent Thread))) (s' : XState Thread) :
    ((While.program x86Interface).run Control.tso XFlush).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    (While.program x86Interface).schedule.MTr (parallel (x86 addr) p) zs .skip ∧
      (Control.memory XWeakStep XFlush).MTr s zs s' := by
  exact (Control.tso_factors (While.program x86Interface)).finite ..

/-- The initial arrow preserves and reflects completion of the original
no-fence tree, with the same memory endpoints and observations. -/
theorem noFence_complete {S E : Type} (addr : ι → BitVec 64) (p : PProgram ι UInt8 PEmpty)
    (H : Control.Handler x86Interface Thread E S) (env : S → S → Prop)
    (s : S) (zs : List (Control.Tick Thread E)) (s' : S) :
    ((While.program noFenceInterface).run (Control.restrict noFenceToX86 H) env).MTr
      (parallel (x86 addr) p, s) zs (.skip, s') ↔
    ((While.program x86Interface).run H env).MTr
      (parallel (x86 addr) (p.map (Atom.map id noFenceToX86FenceKind.fn) id), s)
      zs (.skip, s') := by
  rw [← parallel_map noFenceToX86FenceKind]
  exact (While.complete_translate noFenceToX86 H env (parallel (x86 addr) p) s zs s').symm

end Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Proofs

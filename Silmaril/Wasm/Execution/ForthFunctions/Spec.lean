module

public import Silmaril.Wasm.Execution.ForthFunctions.Defs
public import Silmaril.Calculi.Forth.Effects.Spec

/-! # Relational specification of Wasm-backed Forth requests -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions

open Core Validation SingleThreaded Silmaril.Calculi.Forth

variable {H : Type}

/-- Actual exported function address and expansion of its closed runtime type. -/
def Resolves (mi : ModuleInst) (s : Core.Store H) (name : String) (f : Signature) : Prop :=
  Game.Accept.exportFunc? mi name = some f.address ∧
  ∃ fi ps rs, s.funcs[f.address]? = some fi ∧ Expand fi.type (.func ps rs) ∧
    f.params = ps.toList ∧ f.results = rs.toList

/-- Declarative argument boundary, independent of list slicing and value checking. -/
def Admits (mi : ModuleInst) (name : String) (st : State H) (c : Call) : Prop :=
  Resolves mi st.world.store name c.target ∧ st.stack = c.args.reverse ++ c.tail ∧
    List.Forall₂ (ValOk st.world.store) c.args c.target.params

/-- Forth interprets a primitive atomically. A rejected input uses the common
preflight diagnostic. An admitted input must have a *Core* execution to the
reported result and store. No fuel or interpreter occurs in that premise. -/
inductive Calls (P : Numerics.Profile) (host : HostSemantics H) (mi : ModuleInst)
    (name : String) (st : State H) : Answer H → Prop where
  | reject {e} (bad : prepare mi name st = .error e) : Calls P host mi name st (.error e st)
  | invoke {c final r} (ok : Admits mi name st c)
      (run : Entry.Finishes P host (Core.invoke st.world.store c.target.address c.args) final r) :
      Calls P host mi name st (answer c.tail final.store r)

/-- The host-free specialization computed by the bounded interpreter. -/
abbrev spec (o : GrowOracle) (mi : ModuleInst) : Effects.PrimSpec Val String (World H) :=
  Calls (profile o) Det.noHost mi

def finalState : Answer H → State H
  | .ok st | .error _ st => st

end Silmaril.Wasm.Execution.ForthFunctions

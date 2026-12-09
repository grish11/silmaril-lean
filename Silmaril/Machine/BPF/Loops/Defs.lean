module

public import Init

/-!
# Linux v6.18 BPF loop contracts

The observation is a sequence of total body transitions on caller-chosen state.
See [the profile and sources](../../../../docs/projects/bpf/Loops.md).
-/

@[expose] public section

namespace Silmaril.Machine.BPF.Loops

variable {α κ ν μ σ Q : Type}

/-- The UAPI callback profile admits exactly 0 (continue) and 1 (stop). -/
inductive Control where
  | more
  | stop
  deriving DecidableEq, Repr

def Control.code : Control → UInt64
  | .more => 0
  | .stop => 1

abbrev Body (α σ : Type) := α → σ → Control × σ

/-- The stopping visit, including its state changes, counts. -/
structure Run (σ : Type) where
  visits : Nat
  control : Control
  state : σ
  deriving DecidableEq, Repr

/-- Execute a straight-line sequence with an exit after each copy of the body. -/
def walk (f : Body α σ) : List α → Nat → σ → Run σ
  | [], seen, s => ⟨seen, .more, s⟩
  | x :: xs, seen, s =>
    match f x s with
    | (.stop, t) => ⟨seen + 1, .stop, t⟩
    | (.more, t) => walk f xs (seen + 1) t

/-- A counted back edge. The remaining trip count decreases on continuation. -/
def counted (f : Body Nat σ) : Nat → Nat → Nat → σ → Run σ
  | 0, _, seen, s => ⟨seen, .more, s⟩
  | n + 1, i, seen, s =>
    match f i s with
    | (.stop, t) => ⟨seen + 1, .stop, t⟩
    | (.more, t) => counted f n (i + 1) (seen + 1) t

def bounded (f : Body Nat σ) (n : Nat) (s : σ) : Run σ :=
  counted f n 0 0 s

def maxLoops : Nat := 8388608

/-- Signed Linux helper result and the state visible after the call. -/
structure Reply (σ : Type) where
  rc : Int
  state : σ
  deriving DecidableEq, Repr

def Run.reply (r : Run σ) : Reply σ := ⟨r.visits, r.state⟩

/-- Helper 181. Flags take precedence over the inclusive trip-count limit. -/
def bpfLoop (n : UInt32) (flags : UInt64) (f : Body UInt64 σ) (s : σ) : Reply σ :=
  if flags ≠ 0 then ⟨-22, s⟩
  else if n.toNat > maxLoops then ⟨-7, s⟩
  else (bounded (fun i => f (UInt64.ofNat i)) n.toNat s).reply

/-- Helper 164 on a supported map. The caller supplies the traversal order and
the current CPU's values. A value may itself be a handle into the threaded state. -/
def bpfForEachMapElem (map : μ) (entries : List (κ × ν)) (flags : UInt64)
    (f : μ → κ → ν → σ → Control × σ) (s : σ) : Reply σ :=
  if flags ≠ 0 then ⟨-22, s⟩
  else (walk (fun kv => f map kv.1 kv.2) entries 0 s).reply

end Silmaril.Machine.BPF.Loops

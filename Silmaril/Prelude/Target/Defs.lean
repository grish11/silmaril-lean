module

public import Silmaril.Prelude.Image.Defs
public import Silmaril.Prelude.ScalarABI.Defs

/-! # Target triples and target-indexed ABI profiles -/

@[expose] public section
namespace Silmaril.Target

/-- Architecture, vendor (empty if omitted), and system including the environment. -/
abbrev Triple := String × String × String

inductive Family where
  | clang | gcc | rust
  deriving DecidableEq, Repr

/-- A carrier has a canonical raw projection. A bare triple has no compiler identity. -/
class IsTarget (T : Type) where
  triple : T → Triple
  family : Option Family := none

-- Instance search may index a consumer by the projected triple or compiler.
attribute [reducible] IsTarget.triple IsTarget.family
export IsTarget (triple)

instance : IsTarget Triple where
  triple r := r

class InFamily (T : Type) [IsTarget T] (f : outParam Family) : Prop where
  family_eq : IsTarget.family T = some f

/-- The target retained by a particular ABI profile. -/
class HasTarget {A : Type} (abi : A) (T : outParam Type) [IsTarget T] where
  target : T

attribute [reducible] HasTarget.target
export HasTarget (target)

/-- Resolving a profile must retain the entire input, even when layouts coincide. -/
class ABIFamily (T A : Type) [IsTarget T] [∀ a : A, HasTarget a T] where
  resolve : T → A
  target_resolve : ∀ t, target (resolve t) = t

attribute [reducible] ABIFamily.resolve

inductive Arch where
  | i386 | i686 | x86_64
  deriving DecidableEq, Repr

inductive Vendor where
  | omitted | unknown | pc
  deriving DecidableEq, Repr

inductive Environment where
  | gnu | musl
  deriving DecidableEq, Repr

abbrev Arch.name : Arch → String
  | .i386 => "i386"
  | .i686 => "i686"
  | .x86_64 => "x86_64"

abbrev Vendor.name : Vendor → String
  | .omitted => ""
  | .unknown => "unknown"
  | .pc => "pc"

abbrev Environment.system : Environment → String
  | .gnu => "linux-gnu"
  | .musl => "linux-musl"

/-- The modeled spelling vocabulary. Rust uses selected built-in target names. -/
def Family.supports : Family → Arch → Vendor → Bool
  | .clang, _, _ | .gcc, _, _ => true
  | .rust, .i686, .unknown | .rust, .x86_64, .unknown => true
  | .rust, _, _ => false

/-- Ordinary i386 or AMD64 System V scalar storage on Linux. Excludes x32. -/
structure X86Linux (f : Family) where
  arch : Arch
  vendor : Vendor
  env : Environment
  supported : f.supports arch vendor = true
  deriving DecidableEq, Repr

variable {f : Family}

instance : IsTarget (X86Linux f) where
  triple t := (t.arch.name, t.vendor.name, t.env.system)
  family := some f

instance : InFamily (X86Linux f) f := ⟨rfl⟩
instance : Image Triple (X86Linux f) := Image.ofFn triple
instance : Canon Triple (X86Linux f) := Canon.ofFn triple

/-- Select a storage table without identifying targets that share that table. -/
abbrev X86Linux.scalar (t : X86Linux f) : ScalarABI.Target :=
  match t.arch with
  | .i386 | .i686 => .i386SysV
  | .x86_64 => .x86_64SysV

abbrev clang64 : X86Linux .clang := ⟨.x86_64, .unknown, .gnu, rfl⟩
abbrev clang32 : X86Linux .clang := ⟨.i386, .unknown, .gnu, rfl⟩
abbrev gcc64 : X86Linux .gcc := ⟨.x86_64, .omitted, .gnu, rfl⟩
abbrev gcc32 : X86Linux .gcc := ⟨.i686, .omitted, .gnu, rfl⟩
abbrev rust64 : X86Linux .rust := ⟨.x86_64, .unknown, .gnu, rfl⟩
abbrev rust32 : X86Linux .rust := ⟨.i686, .unknown, .gnu, rfl⟩

/-- A scalar profile retains its source target alongside the choice of storage table. -/
structure ScalarProfile (f : Family) where
  source : X86Linux f
  deriving DecidableEq, Repr

instance (p : ScalarProfile f) : HasTarget p (X86Linux f) := ⟨p.source⟩

instance : ABIFamily (X86Linux f) (ScalarProfile f) where
  resolve := ScalarProfile.mk
  target_resolve _ := rfl

end Silmaril.Target

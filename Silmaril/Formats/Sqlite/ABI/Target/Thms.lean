module

public import Silmaril.Formats.Sqlite.ABI.Thms
public import Silmaril.Prelude.Target.Thms

/-! Retain a compiler target without changing the neutral SysV profile. -/

@[expose] public section
namespace Silmaril.SqliteABI

instance {A ι T : Type} (p : Profile A ι) [Target.IsTarget T] [Target.HasTarget p.abi T] :
    Target.HasTarget p T where
  target := Target.target p.abi

/-- The target selects scalar storage. It does not change the SQLite declarations. -/
def forTarget {f : Target.Family} (t : Target.X86Linux f) :
    Profile (Target.ScalarProfile f) ScalarABI.CScalar := ⟨⟨t⟩, Atom.sysv⟩

@[simp] theorem target_forTarget {f : Target.Family} (t : Target.X86Linux f) :
    Target.target (forTarget t) = t := rfl

/-- Vendor spelling and compiler family do not affect this storage calculation. -/
theorem Aggregate.target_layout (r : Aggregate) {f : Target.Family} (t : Target.X86Linux f)
    (h : t.scalar = .x86_64SysV) :
    r.layout (forTarget t) = r.layout sysv :=
  Aggregate.layout_congr _ _ r fun a =>
    congrArg (fun s : ScalarABI.Target => ABI.field s a.sysv) h

theorem Aggregate.clang64_layout (r : Aggregate) :
    r.layout (forTarget Target.clang64) = r.layout sysv :=
  r.target_layout _ rfl

theorem Aggregate.gcc64_layout (r : Aggregate) :
    r.layout (forTarget Target.gcc64) = r.layout sysv :=
  r.target_layout _ rfl

end Silmaril.SqliteABI

module

public import Silmaril.Prelude.LayoutTree.Defs

/-! # Selected glibc declarations on x86-64 Linux (LP64)

These nominal tags describe object geometry. They carry no C values. The
typedef ranks and member lists below are fixed. An ABI supplies leaf storage.
-/

@[expose] public section
namespace Silmaril.LibC

open ScalarABI (CScalar)
open CLayout (HasType Record Ty)

inductive SizeT
inductive SSizeT
inductive PtrdiffT
inductive IntptrT
inductive UintptrT
inductive OffT
inductive TimeT
inductive ClockT
inductive SusecondsT
inductive PidT
inductive UidT
inductive GidT
inductive ModeT
inductive SocklenT
inductive NfdsT

instance : HasType SizeT := ⟨.leaf .unsignedLong⟩
instance : HasType SSizeT := ⟨.leaf .long⟩
instance : HasType PtrdiffT := ⟨.leaf .long⟩
instance : HasType IntptrT := ⟨.leaf .long⟩
instance : HasType UintptrT := ⟨.leaf .unsignedLong⟩
instance : HasType OffT := ⟨.leaf .long⟩
instance : HasType TimeT := ⟨.leaf .long⟩
instance : HasType ClockT := ⟨.leaf .long⟩
instance : HasType SusecondsT := ⟨.leaf .long⟩
instance : HasType PidT := ⟨.leaf .int⟩
instance : HasType UidT := ⟨.leaf .unsignedInt⟩
instance : HasType GidT := ⟨.leaf .unsignedInt⟩
instance : HasType ModeT := ⟨.leaf .unsignedInt⟩
instance : HasType SocklenT := ⟨.leaf .unsignedInt⟩
instance : HasType NfdsT := ⟨.leaf .unsignedLong⟩

/-- The model leaves FILE opaque even where stdio.h exposes its implementation. -/
inductive FILE

instance {A : Type} (abi : A) : HasPartialLayoutIn abi FILE := ⟨.error .opaque⟩
instance {A : Type} (abi : A) : LookupLayoutTreeIn abi FILE CScalar := ⟨none⟩
instance : LookupLayoutTree FILE CScalar := ⟨none⟩

/-- FILE * occupies one object pointer regardless of the pointee's layout. -/
inductive FilePtr

instance : HasType FilePtr := ⟨.leaf .pointer⟩

inductive Timespec
inductive Timeval
inductive Itimerspec
inductive Itimerval
inductive Iovec
inductive Pollfd
inductive Sigval

/-- tv_sec, tv_nsec. -/
def Timespec.record : Record CScalar 2 where
  members i := if i = 0 then HasType.ty TimeT else .leaf .long

/-- tv_sec, tv_usec. -/
def Timeval.record : Record CScalar 2 where
  members i := if i = 0 then HasType.ty TimeT else HasType.ty SusecondsT

/-- it_interval, it_value. -/
def Itimerspec.record : Record CScalar 2 where
  members _ := Timespec.record.ty

/-- it_interval, it_value. -/
def Itimerval.record : Record CScalar 2 where
  members _ := Timeval.record.ty

/-- iov_base, iov_len. -/
def Iovec.record : Record CScalar 2 where
  members i := if i = 0 then .leaf .pointer else HasType.ty SizeT

/-- fd, events, revents. -/
def Pollfd.record : Record CScalar 3 where
  members i := if i = 0 then .leaf .int else .leaf .short

/-- sival_int and sival_ptr overlap. -/
def Sigval.record : Record CScalar 2 where
  kind := .union
  members i := if i = 0 then .leaf .int else .leaf .pointer

instance : HasType Timespec := ⟨Timespec.record.ty⟩
instance : HasType Timeval := ⟨Timeval.record.ty⟩
instance : HasType Itimerspec := ⟨Itimerspec.record.ty⟩
instance : HasType Itimerval := ⟨Itimerval.record.ty⟩
instance : HasType Iovec := ⟨Iovec.record.ty⟩
instance : HasType Pollfd := ⟨Pollfd.record.ty⟩
instance : HasType Sigval := ⟨Sigval.record.ty⟩

end Silmaril.LibC

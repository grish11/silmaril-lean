module

public import Silmaril.Prelude.Layout.Defs
public import Silmaril.Prelude.LayoutTree.Named.Defs

/-! # Selected glibc declarations on x86-64 Linux (LP64)

These nominal tags describe object geometry. They carry no C values. The
typedef ranks and member lists below are fixed. An ABI supplies leaf storage.
-/

@[expose] public section
namespace Silmaril.LibC

open ScalarABI (CScalar)
open CLayout (HasType Record)
open LayoutTree (Tree HasNames Names)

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

/-- Labels are also available when these types occur inside derived C records. -/
def labels {n : Nat} (names : Vector String n) (child : Names := .anonymous) : Names :=
  .fields n names.get fun _ => child

instance : HasNames Timespec := ⟨labels #v["tv_sec", "tv_nsec"]⟩
instance : HasNames Timeval := ⟨labels #v["tv_sec", "tv_usec"]⟩
instance : HasNames Iovec := ⟨labels #v["iov_base", "iov_len"]⟩
instance : HasNames Pollfd := ⟨labels #v["fd", "events", "revents"]⟩
instance : HasNames Sigval := ⟨labels #v["sival_int", "sival_ptr"]⟩

def timerLabels : Vector String 2 := #v["it_interval", "it_value"]

instance : HasNames Itimerspec := ⟨labels timerLabels (HasNames.names Timespec)⟩
instance : HasNames Itimerval := ⟨labels timerLabels (HasNames.names Timeval)⟩

section
variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

/-- Keep the C tag around the labeled fields. -/
abbrev taggedTreeIn (T : Type) [HasType T] [HasNames T] (name : String) :
    HasLayoutTreeIn abi T CScalar :=
  let t := LayoutTree.namedTreeIn abi T
  ⟨.named name t.tree, t.layout_eq⟩

instance : HasLayoutTreeIn abi Timespec CScalar := taggedTreeIn abi Timespec "struct timespec"
instance : HasLayoutTreeIn abi Timeval CScalar := taggedTreeIn abi Timeval "struct timeval"
instance : HasLayoutTreeIn abi Iovec CScalar := taggedTreeIn abi Iovec "struct iovec"
instance : HasLayoutTreeIn abi Pollfd CScalar := taggedTreeIn abi Pollfd "struct pollfd"
instance : HasLayoutTreeIn abi Sigval CScalar := taggedTreeIn abi Sigval "union sigval"

/-- Reuse the complete named time tree in both timer members. -/
def timerTree (name : String) (time : Tree CScalar) : Tree CScalar :=
  .named name (.record .struct false 2 fun i =>
    .named (timerLabels.get i) time)

instance : HasLayoutTreeIn abi Itimerspec CScalar where
  tree := timerTree "struct itimerspec" (treeIn abi Timespec)
  layout_eq := by
    simp only [timerTree, Tree.layout, treeIn, HasLayoutTreeIn.layout_eq]
    rfl

instance : HasLayoutTreeIn abi Itimerval CScalar where
  tree := timerTree "struct itimerval" (treeIn abi Timeval)
  layout_eq := by
    simp only [timerTree, Tree.layout, treeIn, HasLayoutTreeIn.layout_eq]
    rfl

end

end Silmaril.LibC

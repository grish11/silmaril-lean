module

public import Silmaril.Prelude.Target.Defs
public import Silmaril.Prelude.Image.Partial.Defs

/-! # Exact recognition of selected x86 Linux spellings -/

@[expose] public section
namespace Silmaril.Target

variable {f : Family}

/-- The compiler is supplied by the caller. It cannot be recovered from the text. -/
structure Spelling (f : Family) where
  text : String
  deriving DecidableEq, Repr

def X86Linux.render (t : X86Linux f) : String :=
  let (arch, vendor, system) := triple t
  if vendor = "" then arch ++ "-" ++ system else arch ++ "-" ++ vendor ++ "-" ++ system

/-- Finite positive vocabulary shared by both recognizers. -/
def X86Linux.all (f : Family) : List (X86Linux f) :=
  [Arch.i386, .i686, .x86_64].flatMap fun a =>
    [Vendor.omitted, .unknown, .pc].flatMap fun v =>
      if h : f.supports a v = true then [⟨a, v, .gnu, h⟩, ⟨a, v, .musl, h⟩] else []

def fromTriple? (f : Family) (r : Triple) : Option (X86Linux f) :=
  (X86Linux.all f).find? fun t => decide (triple t = r)

def parse? (f : Family) (s : String) : Option (X86Linux f) :=
  (X86Linux.all f).find? fun t => decide (t.render = s)

/-- A family-indexed normal form. Failure is distinct from every target. -/
def Spelling.normalize? (s : Spelling f) : Option (X86Linux f) := parse? f s.text

def Spelling.triple? (s : Spelling f) : Option Triple := s.normalize?.map triple

instance : Image Triple (Spelling f) := Image.ofPartial Spelling.triple?
instance : PartialCanon Triple (Spelling f) := PartialCanon.ofFn Spelling.triple?
instance : Image (X86Linux f) Triple := Image.ofPartial (fromTriple? f)
instance : PartialCanon (X86Linux f) Triple := PartialCanon.ofFn (fromTriple? f)

end Silmaril.Target

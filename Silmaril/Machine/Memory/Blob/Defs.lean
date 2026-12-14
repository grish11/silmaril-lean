module

public import Silmaril.Machine.Memory.PageRead.Thms
public import Silmaril.Prelude.Blob.Window.Thms
public import Silmaril.Prelude.Blob.Packed.Defs

/-! # Strict span observations and compatible completions -/

@[expose] public section
namespace Silmaril.Machine.Memory

/-- A raw extension may correlate bytes. Retain the original whole-span predicate. -/
structure Observation where
  extension : Extension
  span : Span

def Extension.observe (e : Extension) (s : Span) : Observation := ⟨e, s⟩

instance : Blob.Image Observation where
  IsImage o b := ∃ v, o.extension.Agrees o.span v ∧ b = Blob.toBlob v

/-- All completions of the defined bytes in the span. A hole permits any byte here.
For strict read semantics use `m.toExtension.observe s`. -/
def blobWindow (m : Memory) (s : Span) : Blob.Window := Blob.Window.ofSource m s

end Silmaril.Machine.Memory

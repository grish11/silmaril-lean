module

public import Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Thms
public import Silmaril.Prelude.Recognizer.Thms

/-! Pull a single fixed schema interpretation back to an arbitrary source.
The caller can impose additional consistency requirements on the domain. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Schema.Catalog

open Silmaril.Recognizer

universe u
variable {D : Type u} {L : Silmaril.SQLite.Relational.Resolved.Language}
variable (resolve? : Resolver L) (header : D → Integrity.Header) (pages : D → PageRead)

/-- All coverage choices are restrictions of the same deterministic envelope. -/
def profile (singlePage : Bool) :
    Profile (fun d s => RepresentsSchema resolve? false s (header d) (pages d)) :=
  ⟨fun d s => RepresentsSchema resolve? singlePage s (header d) (pages d),
    fun _ _ hs => hs.widen⟩

theorem profile_le : profile resolve? header pages true ≤ profile resolve? header pages false :=
  fun _ _ hs => hs.widen

variable (singlePage : Bool) (domain : D → Prop)
variable (valid : ∀ d, domain d →
  PageRead.Consistent (header d).pageSize (pages d) ∧ PageRead.HasCount (pages d) (header d).pageCount)

include valid in
theorem profile_exact :
    let R := (profile resolve? header pages singlePage).val
    let p := fun d => readSchema? resolve? singlePage (header d) (pages d)
    SoundOn domain R p ∧ CompleteOn domain R p :=
  sound_complete_iff.mpr fun d hd s =>
    readSchema?_iff resolve? singlePage s (valid d hd).1 (valid d hd).2

include valid in
/-- Forget physical placement and stored spelling only at the caller's request. -/
theorem logical_exact :
    let R := ((profile resolve? header pages singlePage).project Prod.snd).val
    let p := fun d => (readSchema? resolve? singlePage (header d) (pages d)).map Prod.snd
    SoundOn domain R p ∧ CompleteOn domain R p :=
  let exactRead := profile_exact resolve? header pages singlePage domain valid
  ⟨exactRead.1.project Prod.snd, exactRead.2.project Prod.snd⟩

end Silmaril.Formats.Sqlite.Schema.Catalog

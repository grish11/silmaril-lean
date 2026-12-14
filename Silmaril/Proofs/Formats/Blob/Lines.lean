module

public import Silmaril.Formats.Blob.Defs
import Silmaril.Formats.JsonWire.Thms
import Silmaril.Formats.JsonLines.Thms

/-! # Lifting whole-document JSON syntax through JSON Lines framing -/

namespace Silmaril.Proofs.Formats.Blob
open Silmaril.Formats Silmaril.Formats.JsonLines
open Silmaril.Blob (JSONAst rfcJSONL octets)

def line (w : List UInt8) := JsonWire.parse? (Bytes.ofList w)

theorem lines_ok (ls : List (List UInt8)) :
    (ls.mapM line).isSome ↔ ∀ l ∈ ls, l ∈ JsonBytes.language .rfc8259 := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← JsonWire.parse?_isSome_iff l, ← ih]
    change _ ↔ (line l).isSome ∧ _
    cases line l <;> cases ls.mapM line <;> simp

theorem allowed (l : List UInt8) :
    l ∈ lineOf .jsonLines (JsonBytes.language .rfc8259) ↔
      lf ∉ l ∧ l ∈ JsonBytes.language .rfc8259 := by
  change (_ ∧ false = true) ∨ (true = true ∧ _) ∨ (true = false ∧ _) ↔ _
  simp

public theorem lines_iff (b : Silmaril.Blob) :
    (∃ as, rfcJSONL as b) ↔ octets b ∈ JsonLines.language .jsonLines .rfc8259 := by
  constructor
  · rintro ⟨as, ls, hf, hn, hp⟩
    have hv := (lines_ok ls).mp (Option.isSome_iff_exists.mpr ⟨as, hp⟩)
    exact ⟨ls, fun l hl => (allowed l).mpr ⟨hn l hl, hv l hl⟩, hf⟩
  · rintro ⟨ls, hl, hf⟩
    have hv := (lines_ok ls).mpr (fun l h => ((allowed l).mp (hl l h)).2)
    obtain ⟨as, hp⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨as, ls, hf, fun l h => ((allowed l).mp (hl l h)).1, hp⟩

/-- Empty lines cannot parse. Filtering the split thus removes only the
synthetic empty segment after the optional final LF (or in the empty file). -/
theorem recovered {ls w as} (hf : Framed .optional ls w) (hn : ∀ l ∈ ls, lf ∉ l)
    (hp : ls.mapM line = some as) : (w.splitOn lf).filter (· != []) = ls := by
  have hs : ls.filter (· != []) = ls := by
    apply List.filter_eq_self.mpr
    intro l hl
    have hx := (lines_ok ls).mp (Option.isSome_iff_exists.mpr ⟨as, hp⟩) l hl
    have hv := (JsonWire.parse?_isSome_iff l).mpr hx
    simp only [bne_iff_ne]
    rintro rfl
    exact Bool.noConfusion hv
  rcases hf with rfl | rfl
  · have hn' : ∀ l ∈ ls ++ [[]], lf ∉ l := by
      intro l hl
      rcases List.mem_append.mp hl with h | h
      · exact hn l h
      · simp only [List.mem_singleton] at h; simp [h]
    rw [terminated, List.splitOn_intercalate lf hn' (by simp), List.filter_append, hs]
    simp
  · by_cases h : ls = []
    · subst ls; simp [joined]
    · rw [joined, List.splitOn_intercalate lf hn h, hs]

public theorem lines_unique {as vs b} (h : rfcJSONL as b) (k : rfcJSONL vs b) : as = vs := by
  obtain ⟨ls, hf, hn, hp⟩ := h
  obtain ⟨ts, hg, hm, hq⟩ := k
  have e := (recovered hf hn hp).symm.trans (recovered hg hm hq)
  subst ts
  exact Option.some.inj (hp.symm.trans hq)

end Silmaril.Proofs.Formats.Blob

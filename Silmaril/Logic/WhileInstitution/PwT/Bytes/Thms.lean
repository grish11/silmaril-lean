module

public import Silmaril.Logic.WhileInstitution.PwT.Bytes.Defs
public import Silmaril.Logic.PwTInstitution.Sparc.Thms
import Silmaril.Proofs.Logic.WhileInstitution.PwT.Bytes

/-! # Complete PwT results for shared WHILE byte assignments -/

public section

namespace Silmaril.Logic.WhileInstitution.PwT

open Silmaril.Semantics.PwT (Loc Reg ThreadId Copy)
open Silmaril.Semantics.PwT.Frontend (Shared)
open PwTInstitution

theorem decodeBytes_sound (scratch : List Bool → Reg) (p : ByteProgram) (s : Shared)
    (h : decodeBytes scratch p = some s) : byteProgram s = p :=
  Proofs.Logic.WhileInstitution.PwT.decodeBytes_sound scratch p s h

/-- The supplied scratch register can differ from the one erased by projection. -/
theorem decodeBytes_byteProgram (scratch : List Bool → Reg) (s : Shared) :
    ∃ t, decodeBytes scratch (byteProgram s) = some t :=
  Proofs.Logic.WhileInstitution.PwT.decodeBytes_byteProgram scratch s

variable (M : PwTInstitution.Model concrete) (α : ThreadId) (scratch : List Bool → Reg)
  {p : ByteProgram} {s : Shared}

theorem byteObservations_of_decode (h : decodeBytes scratch p = some s) :
    byteObservations M α scratch p = tag (Deep.results M (Sparc.query α s)) := by
  simp only [byteObservations, h, observations_embed]

theorem byte_le_iff {q : ByteProgram} {t : Shared}
    (hp : decodeBytes scratch p = some s) (hq : decodeBytes scratch q = some t) :
    (byteInstitution.I.obj ()).Sat (byteObservations M α scratch) (.le p q) ↔
      Deep.results M (Sparc.query α s) ⊆ Deep.results M (Sparc.query α t) := by
  change byteObservations M α scratch p ⊆ byteObservations M α scratch q ↔ _
  rw [byteObservations_of_decode M α scratch hp, byteObservations_of_decode M α scratch hq,
    tag_le_iff]

theorem byte_eq_iff {q : ByteProgram} {t : Shared}
    (hp : decodeBytes scratch p = some s) (hq : decodeBytes scratch q = some t) :
    (byteInstitution.I.obj ()).Sat (byteObservations M α scratch) (.eq p q) ↔
      Deep.results M (Sparc.query α s) = Deep.results M (Sparc.query α t) := by
  change byteObservations M α scratch p = byteObservations M α scratch q ↔ _
  rw [byteObservations_of_decode M α scratch hp, byteObservations_of_decode M α scratch hq,
    tag_eq_iff]

theorem byteAdmits_iff (h : decodeBytes scratch p = some s) :
    byteAdmits M α scratch p ↔ Deep.Satisfies M (Sparc.query α s) := by
  rw [byteAdmits, byteObservations_of_decode M α scratch h]
  rfl

theorem byteAdmits_reject (h : decodeBytes scratch p = none) :
    ¬ byteAdmits M α scratch p := by
  simp [byteAdmits, byteObservations, h]

/-- Exact write label for a relaxed literal store. -/
theorem byte_put_iff (x : Loc) (b : UInt8) (v : Nat) :
    byteAdmits (Sparc.storeModels α x v) α scratch (.atom (.assign x (.val b))) ↔ v = b.toNat :=
  (byteAdmits_iff _ _ _ (s := .put ⟨x⟩ b) rfl).trans (Sparc.put_pwt α x b v)

/-- The sole copy lies on the right. Its scratch register is the one tested by the filter. -/
theorem decodeBytes_initialized (c : Copy) (b : UInt8) (h : scratch [true] = c.reg) :
    decodeBytes scratch (.seq (.atom (.assign c.src (.val b))) (.atom (.assign c.dst (.var c.src)))) =
      some (Sparc.initialized c b) := by
  simp [decodeBytes, Sparc.initialized, h]

/-- The observation filters for a unique read and a specified dependency bit. -/
theorem byte_initialized_iff (c : Copy) (b : UInt8) (edge : Bool)
    (h : c.src ≠ c.dst) (hr : scratch [true] = c.reg) :
    byteAdmits (Sparc.copyModels c edge) c.thread scratch
        (.seq (.atom (.assign c.src (.val b))) (.atom (.assign c.dst (.var c.src)))) ↔
      c.loaded = c.stored ∧ (edge = true ∨ b.toNat = c.stored) :=
  (byteAdmits_iff _ _ _ (decodeBytes_initialized scratch c b hr)).trans
    (Sparc.initialized_pwt c b edge h)

/-- Separation for this isolated pair of assignments and these label filters. -/
theorem byte_initialized_gap (c : Copy) (b : UInt8) (edge : Bool) (h : c.src ≠ c.dst)
    (hr : scratch [true] = c.reg) (σ : Loc → Option Int) :
    (byteAdmits (Sparc.copyModels c edge) c.thread scratch
        (.seq (.atom (.assign c.src (.val b))) (.atom (.assign c.dst (.var c.src)))) ∧
      ¬ Sparc.tsoAllows (Sparc.program (Sparc.initialized c b)) σ
        (Sparc.copies c.src c.dst (Int.ofNat c.loaded) (Int.ofNat c.stored))) ↔
      edge = true ∧ c.loaded = c.stored ∧ c.stored ≠ b.toNat := by
  rw [byteAdmits_iff _ _ _ (decodeBytes_initialized scratch c b hr)]
  exact Sparc.initialized_gap c b edge h σ

end Silmaril.Logic.WhileInstitution.PwT

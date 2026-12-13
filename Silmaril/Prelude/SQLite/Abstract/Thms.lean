module

public import Silmaril.Prelude.SQLite.Abstract.Defs
public import Silmaril.Prelude.SQLite.Views.Thms

/-! # Erasure preserves storage equality and the intrinsic BLOB projection -/

public section

namespace Silmaril.SQLite

@[simp] theorem Value.restore_eraseBlob (v : Value) : v.eraseBlob.restore = v := by
  cases v <;> simp [eraseBlob, AbstractValue.restore, Blob.ofBytes]

@[simp] theorem AbstractValue.eraseBlob_restore (a : AbstractValue) : a.restore.eraseBlob = a := by
  cases a <;> simp [restore, Value.eraseBlob, Blob.ofBytes]

theorem Value.eraseBlob_injective : Function.Injective eraseBlob :=
  Function.LeftInverse.injective restore_eraseBlob

theorem Value.eraseBlob_canonImage (v : Value) : CanonImage v.eraseBlob v :=
  ⟨rfl, fun h => eraseBlob_injective h⟩

instance (a : AbstractValue) : IsCanon Value a :=
  a.eraseBlob_restore ▸ (Value.eraseBlob_canonImage a.restore).isCanon

theorem Value.blob?_eraseBlob (v : Value) : v.eraseBlob.blob? = storedBlob? v := by
  cases v <;> rfl

end Silmaril.SQLite

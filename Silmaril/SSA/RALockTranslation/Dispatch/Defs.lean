module

public import Silmaril.SSA.RALockTranslation.Compose.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Thms

/-! Exact memory and ownership-transfer steps in Neel Krishnaswami's
named lock machine, §§8.7, 9.4(d). See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  (g : Registry A L El) {w : WStore A (Val A)} {F : Finset L} {B : Finset A}

/-- Raw actions of the registered acquire and release. -/
noncomputable def Registry.acq (i : L) : (raLockSig A (Val A) El).Act :=
  ⟨.inr (g.sort i), g.family i⟩

noncomputable def Registry.rel (i : L) : (raLockSig A (Val A) El).Act :=
  ⟨.inl (.inr (.exhale (g.sort i))), g.family i⟩

end SSA.RALockTranslation

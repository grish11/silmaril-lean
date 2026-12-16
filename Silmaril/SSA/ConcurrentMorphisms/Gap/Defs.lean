module

public import Silmaril.SSA.ConcurrentMorphisms.Uniform.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms

/-!
# A sequentially total implementation with a gap in ownership

The token machine, environment and release/reacquire tree are Neel
Krishnaswami's (L3)(d) example. The comparison with an actual atomic
pullback is new. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.ConcurrentMorphisms.Gap

open Machine.DetCounter Ref.ImplementationMaps

/-- The abstract language has one atomic instruction. -/
abbrev language : ActSig := ⟨Unit, fun _ => Unit, fun _ => Unit⟩

def refresh : language.Act := ⟨(), ()⟩

noncomputable def code : Code language sig := fun _ => freeTake

/-- The atomic meaning is computed by H4 from the implementation itself. -/
noncomputable def spec (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Machine 𝔸 language Machine.DetCounter.Tok :=
  pull (mach 𝔸) code

end SSA.ConcurrentMorphisms.Gap

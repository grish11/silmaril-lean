module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Retract
public import Silmaril.SSA.IndexedKrishnaswami.RegionElimination

/-! # Lexical interpretation of ordered product binders -/

@[expose] public section

namespace SSA.Indexed.NormalTree

variable {S : Sig} {L : Ctx S}

/-- Lexical normal form of a pattern. The input appears once. Each
remaining split scrutinizes only the most recently bound tail. -/
def pattern : {Γ : Ctx S} → {n : Nat} → (X : Fin n → S.Ty) →
    Tm S .pure Γ (product.fold X) → Rgn S (SSA.Ord.ext Γ (bindings X)) L → Rgn S Γ L
  | _, 0, _, v, t => .let_ v t
  | _, 1, _, v, t => .let_ v t
  | _, 2, _, v, t => .letpair v t
  | _, _ + 3, X, v, t => .letpair v (pattern (fun i => X i.succ) (.var .z) t)

end SSA.Indexed.NormalTree

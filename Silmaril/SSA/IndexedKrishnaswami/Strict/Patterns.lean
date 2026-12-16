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

/-- Supply all bound variables of a tuple pattern, including any named
residual products. Older variables are interpreted by σ. -/
def fill {Γ Ξ : Ctx S} (σ : Subst Γ Ξ) :
    {n : Nat} → (X : Fin n → S.Ty) → (∀ i, Tm S .pure Ξ (X i)) →
    Subst (SSA.Ord.ext Γ (bindings X)) Ξ
  | 0, _, _ => σ.cons .unit
  | 1, _, v => σ.cons (v 0)
  | 2, _, v => (σ.cons (v 0)).cons (v 1)
  | _ + 3, X, v =>
      let Y := fun i => X (Fin.succ i)
      let w := fun i => v (Fin.succ i)
      fill ((σ.cons (v 0)).cons (Iter.tuple Y w)) Y w

end SSA.Indexed.NormalTree

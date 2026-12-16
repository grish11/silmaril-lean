module

public import Silmaril.SSA.StoupRead.Thms

/-! # Paths of standard reads in Neel Krishnaswami's concurrent calculus -/

@[expose] public section

namespace Silmaril.SSA.StoupRead

open _root_.SSA Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

abbrev PartOf (𝔸 : Type) := LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)

/-- A sequence of n reads followed by a jump to the stoup.
Locations and the final argument may depend on earlier read results. -/
inductive Path {A : Std.sig.Ty} :
    {Γ : Ctx Std.sig} → CTm (Std.thr 𝔸) Γ (.arr A) .reg → Nat → Prop
  | jump {Γ : Ctx Std.sig} (v : Tm Std.sig .pure Γ A) : Path (.app .stoup v) 0
  | read {Γ : Ctx Std.sig} (v : Tm Std.sig .pure Γ (.base .loc))
      {r : CTm (Std.thr 𝔸) (.base .val :: Γ) (.arr A) .reg} {n : Nat} :
      Path r n → Path (.op .read v r) (n+1)

/-- Test the exit postcondition on the *same* part. Each read must
find a singleton share and pass its value to the continuation.
Outside the indicated constructors the test stops. -/
def Follows : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    CTm (Std.thr 𝔸) Γ l P → (Std.model 𝔸).env Γ → Arg 𝔸 P → PartOf 𝔸 →
    ((Std.model 𝔸).lab l → Prop) → Prop
  | _, _, _, .stoup, _, x, _, E => E x
  | _, _, _, .lam r, γ, x, z, E => Follows r (γ,x) () z E
  | _, _, _, .app t v, γ, _, z, E => Follows t γ ((Std.model 𝔸).val v γ) z E
  | _, _, _, .op .read v r, γ, _, z, E =>
      ∃ b f, Join (stPart (Std.thr 𝔸) (Heap.single ((Std.model 𝔸).val v γ) b)) f z ∧
        Follows r (γ,b) () z E
  | _, _, _, _, _, _, _, _ => True

variable {Γ : Ctx Std.sig} {l : Std.sig.LTy}

/-- Every admitted entry passes the path test with the given exit domains. -/
def Reaches (L : LTyR (Std.thr 𝔸).parts Γ l)
    (r : CTm (Std.thr 𝔸) Γ l .reg) (Q : CAssn (Std.thr 𝔸) Γ) : Prop :=
  ∀ γ z, z ∈ Q.sat γ → Follows r γ () z (fun x => z ∈ L.at γ x)

end Silmaril.SSA.StoupRead

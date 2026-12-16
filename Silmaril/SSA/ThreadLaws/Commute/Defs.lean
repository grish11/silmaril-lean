module

public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Thms

/-!
# Commuting two local regions in Neel Krishnaswami's *SSA v2*

The four terms of `notes/concurrent/equations.md` §4.12 at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.ThreadLaws.Commute

open _root_.SSA Nom Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A : S.Ty}

/-- Run `c` then `d`, passing the result of `d` to `r`. -/
noncomputable abbrev left (c : CTm T Γ (.arr .unit) .reg) (d : CTm T Γ (.arr A) .reg)
    (r : CTm T (A :: Γ) l .reg) : CTm T Γ l .reg :=
  .slet (.lam (CTm.wk (.slet (.lam r) d))) c

/-- Fork `c` before `d`. After `d`, join the child and pass the result to `r`. -/
noncomputable abbrev early (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
    (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg) : CTm T Γ l .reg :=
  .fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)

/-- Fork `c` after `d` and immediately join it. The id and result binders have exchanged places. -/
noncomputable abbrev late (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
    (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg) : CTm T Γ l .reg :=
  .slet (.lam (.fork P.wk Q.wk c.wk (.join (.var .z) r.wk))) d

/-- Run `d` then `c`, passing the same result of `d` to `r`. -/
noncomputable abbrev right (c : CTm T Γ (.arr .unit) .reg) (d : CTm T Γ (.arr A) .reg)
    (r : CTm T (A :: Γ) l .reg) : CTm T Γ l .reg :=
  .slet (.lam (.slet (.lam r.wk) c.wk)) d

end Silmaril.SSA.ThreadLaws.Commute

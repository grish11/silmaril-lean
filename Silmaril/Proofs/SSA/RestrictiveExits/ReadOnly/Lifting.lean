module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Domain
public import Silmaril.SSA.RestrictiveExits.Terminating.Thms
public import Silmaril.SSA.RestrictiveExits.Uniform.Thms
public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Naturality

/-! Split the original input using two equivariant assertions. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {b : Bool} {L U V : LTyR (thr N).parts Γ l} {r s : Reg sig Γ l}
  {P : CAssn (thr N) Γ} {α β ε : Fx}

private def ends (B : sig.Ty) (L : LTyR (thr N).parts Γ l) (r : Reg sig Γ l) : CAssn T Γ :=
  ⟨fun γ => Terminating.twp (specs N) B (r.emb T) γ (L.at γ) (),
    fun π γ g a => Terminating.Arguments.perm π (r.emb T) γ (LTyR.at_smul_mem π L γ) () g a⟩

private def never (B : sig.Ty) (r : Reg sig Γ l) : CAssn T Γ :=
  ⟨fun γ => wp (specs N) B (r.emb T) γ ((noExit l).at γ) (),
    fun π γ g a => Proofs.perm π (r.emb T) γ (LTyR.at_smul_mem π (noExit l) γ) () g a⟩

theorem lift_reg (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε))
    (hr : D (.reg .part U (r.emb T) P α)) (ro : α.ro)
    (hs : D (.reg .part V (s.emb T) P β)) (so : β.ro) :
    D (.eqReg b L (r.emb T) (s.emb T) P) := by
  obtain ⟨B, a⟩ := Allocating.heap_admits (u := r) (L := L) (M := P) ⟨ε, d⟩
  let Y := ends B L r
  let Z := P.and (never B r)
  have cov : P.Entails (Y.or Z) := by
    intro γ g i
    rcases split hr ro i (a γ () i) with y | z
    · exact .inl y
    · right
      refine ⟨i, ?_⟩
      change g ∈ wp (specs N) B (r.emb T) γ ((noExit (N := N) l).at γ) ()
      rw [noExit_at]
      exact z
  have yes : Terminating.Admitted (specs N) B L r Y := fun _ _ _ h => h
  have no : Admits (specs N) B (noExit l) (r.emb T) Z := fun _ _ _ h => h.2
  obtain ⟨_, j⟩ := type_reg (𝓔 := eff N) (Ax := ax N) no
  obtain ⟨_, k⟩ := type_reg (𝓔 := eff N) (Ax := ax N) ((Uniform.admits_iff e).mp no)
  have sub : Z.Entails P := fun _ _ h => h.1
  exact .eqConseq (.eqOr (Terminating.heap_lift e yes)
    (nonreturning (.conseq .part hr sub) ro (.conseq .part hs sub) so j k)) cov

private theorem jump {A : sig.Ty} {t : Lbl sig Γ l (.arr A)} {P : CAssn (thr N) (A :: Γ)}
    (d : D (.lab .part L (t.emb T) (.arr A P ε))) :
    D (.reg .part L.wk ((LTm.app t.wk (.var .z)).emb T) P ε) := by
  simp only [LTm.emb, LTm.wk, LTm.emb_ren]
  have h := CDer.app (ε := ε) .part (d.wk' ax_substClosed A) (.var .z) (Fx.le_refl _)
  apply CDer.conseq .part h
  rintro ⟨γ, x⟩ w k
  simp only [Assn.subst, Assn.map, Model.val]
  exact k

theorem lift_lab {s t : Lbl sig Γ l k} {K : LTyR (thr N).parts Γ k}
    (e : LEqv s t) (d : D (.lab .part L (s.emb T) K)) (f : D (.lab .part L (t.emb T) K))
    (ro : ∀ γ x, (K.at γ x).Nonempty → (K.fx x).ro) : D (.eqLab b L (s.emb T) (t.emb T) K) := by
  induction K with
  | top => exact empty_eq _ _ d f
  | prod K H ih ik =>
    have h := CDer.andEta (b := b) (.pair .part (.fst .part d) (.snd .part d)) d
    have j := CDer.andEta (b := b) (.pair .part (.fst .part f) (.snd .part f)) f
    have u := ih (.fst_congr e) (.fst .part d) (.fst .part f) (fun γ x => ro γ (.inl x))
    have v := ik (.snd_congr e) (.snd .part d) (.snd .part f) (fun γ x => ro γ (.inr x))
    exact .transLab (.symmLab h) (.transLab (.congPair u v) j)
  | arr A H φ =>
    have u := jump d
    have v := jump f
    have h : D (.eqReg b L.wk ((LTm.app s.wk (.var .z)).emb T) ((LTm.app t.wk (.var .z)).emb T) H) := by
      by_cases p : φ.ro
      · exact lift_reg (.app_congr e.wk (.refl _)) u u p v p
      · exact .eqConseq .eqBot (fun ⟨γ, x⟩ w a => (p (ro γ x ⟨w, a⟩)).elim)
    simp only [LTm.emb, LTm.wk, LTm.emb_ren] at h u v
    exact .transLab (.symmLab (.arrEta (.lam .part u) d)) (.transLab (.congLam φ h) (.arrEta (.lam .part v) f))

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments

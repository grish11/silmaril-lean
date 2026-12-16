module

public import Silmaril.SSA.TypedCompleteness.Direct.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Direct.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


open Silmaril.SSA.AssertionCompleteness (heapStraight fragment)

variable {d n : ℕ} {r : RTm (model N) Γ (.arr A) .reg}

theorem grow (hr : Block A d n r) {i j : ℕ} (hi : d ≤ i) (hj : n ≤ j) : Block A i j r := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hi hj
  induction hr with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ v _ ih => rw [Nat.add_right_comm]; exact .let_ v ih
  | letpair v _ ih => rw [Nat.add_right_comm]; exact .letpair v ih
  | case v _ _ ih jh => rw [Nat.add_right_comm]; exact .case v ih jh
  | op f v h _ ih => rw [Nat.add_right_comm, Nat.add_assoc (cost f)]; exact .op f v h ih

theorem rename (hr : Block A d n r) (ρ : Ren Γ Δ) : Block A d n (r.ren ρ) := by
  induction hr generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih jh => exact .case _ (ih _) (jh _)
  | op f _ h _ ih => exact .op f _ h (ih _)

-- Labels in normal form consist entirely of pairs, top and
-- lambdas whose bodies are direct blocks.
private inductive Normal (N : Type) [DecidableEq N] [Infinite N] (A : sig.Ty) :
    {Γ : Ctx sig} → {p : sig.CTy} → LTm sig Γ (.arr A) p → Prop where
  | reg {Γ : Ctx sig} {d n : ℕ} {t : Reg sig Γ (.arr A)} :
      Block A d n (realize (model N) t) → Normal N A t
  | lam {Γ : Ctx sig} {B : sig.Ty} {r : Reg sig (B :: Γ) (.arr A)} : Normal N A r → Normal N A (.lam r)
  | pair {Γ : Ctx sig} {k l : sig.LTy} {s : Lbl sig Γ (.arr A) k} {t : Lbl sig Γ (.arr A) l} :
      Normal N A s → Normal N A t → Normal N A (.pair s t)
  | top {Γ : Ctx sig} : Normal N A (Γ := Γ) .top

variable {l : sig.LTy} {p : sig.CTy}

private theorem Normal.ren {s : LTm sig Γ (.arr A) p} (h : Normal N A s) (ρ : Ren Γ Δ) :
    Normal N A (s.ren ρ) := by
  induction h generalizing Δ with
  | reg h => exact .reg (TypedCompleteness.Proofs.realize_ren (N := N) _ ρ ▸ rename h ρ)
  | lam _ ih => exact .lam (ih ρ.lift)
  | pair _ _ ih jh => exact .pair (ih ρ) (jh ρ)
  | top => exact .top

-- Normalize with an arbitrary already-normal continuation. This
-- formulation handles both stoup binders without recursing on a reduct.
private theorem splice (t : LTm sig Γ l p) (h : fragment False (fun f => f ≠ SEOp.ch) t)
    {s : Lbl sig Γ (.arr A) l} (hs : Normal N A s) :
    ∃ u, Normal N A u ∧ LEqv (t.ssubst s) u := by
  induction t with
  | stoup => exact ⟨_, hs, .refl _⟩
  | fst _ ih =>
    obtain ⟨_, hnormal, e⟩ := ih h hs
    cases hnormal with
    | pair ha _ => exact ⟨_, ha, .trans (.fst_congr e) (.fst_pair _ _)⟩
  | snd _ ih =>
    obtain ⟨_, hnormal, e⟩ := ih h hs
    cases hnormal; rename_i _ hb
    exact ⟨_, hb, .trans (.snd_congr e) (.snd_pair _ _)⟩
  | pair _ _ ih jh =>
    obtain ⟨_, ha, ea⟩ := ih h.1 hs
    obtain ⟨_, hb, eb⟩ := jh h.2 hs
    exact ⟨_, .pair ha hb, .pair_congr ea eb⟩
  | top => exact ⟨_, .top, .refl _⟩
  | lam _ ih =>
    obtain ⟨_, ha, ea⟩ := ih h (hs.ren .wk)
    exact ⟨_, .lam ha, .lam_congr ea⟩
  | fix => exact h.1.elim
  | app _ v ih =>
    obtain ⟨_, hnormal, e⟩ := ih h hs
    cases hnormal; rename_i hnormal
    cases hnormal; rename_i hr
    exact ⟨.let_ v _, .reg (.let_ v hr), .trans (.app_congr e (.refl v))
      (.trans (.arr_beta _ v) (.symm (.let_beta v _)))⟩
  | let_ v _ ih =>
    obtain ⟨u, hnormal, e⟩ := ih h (hs.ren .wk)
    cases hnormal; rename_i hr
    exact ⟨.let_ v u, .reg (.let_ v hr), .let_congr (.refl _) e⟩
  | letpair v _ ih =>
    obtain ⟨u, hnormal, e⟩ := ih h ((hs.ren .wk).ren .wk)
    cases hnormal; rename_i hr
    exact ⟨.letpair v u, .reg (.letpair v hr), .letpair_congr (.refl _) e⟩
  | op f v _ ih =>
    obtain ⟨u, hnormal, e⟩ := ih h.2 (hs.ren .wk)
    cases hnormal; rename_i hr
    exact ⟨.op f v u, .reg (.op f v h.1 hr), .op_congr f (.refl _) e⟩
  | case v _ _ ih jh =>
    obtain ⟨u, hnormal, e⟩ := ih h.1 (hs.ren .wk)
    cases hnormal; rename_i hr
    obtain ⟨w, hnormal, f⟩ := jh h.2 (hs.ren .wk)
    cases hnormal; rename_i ht
    exact ⟨.case v u w,
      .reg (.case v (grow hr (le_max_left ..) (le_max_left ..))
        (grow ht (le_max_right ..) (le_max_right ..))), .case_congr (.refl _) e f⟩
  | abort v => exact ⟨.abort v, .reg (.abort (d := 0) (n := 0) v), .refl _⟩
  | slet _ t ih jh =>
    obtain ⟨u, hu, e⟩ := ih h.1 hs
    obtain ⟨w, hw, f⟩ := jh h.2 hu
    exact ⟨w, hw, .trans (.slet_congr e (.refl t)) (.trans (.slet_beta _ _) f)⟩

theorem flatten {r : Reg sig Γ (.arr A)} (hr : heapStraight r) :
    ∃ u d n, Block A d n (realize (model N) u) ∧ LEqv r u := by
  let id : Lbl sig Γ (.arr A) (.arr A) := .lam (.app .stoup (.var .z))
  have h : Normal N A id := .lam (.reg (.jump (d := 0) (n := 0) _))
  obtain ⟨u, hnormal, e⟩ := splice r hr h
  cases hnormal; rename_i hu
  have i := LEqv.slet_beta LTm.stoup r
  rw [LTm.ssubst_stoup] at i
  have j : LEqv LTm.stoup id := .symm (.arr_eta .stoup)
  exact ⟨u, _, _, hu, .trans i.symm (.trans (.slet_congr j (.refl r)) (.trans (.slet_beta id r) e))⟩

end SSA.TypedCompleteness.Direct.Proofs

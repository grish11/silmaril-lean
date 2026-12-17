module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Laws
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Reserve

/-! Tests with immediate signaling or eager execution of a fork. Adapts Cycles/Evaluation and Structural. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {eager : Bool}

/-- A held lock can block an eager worker. The test signals on that branch. -/
def toggle (x : 𝔸) (b : Bool) : Cmd 𝔸 Unit := fun s =>
  if s.2.val x = some (flag (!b)) then run false (wr x (flag b)) s else signal s

theorem wait_toggle (x : 𝔸) (b : Bool) : wait (toggle x b) = toggle x b := by
  funext s
  by_cases h : s.2.val x = some (flag (!b))
  · rw [toggle, ite_eq_left h, ← wait_run false (wr x (flag b))]
    apply Ans.congrBind
    rintro _ ⟨_, t⟩ i
    simp only [toggle, (pure_out.mp i).2.2.2, h, ↓reduceIte]
  · rw [toggle, ite_eq_right h, ← wait_signal]
    apply Ans.congrBind
    rintro _ ⟨_, t⟩ i
    simp only [toggle, (pure_out.mp i).2.2.2, h, ↓reduceIte]

noncomputable def test (eager : Bool) : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → CTm T Γ l p →
    (I).env Γ → Input 𝔸 p → Cmd 𝔸 ((I).lab l)
  | _, _, _, .stoup, _ => pureC
  | _, _, _, .fst t, γ => fun e => test eager t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => test eager t γ (.inr e)
  | _, _, _, .pair t u, γ => Sum.elim (test eager t γ) (test eager u γ)
  | _, _, _, .top, _ => PEmpty.elim
  | _, _, _, .lam r, γ => fun a => test eager r (γ, a) ()
  | _, _, _, .fix s t, γ => fixed (test eager s γ) (test eager t γ)
  | _, _, _, .app t v, γ => fun _ => test eager t γ ((I).val v γ)
  | _, _, _, .let_ v r, γ => test eager r (γ, (I).val v γ)
  | _, _, _, .op f v r, γ => fun _ => seq (run (tick f) (act f ((I).val v γ))) fun x => test eager r (γ, x) ()
  | _, _, _, .letpair v r, γ => test eager r ((γ, ((I).val v γ).1), ((I).val v γ).2)
  | _, _, _, .case v r s, γ => Sum.elim (fun a => test eager r (γ, a)) (fun b => test eager s (γ, b)) ((I).val v γ)
  | _, _, _, .abort v, γ => ((I).val v γ).elim
  | _, _, _, .slet t u, γ => fun a => seq (test eager u γ a) (test eager t γ)
  | _, _, _, .inhale _ P r, γ => fun _ => seq (run false (takeIn (P.fam γ))) fun x => test eager r (γ, x) ()
  | _, _, _, .exhale _ P r, γ => fun _ => seq (run false (giveOut (P.fam γ))) fun x => test eager r (γ, x) ()
  | _, _, _, .observe _ P r, γ => fun _ => seq (run false (see (P.fam γ))) fun x => test eager r (γ, x) ()
  | _, _, _, .new r, γ => fun _ => seq (run false fresh) fun x => test eager r (γ, x) ()
  | _, _, _, .newlock _ r, γ => fun _ => seq (run false (al (flag false))) fun x => test eager r (γ, x) ()
  | _, _, _, .destroy v r, γ => fun _ => seq (run false (fr ((I).val v γ))) fun _ => test eager r γ ()
  | _, _, _, .join _ r, γ | _, _, _, .detach _ r, γ => test eager r γ
  | _, _, _, .acquire v r, γ => fun _ => seq (toggle ((I).val v γ) true) fun _ => test eager r γ ()
  | _, _, _, .release v r, γ => fun _ => seq (toggle ((I).val v γ) false) fun _ => test eager r γ ()
  | _, _, _, .fork _ _ c r, γ => fun _ =>
      if eager then seq (test eager c γ ()) fun _ => seq (run false fresh) fun x => test eager r (γ, x) ()
      else signal

theorem test_subst {Δ : Ctx sig} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : (I).env Δ) :
    test eager (t.subst σ) δ = test eager t ((I).substEnv σ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, test, *, Model.val_subst, (I).substEnv_lift, RTm.fam_substS]

theorem test_ren {Δ : Ctx sig} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : (I).env Δ) :
    test eager (t.ren ρ) δ = test eager t ((I).renEnv ρ δ) := by
  rw [← CTm.subst_ofRen, test_subst, Model.substEnv_ofRen]

theorem test_wk {A : sig.Ty} (t : CTm T Γ l p) (γ : (I).env Γ) (a : (I).ty A) :
    test eager t.wk (γ, a) = test eager t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

theorem test_wait (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    wait (test eager t γ x) = test eager t γ x := by
  induction t <;> simp only [test, wait_seq, wait_run, wait_toggle, *]
  case fork _ _ _ _ ih _ => split <;> simp only [wait_seq, wait_signal, ih]
  case stoup => exact wait_run ..
  case fix => rw [unroll, wait_seq]; congr 1; apply_assumption
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_end (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    seq (test eager t γ x) pureC = test eager t γ x := by
  induction t <;> simp only [test, fixed, seq_assoc, *]
  case fork _ _ _ _ _ ih => split <;> simp only [seq_assoc, signal_seq, ih]
  case stoup => exact run_pure ..
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : (I).env Γ) :
    test eager (t.ssubst s) γ = fun x => seq (test eager t γ x) (test eager s γ) := by
  induction t generalizing k <;>
    simp only [CTm.ssubst, test, *, test_wk (𝔸 := 𝔸), seq_assoc, pure_seq, test_wait]
  case fork => funext a; cases eager <;> simp [seq_assoc, signal_seq]
  case case v _ _ _ _ => cases (I).val v γ <;> rfl
  case abort v => exact ((I).val v γ).elim
  case fix => funext a; exact (seq_assoc ..).symm
  all_goals funext a; cases a <;> rfl

variable {A B : sig.Ty} {γ : (model 𝔸).env Γ}

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm sig .pure Γ A) (γ : (I).env Γ) :
    test eager (u.subst₁ v) γ = test eager u (γ, (I).val v γ) := by
  rw [CTm.subst₁, test_subst, (I).substEnv_cons, (I).substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (δ : (I).env (A :: B :: Γ)) :
    test eager (u.ren Ren.swap) δ = test eager u ((δ.1.1, δ.2), δ.1.2) := by
  rw [test_ren, (I).renEnv_swap]

theorem test_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : (I).env Γ) :
    test eager (CTm.havoc Q r) γ () = havoc ((Q.wk (A := .unit)).fam γ) (test eager r γ ()) := by
  simp only [CTm.havoc, test, test_wk (𝔸 := 𝔸), havoc]
  rfl

theorem test_nat {n} (u : CTm T Γ m (.lab k)) (r : CTm T Γ l (.lab m))
    (t : CTm T Γ (.prod k n) (.lab n)) (x : (I).lab n) :
    test eager (.fix (u.ssubst r) t) γ x =
      test eager (.fix r (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ x := by
  simp only [test, test_ssubst, fixed]
  rw [← seq_assoc, ← loop_nat]
  congr 2
  funext a
  rw [← shift _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b with
  | inl y =>
    simp only [Sum.elim_inl, wait_seq, test_wait]
    exact (map_now _ _ (test_end u γ y)).symm
  | inr => exact wait_now _

theorem test_diag (r : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (x : (I).lab m) :
    test eager (.fix r (.fix .stoup t)) γ x =
      test eager (.fix r (t.ssubst (.pair .stoup (.snd .stoup)))) γ x := by
  have e : fixed pureC (test eager t γ) = loop (test eager t γ) := funext (loop_end _ (test_end t γ))
  simp only [test, test_ssubst, e]
  unfold fixed
  rw [loop_diag]
  congr 2
  funext a
  rw [← map_now _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b <;> rfl

end SSA.HeapTest.Locks

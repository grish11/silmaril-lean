module

public import Silmaril.Computability.Complexity.FiniteDispatch
public import Silmaril.Computability.UniformHaltingClock.Defs

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

/-! A finite indexed-product encoding of the native dependent TM2
configuration. Every field is a finite ordinal or a finite stack list, so the
encoding has no invalid-symbol cases. -/

structure NativeCodecs (p : Program) where
  stackCount : Nat
  labelCount : Nat
  stateCount : Nat
  alphabetCount : p.tm.K → Nat
  labelCode : p.tm.Λ ≃ Fin labelCount
  stateCode : p.tm.σ ≃ Fin stateCount
  alphabetCode : ∀ k, p.tm.Γ k ≃ Fin (alphabetCount k)

structure NativeCode (p : Program) (c : NativeCodecs p) where
  label : Option (Fin c.labelCount)
  state : Fin c.stateCount
  stackData : (k : p.tm.K) → List (Fin (c.alphabetCount k))

def encodeCfg (p : Program) (c : NativeCodecs p) (config : p.tm.Cfg) : NativeCode p c where
  label := config.l.map c.labelCode
  state := c.stateCode config.var
  stackData := fun k => (config.stk k).map (c.alphabetCode k)

def decodeCfg (p : Program) (c : NativeCodecs p) (code : NativeCode p c) : p.tm.Cfg where
  l := code.label.map c.labelCode.symm
  var := c.stateCode.symm code.state
  stk := fun k => (code.stackData k).map (c.alphabetCode k).symm

theorem decodeCfg_encodeCfg (p : Program) (c : NativeCodecs p) (config : p.tm.Cfg) :
    decodeCfg p c (encodeCfg p c config) = config := by
  cases config with
  | mk label state stackData =>
      simp only [encodeCfg, decodeCfg]
      congr
      · cases label <;> simp
      · simp
      · funext k
        simp

theorem encodeCfg_injective (p : Program) (c : NativeCodecs p) :
    Function.Injective (encodeCfg p c) := by
  intro a b equal
  rw [← decodeCfg_encodeCfg p c a, equal, decodeCfg_encodeCfg]

def codedStep (p : Program) (c : NativeCodecs p) (code : NativeCode p c) :
    Option (NativeCode p c) :=
  (p.tm.step (decodeCfg p c code)).map (encodeCfg p c)

theorem codedStep_encode (p : Program) (c : NativeCodecs p) (config : p.tm.Cfg) :
    codedStep p c (encodeCfg p c config) =
      (p.tm.step config).map (encodeCfg p c) := by
  simp [codedStep, decodeCfg_encodeCfg]

theorem stepAux_peek_empty {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (stackData : ∀ k, List (Γ k)) (empty : stackData k = []) :
    Turing.TM2.stepAux (.peek k f q) state stackData =
      Turing.TM2.stepAux q (f state none) stackData := by
  simp [Turing.TM2.stepAux, empty]

theorem stepAux_pop_empty {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (stackData : ∀ k, List (Γ k)) (empty : stackData k = []) :
    Turing.TM2.stepAux (.pop k f q) state stackData =
      Turing.TM2.stepAux q (f state none) (Function.update stackData k []) := by
  simp [Turing.TM2.stepAux, empty]

theorem stepAux_load {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (f : σ → σ) (q : Turing.TM2.Stmt Γ Λ σ) (state : σ)
    (stackData : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (.load f q) state stackData =
      Turing.TM2.stepAux q (f state) stackData := by
  rfl

theorem stepAux_branch {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (f : σ → Bool) (q r : Turing.TM2.Stmt Γ Λ σ) (state : σ)
    (stackData : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (.branch f q r) state stackData =
      bif f state then Turing.TM2.stepAux q state stackData
      else Turing.TM2.stepAux r state stackData := by
  rfl

theorem stepAux_halt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (state : σ) (stackData : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (.halt : Turing.TM2.Stmt Γ Λ σ) state stackData =
      ⟨none, state, stackData⟩ := rfl

end Silmaril.Computability.Complexity

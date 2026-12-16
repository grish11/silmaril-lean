module

public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/-! # Native nominal executions and interleavings -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Native

open _root_.SSA _root_.SSA.Nom
open scoped Pointwise

variable {𝔸 W X Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] (M : Machine 𝔸 S W)

/-- The machine checks every compatible frame and compares exits up to
the source's binding of private names. Total mode also excludes blocking
and divergence. -/
def execution (m : Mode) : Meaning Unit W X (Tree S.R X) :=
  fun _ c p q => M.TripleM m c p (post q)

def Runs (m : Mode) (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) : Prop :=
  Valid (execution M m) (contract (fun _ => P) c (fun _ => fiber Q))

theorem runs_iff (m : Mode) (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) :
    Runs M m c P Q ↔ M.TripleM m c P Q :=
  (contract_iff _ _ _ _).trans ⟨fun h => h (), fun h _ => h⟩

/-- Total safety yields an actual finite exit on every admissible whole
state, given the native finite-support and name-generation conditions. -/
theorem Runs.exists_exit {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    {s : Finset 𝔸} (hi : M.NoInvent) (hs : Supports (↑s : Set 𝔸) c)
    (ht : Runs M .tot c P Q) {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w) :
    ∃ B x w', M.Exits c w B x w' := by
  obtain ⟨safe, tot⟩ := (runs_iff ..).mp ht
  obtain ⟨nd, nb⟩ := tot h hh g w hj
  exact Machine.exists_exit hi hs (safe h hh g w hj).1 nb nd

/-- An institutional frame uses the source's finite-support hypotheses,
including support for the entire exit predicate. -/
theorem Runs.frame {m : Mode} {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)}
    {sQ sF : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F)
    (h : Runs M m c P Q) :
    Valid (execution M m) (framed (fun _ => P) c (fun _ => fiber Q) (fun _ => F)) := by
  have ht := (runs_iff M m c P Q).mp h
  apply (framed_iff _ _ _ _ _).mpr
  cases m <;> intro _ <;> exact ht.frame hQ hF

/-- Stepwise safety speaks about a *changing* frame. Include the final
known-name set in the exit sort. -/
def sharing (I : Set W) (D : Finset 𝔸) :
    Meaning Unit W (Finset 𝔸 × X) (Tree S.R X) :=
  fun _ c p q => ∀ h ∈ p, M.Safe I D c h (fun E => post (fun x => q (E, x)))

def Shares (I : Set W) (D : Finset 𝔸) (c : Tree S.R X) (P : Set W)
    (Q : Finset 𝔸 → Set (X × W)) : Prop :=
  Valid (sharing M I D) (contract (fun _ => P) c (fun _ y => fiber (Q y.1) y.2))

theorem shares_iff (I : Set W) (D : Finset 𝔸) (c : Tree S.R X) (P : Set W)
    (Q : Finset 𝔸 → Set (X × W)) :
    Shares M I D c P Q ↔ ∀ h ∈ P, M.Safe I D c h Q :=
  (contract_iff _ _ _ _).trans ⟨fun h => h (), fun h _ => h⟩

theorem Shares.inter (sch : M.Sched) {I P U : Set W} {D : Finset 𝔸}
    {c : Tree S.R X} {d : Tree S.R Y}
    {Q : Finset 𝔸 → Set (X × W)} {V : Finset 𝔸 → Set (Y × W)}
    (hQ : Monotone Q) (hV : Monotone V) (hc : Shares M I D c P Q) (hd : Shares M I D d U V) :
    Shares M I D (sch.inter c d) ((resource W).sep P U) (fun E => Machine.parPost 𝔸 (Q E) (V E)) :=
  (shares_iff ..).mpr fun _ ⟨_, _, hj, hp, hu⟩ =>
    Machine.Safe.inter sch hQ hV ((shares_iff ..).mp hc _ hp) ((shares_iff ..).mp hd _ hu) hj

end Silmaril.SSA.SeparationInstitution.Native

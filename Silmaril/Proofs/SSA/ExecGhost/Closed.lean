module

public import Silmaril.SSA.ExecGhost.Closed.Defs

/-! # Decision 45 and S12 for Neel Krishnaswami's resource machine -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Machine Pool

variable {𝔸 W F X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {D : Finset 𝔸} {w : W} {m : 𝔸} {sem : F → Set (Part 𝔸 W F)}
  {k frame : Part 𝔸 W F} {tokens : Tok 𝔸 F}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {M : Machine 𝔸 S W}

/-- Bidirectional erasure of all four observations of a safe closed
thread, including silent divergence. No separate safety premise on the erased program. -/
theorem closed_projection (hE : M.Equivariant) {p : S.Kind → Kind}
    {t : Tree (thrSigF 𝔸 F S).R X} {u : Thread 𝔸 S X}
    (hs : M.SafeD sem Q (fun _ => ∅) D t k)
    (fit : FitsAt sem (Cfg.closed m t k) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Projects p (Tree.forget t) u)
    (hv : Valid p M (St.init (Tree.forget t)) w) :
    Corresponds M sem frame D m (Cfg.closed m t k) u w := by
  have hr := Pool.Rel.init hs fit known main
  have h := project_runs hE (link_init ⟨_, Tree.forget_supports hs.supports⟩ hu he) hv
  have hn : ¬ M.withSched.Faults (run (St.init u)) w :=
    fun hf => no_scheduler_fault hE hr ((faults_run_iff hE).mp (h.faults.mpr hf))
  exact ⟨fun o => (h.exits o).symm.trans (exitsTo_closed_iff hE hs fit known main),
    iff_of_false hn (no_token_fault hr), hn, h.blocked.symm.trans (token_block_iff hE hr),
    h.diverges.symm.trans (diverges_closed_iff hE hs fit known main)⟩

/-- Bidirectional erasure of all four observations of a safe closed
thread. No separate safety premise on the erased program. -/
theorem closed_runs (hE : M.Equivariant) {p : S.Kind → Kind}
    {t : Tree (thrSigF 𝔸 F S).R X} {u : Thread 𝔸 S X}
    (hs : M.SafeD sem Q (fun _ => ∅) D t k)
    (fit : FitsAt sem (Cfg.closed m t k) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Erases p (Tree.forget t) u)
    (hv : Valid p M (St.init (Tree.forget t)) w) :
    Corresponds M sem frame D m (Cfg.closed m t k) u w := by
  exact closed_projection hE hs fit known main hu (projects_of_erases he) hv

variable {Sorts C G : Type} {El : Sorts → Type} [∀ s, Nominal 𝔸 (El s)]
  {exec : S.Kind → Prop} {r : Graph 𝔸 S El W F C G X} {c : C} {g : G}

/-- On the pinned typed machine, safety and executability yield S12.
Validity of observations and the decreasing measure are conclusions of
the proof, not extra premises. -/
theorem typed_graph_runs (hE : M.Equivariant)
    (hs : (M.withGhostT El).SafeD sem Q (fun _ => ∅) D (r.den (c, g)) k)
    (fit : FitsAt sem (Cfg.closed m (r.den (c, g)) k) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp (r.bare c)) (he : Exec exec r.effect) :
    Corresponds (M.withGhostT El) sem frame D m (Cfg.closed m (r.den (c, g)) k) (r.bare c) w := by
  have eqv := withGhostT_equivariant (El := El) hE
  have hn := no_scheduler_fault eqv (Pool.Rel.init hs fit known main)
  exact closed_runs eqv hs fit known main hu (graph_erases he c g) (valid_of_no_fault exec hn)

/-- Local functionality at reachable observation heads instead of the
global flag required by the pinned typed ghost machine. -/
theorem local_graph_runs (hE : M.Equivariant)
    (hs : (M.withGhost El).SafeD sem Q (fun _ => ∅) D (r.den (c, g)) k)
    (fit : FitsAt sem (Cfg.closed m (r.den (c, g)) k) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp (r.bare c)) (he : Exec exec r.effect)
    (pre : ∀ τ v, (M.withGhost El).PoolReaches (St.init (Tree.forget (r.den (c, g)))) w τ v →
      ∀ i s (P : Fam 𝔸 (El s) W) f, τ.tree i = some (Tree.node ⟨.inl (.inr (.observe s)), P⟩ f) →
        ∃ e, Determines P v e) :
    Corresponds (M.withGhost El) sem frame D m (Cfg.closed m (r.den (c, g)) k) (r.bare c) w := by
  exact closed_runs (withGhost_equivariant hE) hs fit known main hu (graph_erases he c g)
    (valid_of_determines exec pre)

/-- For inhabited observation sorts, finite support of the erased
program follows from safety of the source. -/
theorem typed_erasure [∀ s, Nonempty (El s)] (hE : M.Equivariant)
    (hs : (M.withGhostT El).SafeD sem Q (fun _ => ∅) D (r.den (c, g)) k)
    (fit : FitsAt sem (Cfg.closed m (r.den (c, g)) k) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D) (he : Exec exec r.effect) :
    Corresponds (M.withGhostT El) sem frame D m (Cfg.closed m (r.den (c, g)) k) (r.bare c) w := by
  have hin : InhabitedObs (kinds (𝔸 := 𝔸) (El := El) (W := W) exec) := by
    rintro (k | k) hp
    · by_cases hk : exec k <;> simp [kinds, hk] at hp
    · cases k with
      | observe s => exact inferInstanceAs (Nonempty (El s))
      | inhale _ | exhale _ | new => cases hp
  have hu := erases_supports hin (graph_erases he c g) (Tree.forget_supports hs.supports)
  exact typed_graph_runs hE hs fit known main ⟨D, hu⟩ he

variable {p : S.Kind → Kind} {σ τ τ' : St 𝔸 S X} {z z' : Cfg 𝔸 S W F X}
  {B E : Finset 𝔸} {w' : W}

/-- Finite prefixes project even when the resource pool has not yet
terminated. Rel and Link preserve the lock table at the endpoint. -/
theorem erase_token_path (hE : M.Equivariant) (h : Pool.Rel M sem m frame D σ w z)
    (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hr : RunG M sem frame D z B E z') :
    ∃ π : FinPerm 𝔸, ∃ σ' τ' v, Pool.Rel M sem m frame E σ' v z' ∧
      M.PoolReaches τ w τ' (π • v) ∧ Link (Erases p) (π • σ') τ' := by
  obtain ⟨s, v, path, h'⟩ := forget_path h hr
  obtain ⟨π, t, hr', L'⟩ := erase_reaches hE L hv path
  exact ⟨π, s, t, v, h', hr', L'⟩

theorem restore_token_path (hE : M.Equivariant) (h : Pool.Rel M sem m frame D σ w z)
    (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hr : M.PoolReaches τ w τ' w') :
    ∃ π : FinPerm 𝔸, ∃ B E z' σ', RunG M sem frame D z B E z' ∧
      Pool.Rel M sem m frame E σ' (π • w') z' ∧ Link (Erases p) σ' (π • τ') := by
  obtain ⟨π, s, path, L', _⟩ := lift_reaches hE L hv hr
  obtain ⟨ρ, B, E, y, hr', h'⟩ := restore_path hE h path
  exact ⟨ρ * π, B, E, y, ρ • s, hr', by simpa only [mul_smul] using h',
    by simpa only [mul_smul] using link_smul ρ L'⟩

/-- Finite prefixes project even when the resource pool has not yet
terminated. Rel and Link preserve the lock table at the endpoint. -/
theorem project_token_path (hE : M.Equivariant) (h : Pool.Rel M sem m frame D σ w z)
    (L : Link (Projects p) σ τ) (hv : Valid p M σ w) (hr : RunG M sem frame D z B E z') :
    ∃ π : FinPerm 𝔸, ∃ σ' τ' v, Pool.Rel M sem m frame E σ' v z' ∧
      M.PoolReaches τ w τ' (π • v) ∧ Link (Projects p) (π • σ') τ' := by
  obtain ⟨s, v, path, h'⟩ := forget_path h hr
  obtain ⟨π, t, hr', L'⟩ := project_reaches hE L hv path
  exact ⟨π, s, t, v, h', hr', L'⟩

theorem recover_token_path (hE : M.Equivariant) (h : Pool.Rel M sem m frame D σ w z)
    (L : Link (Projects p) σ τ) (hv : Valid p M σ w) (hr : M.PoolReaches τ w τ' w') :
    ∃ π : FinPerm 𝔸, ∃ B E z' σ', RunG M sem frame D z B E z' ∧
      Pool.Rel M sem m frame E σ' (π • w') z' ∧ Link (Projects p) σ' (π • τ') := by
  obtain ⟨π, s, path, L', _⟩ := recover_reaches hE L hv hr
  obtain ⟨ρ, B, E, y, hr', h'⟩ := restore_path hE h path
  exact ⟨ρ * π, B, E, y, ρ • s, hr', by simpa only [mul_smul] using h',
    by simpa only [mul_smul] using projected_link_smul ρ L'⟩

end SSA.ExecGhost.Proofs

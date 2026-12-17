module

import Silmaril.SSA.RoundNames.CachedName.Thms

/-! The same exact join in two fitting, supported worlds of Neel
Krishnaswami's standard SC heap. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Receipt.Cache
open scoped Pointwise ProdAlg

private abbrev test := collect.test reserve
private noncomputable abbrev here := collect.atPos reserve 0
private noncomputable abbrev next := collect.atPos reserve 1

-- The source actually reaches the named observer's last position at
-- *both* starts. The target covers that position at exactly one.
private theorem source (v : Val Nat) :
    Covers machine Std.Fml.sem test reserve (initial v (publish (.name 4))) here next := by
  obtain ⟨_, D, σ, h⟩ := collection v
  exact ⟨D, σ, PoolTraces.History.reach_iff.mpr ⟨_, h.along⟩⟩

example : Covers machine Std.Fml.sem test reserve (initial (.name 4) lookup) here next ∧
    Covers machine Std.Fml.sem test reserve (initial (.name 5) (publish (.name 4))) here next ∧
    ¬ Covers machine Std.Fml.sem test reserve (initial (.name 5) lookup) here next :=
  ⟨fixed test here next collector.named (supported (v := .name 4) (by decide)).state rfl (source _),
    source _, distinguished⟩

-- Positive test: compare lookup to itself. Apply the *uniform* rule
-- to a real publishing path and locate a receipt before the write.
example : ∃ ts, Logged machine Std.Fml.sem test [] ts
      (reserve, initial (.name 4) lookup, here) (reserve, initial (.name 4) (publish (.name 4)), here) ∧
    ∃ t ∈ ts, t.took Std.Fml.sem 4 ∧ ∃ c p, t.dst.pool.val t.actor = some (c, p) ∧ 4 ∈ supp p := by
  have start := supported (v := .name 4) (by decide)
  have second := supported (v := .name 5) (by decide)
  obtain ⟨ts, prefixRun⟩ := log (prelude (v := .name 4) (by decide) start.env start.state rfl)
  obtain ⟨N, D, publishRun, _⟩ := publication (.name 4)
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  have receipt := script_took (n := 0) (v := (D, stopped (.name 4))) pers Designated.SC.Std.mt_noInvent
    (LeR.refl target_valid) (Finset.Subset.refl _) (by decide) collector (Finset.Subset.refl _) start.id
    start.tbl start.part start.tok (fun _ => subset_rfl) (fits _ _) (apart _) (prefixRun.trans publishRun)
    (exposed _) edit cleared second.tbl (by simp)
  let store : Turn Nat sig Formula PUnit := ⟨initial (.name 4) (publish (.name 4)), 0, ∅, N, written (.name 4)⟩
  let stop : Turn Nat sig Formula PUnit := ⟨written (.name 4), 0, ∅, ∅, stopped (.name 4)⟩
  change ∃ t ∈ ts ++ ([store] ++ [stop]), t.took Std.Fml.sem 4 at receipt
  rw [← List.append_assoc] at receipt
  obtain ⟨t, ht, took⟩ := before_last receipt (Finset.Subset.refl _)
  rcases List.mem_append.mp ht with prior | atWrite
  · exact ⟨ts, prefixRun, t, prior, took, (Turn.received took).2.2⟩
  · exact (no_receipt (.name 4) N 4 t (List.mem_append_left [stop] atWrite) took).elim

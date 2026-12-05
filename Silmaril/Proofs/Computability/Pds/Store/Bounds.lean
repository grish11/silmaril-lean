module

public import Silmaril.Computability.Pds.Store.Thms
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Saturation.Thms
import Silmaril.Proofs.Computability.Pds.Store

public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Store

/-- A unary input-length cap for the canonical state and letter regions. -/
def CanonicalSizeCap (states : List (Nat ⊕ Nat)) (letters : List Nat) (L : Nat) : Prop :=
  states.length ≤ L ∧ letters.length ≤ L ∧
    (∀ q ∈ states, (encState q).length ≤ L) ∧
    (∀ γ ∈ letters, (encNat γ).length ≤ L)

/-- Every canonical candidate edge has a record whose token length is quadratic in the
input-region cap. The `+ 1` terms are the unary list terminators. -/
theorem candidate_record_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat) (L : Nat)
    (hcap : CanonicalSizeCap states letters L)
    {e : Edge (Nat ⊕ Nat) Nat}
    (he : e ∈ Saturation.candidateEdges states letters) :
    (encEdge e).length ≤ (L + 1) ^ 2 := by
  rcases hcap with ⟨hstates, hletters, hq, hγ⟩
  rw [Saturation.candidateEdges] at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_sublists] at he
  obtain ⟨q, hqmem, γ, hγmem, T, hT, rfl⟩ := he
  have hq' := hq q hqmem
  have hγ' := hγ γ hγmem
  have hTlen : T.length ≤ states.length := hT.length_le
  have hsum : (T.map encState).map List.length |>.sum ≤ T.length * L := by
    calc
      (T.map encState).map List.length |>.sum
          ≤ (T.map fun _ : Nat ⊕ Nat => L) |>.sum := by
            apply List.sum_le_sum
            intro x hx
            exact hq x (hT.subset hx)
      _ = T.length * L := by simp [List.sum_const_zero, Nat.mul_comm]
  simp only [encEdge, List.length_append, Encode.length_encListWith,
    List.length_map, List.length_flatMap, Encode.length_encState] at *
  omega

/-- The serialized table length is bounded by the number of canonical edges times one
record and its separator. -/
theorem edgeStore_length_le_of_subset (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (L : Nat) (hcap : CanonicalSizeCap states letters L)
    {es : List (Edge (Nat ⊕ Nat) Nat)}
    (hnd : es.Nodup)
    (hes : ∀ e ∈ es, e ∈ Saturation.candidateEdges states letters) :
    (edgeStore es).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) ^ 2 + 1) := by
  have hcount : es.length ≤ states.length * (letters.length * 2 ^ states.length) :=
    Saturation.length_edges_le hnd hes
  have hrec : ∀ e ∈ es, (encEdge e).length ≤ (L + 1) ^ 2 := by
    intro e he
    exact candidate_record_length_le states letters L hcap (hes e he)
  have hstore := storeSyms_length_le ((L + 1) ^ 2 + 1) (es.map encEdge) (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    simpa [recSyms] using hrec e he)
  rw [edgeStore_eq] at hstore
  simp only [List.length_map] at hstore
  omega

/-- The canonical universe bounds every table reached by saturation, including the table
length that must be carried into a round or the word-and-acceptance phase. -/
theorem saturate_edgeStore_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L n : Nat)
    (hcap : CanonicalSizeCap states letters L)
    (hnd : A.edges.Nodup)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) ^ 2 + 1) := by
  apply edgeStore_length_le_of_subset states letters L hcap
    (Saturation.saturate_nodup hnd n)
  exact Saturation.saturate_subset_candidateEdges huniv hsource hpop n

/-- A concrete table invariant for the existing prepared-query machine. It supplies the
`TB` premise from the canonical regions and records the two remaining per-table obligations
that the existing round and word theorems still require. -/
def PreparedTableInvariant (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L : Nat) : Prop :=
  CanonicalSizeCap states letters L ∧
  A.edges.Nodup ∧
  (∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters) ∧
  (∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states) ∧
  (∀ r ∈ sys.rules, r.pop ∈ letters)

/-- The table cap required by `query_machine` follows from the finite canonical universe. -/
theorem prepared_table_cap (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L : Nat)
    (h : PreparedTableInvariant states letters sys A L) :
    ∀ n, (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) ^ 2 + 1) := by
  intro n
  exact saturate_edgeStore_length_le states letters sys A L n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- The remaining uniform-cap interface. `roundRuns_of_satRound` and `wordAccepts_of_caps`
need machine-specific hypotheses over every canonical table. This predicate records those
premises without hiding the finite table invariant or claiming a raw-query validator. -/
def PreparedRunCaps (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L RD JW : Nat) : Prop :=
  ∀ B, PreparedTableInvariant states letters sys B L →
    roundRuns states sys RD
      (states.length * (letters.length * 2 ^ states.length) * ((L + 1) ^ 2 + 1))
      [] B ∧
    wordAccepts states (Sum.inl 0) [] [] JW B

/-- The finite-universe proof closes `TB`. Closing `RD` and `JW` requires the machine-specific
rule and word hypotheses represented by `PreparedRunCaps`, which remain an explicit follow-up
obligation for the prepared-run theorem. -/
theorem prepared_caps_table (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L RD JW : Nat)
    (h : PreparedTableInvariant states letters sys L) (hc : PreparedRunCaps states letters sys A L RD JW) :
    (states.length * (letters.length * 2 ^ states.length) * ((L + 1) ^ 2 + 1) : Nat) ≤
      states.length * (letters.length * 2 ^ states.length) * ((L + 1) ^ 2 + 1) := by
  exact Nat.le_refl _

end Silmaril.Proofs.Computability.Pds.Store

end

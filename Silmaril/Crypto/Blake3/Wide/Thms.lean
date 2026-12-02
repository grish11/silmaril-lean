module

public import Silmaril.Crypto.Blake3.Wide.Defs
public import Silmaril.Crypto.Blake3.Swar.Thms
import Silmaril.Proofs.Crypto.Blake3.Wide.Tree

/-! # Wide SWAR: theorems

Proofs are in `Silmaril.Proofs.Crypto.Blake3.Wide` (`Planes`: values in slots and `rep`;
`Lanes`: one lemma per lane operation on rows of every width; `Round`: one wide round and one
wide compression; `Spread`: `spread`, bit reversal and `scatter`; `Tree`: parent levels and the
tree).

* `stepW_eq`: for every width `k` and all inputs, one `stepW` computes the `k` specification
  compressions `compress32 (inp j)`, laid out by `wrow`. This is the reusable backend boundary.
* `cvTree_eq`, `cvTree_root_eq`: `cvTree` over `2^q` packed chaining values is the perfect tree
  of #6961's `Swar.parentNat` (`perfectNat`), root-flagged at the top. With `Swar.parentNat_eq`
  this is the specification `parentOutput compress32`.

The root theorem needs at least two chaining values (`q + 1 ≥ 1` levels): a ROOT output cannot be
made from one ordinary chaining value (a single-chunk root recompresses the chunk's last block).
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Wide

/-- **Backend boundary.** One wide step is `k` specification compressions, for every `k`. -/
theorem stepW_eq (k : Nat) (inp : Nat → Input) :
    stepW (width k) (wrow k (fun l j => (inp j).cv[l % 4]'(by omega)))
        (wrow k (fun l j => (inp j).cv[4 + l % 4]'(by omega))) (wrow k (fun l j => dLane (inp j) l))
        (msgW k (fun j => (inp j).block)) =
      ⟨wrow k (fun l j => (compress32 (inp j))[l % 4]'(by omega)),
        wrow k (fun l j => (compress32 (inp j))[4 + l % 4]'(by omega)), 0, 0⟩ :=
  Proofs.Crypto.Blake3.Wide.stepW_eq k inp

/-- `2^q` chaining values to their subtree chaining value: `q` wide parent levels compute the
perfect `Swar.parentNat` tree. -/
theorem cvTree_eq (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q)
    (hlt : ∀ x ∈ cvs, x < 2 ^ 256) : cvTree false q cvs = perfectNat (fun j => cvs[j]!) q 0 :=
  Proofs.Crypto.Blake3.Wide.cvTree_eq_perfectNat q cvs hlen hlt

/-- `2^(q+1)` chaining values to the root output: the top parent is root-flagged. -/
theorem cvTree_root_eq (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ (q + 1))
    (hlt : ∀ x ∈ cvs, x < 2 ^ 256) :
    cvTree true (q + 1) cvs =
      Swar.parentNat true (perfectNat (fun j => cvs[j]!) q 0) (perfectNat (fun j => cvs[j]!) q (2 ^ q)) :=
  Proofs.Crypto.Blake3.Wide.cvTree_root_eq_parentNat q cvs hlen hlt

/-- The same against the specification: the subtree chaining value of `2^q` chaining values. -/
theorem cvTree_spec (q : Nat) (cvs : List Nat) (hlen : cvs.length = 2 ^ q) :
    cvTree false q cvs =
      (CV.toO256 (perfect (fun j => Swar.cvOfNat cvs[j]!) q 0)).toNat :=
  Proofs.Crypto.Blake3.Wide.cvTree_eq q cvs hlen

end Silmaril.Crypto.Blake3.Wide

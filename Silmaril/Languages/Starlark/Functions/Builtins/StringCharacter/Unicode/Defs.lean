module

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- A search tree of inclusive Unicode code point intervals. -/
inductive ScalarRanges where
  | empty
  | node (first last : Nat) (left right : ScalarRanges)

/-- Each subtree lies within its half-open bounds. This separates the two
subtrees from the middle interval and checks that every interval is ordered. -/
def ScalarRanges.WellFormed (lower upper : Nat) : ScalarRanges → Prop
  | .empty => True
  | .node first last left right =>
    lower ≤ first ∧ first ≤ last ∧ last < upper ∧
      left.WellFormed lower first ∧ right.WellFormed (last + 1) upper

instance instDecidableWellFormed (lower upper : Nat) (ranges : ScalarRanges) : Decidable (ranges.WellFormed lower upper) :=
  match ranges with
  | .empty => isTrue True.intro
  | .node first last left right =>
    haveI := instDecidableWellFormed lower first left
    haveI := instDecidableWellFormed (last + 1) upper right
    inferInstanceAs (Decidable (lower ≤ first ∧ first ≤ last ∧ last < upper ∧
      left.WellFormed lower first ∧ right.WellFormed (last + 1) upper))

/-- Unordered membership in any interval. This specification imposes no search path. -/
def ScalarRanges.Covers (code : Nat) : ScalarRanges → Prop
  | .empty => False
  | .node first last left right =>
    (first ≤ code ∧ code ≤ last) ∨ left.Covers code ∨ right.Covers code

def ScalarRanges.contains (code : Nat) : ScalarRanges → Bool
  | .empty => false
  | .node first last left right =>
    if code < first then left.contains code
    else if last < code then right.contains code
    else true

end Silmaril.Languages.Starlark.Functions.Builtins

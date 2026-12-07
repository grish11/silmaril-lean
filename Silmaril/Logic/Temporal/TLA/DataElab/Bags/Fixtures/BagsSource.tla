---- MODULE BagsSource ----
EXTENDS Naturals, Bags

Both == SetToBag({1, 2}) (+) SetToBag({2})
TwiceTwo == CopiesIn(2, Both) = 2
OnceOne == CopiesIn(1, Both) = 1
Total == BagCardinality(Both) = 3
Absent == CopiesIn(3, Both) = 0
Member == BagIn(2, Both)
NonMember == ~BagIn(3, Both)
EmptyCount == BagCardinality(EmptyBag) = 0
EmptyCopies == CopiesIn(1, EmptyBag) = 0
NonFunctionCardinality == BagCardinality(TRUE)
ZeroCardinality == BagCardinality([e \in {1} |-> 0])
InfiniteCardinality == BagCardinality(SetToBag(Nat))
NonFunctionCopies == CopiesIn(1, TRUE)
NonSetToBag == SetToBag(TRUE)

Left == SetToBag({1, 2, 3}) (+) SetToBag({1, 2})
Right == SetToBag({1, 3, 4}) (+) SetToBag({3})
Diff == Left (-) Right
DiffOne == CopiesIn(1, Diff) = 1
DiffTwo == CopiesIn(2, Diff) = 2
DiffThree == CopiesIn(3, Diff) = 0
DiffThreeOut == ~BagIn(3, Diff)
DiffFour == CopiesIn(4, Diff) = 0
DiffTotal == BagCardinality(Diff) = 3
DiffBag == IsABag(Diff)
SelfDiff == Left (-) Left = EmptyBag
EmptyDiff == EmptyBag (-) Right = EmptyBag
ZeroDiff == [e \in {1} |-> 0] (-) EmptyBag = EmptyBag
DiffSub == Diff \sqsubseteq Left
CountSub == ~(Left \sqsubseteq SetToBag({1, 2, 3}))
DomainSub == ~(SetToBag({4}) \sqsubseteq Left)
EmptySub == EmptyBag \sqsubseteq Right
ReflSub == Right \sqsubseteq Right
InfiniteSub == SetToBag({1}) \sqsubseteq SetToBag(Nat)
LeftBag == IsABag(Left)
EmptyIsBag == IsABag(EmptyBag)
ZeroNotBag == ~IsABag([e \in {1} |-> 0])
BooleanNotBag == ~IsABag([e \in {1} |-> TRUE])
ZeroSub == ~([e \in {1} |-> 0] \sqsubseteq EmptyBag)
NonFunctionIsBag == IsABag(TRUE)

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====

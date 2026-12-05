---- MODULE RealArithmetic ----
EXTENDS Reals
Sum == 1.5 + 2.25 = 3.75
MixedSum == 0.5 + 1 = 1.5
IntegralSum == 0.5 + 0.5
Difference == 1 - 0.25 = 0.75
Negation == -0.5 = 0 - 0.5
Product == 0.5 * 0.5 = 0.25
MixedProduct == 3 * 0.5
IntegerArithmetic == 2 + 3 * 4 - 1
Less == 0.5 < 1
NotLess == 1.5 < 1.50
LessEq == 1.5 \leq 1.50
Greater == 2 > 1.99
GreaterEq == 0.1 \geq 0.2
MixedNegative == -1 < -0.5
SumInInt == 0.5 + 0.5 \in Int
BadSum == TRUE + 0.5
BadNegation == -{}
BadOrder == {} \leq 0.5
SameNonreal == {} \leq {}
RealPower == 0.5 ^ 2
FractionalInterval == 0.5 .. 2
====

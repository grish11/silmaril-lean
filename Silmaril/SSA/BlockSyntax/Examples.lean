module

public import Silmaril.SSA.BlockSyntax.Scalar
public import Silmaril.SSA.BlockSyntax.Iter

/-! # Two clients of the same typed block syntax -/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax.Examples

open Silmaril.MLIR.Arith (Width Block)
open _root_.SSA (Sig Tm)

/-- Pass the sum to an isolated body. All arithmetic is modular. -/
def squareSum (w : Width) : Block [w, w] w := ssa%[Scalar.backend] {
  ^entry(%x : w, %y : w) : w =>
    %sum = Scalar.addi(%x, %y) : w;
    %squared = Scalar.apply(%sum) isolated {
      ^body(%arg : w) : w =>
        %v = Scalar.muli(%arg, %arg) : w;
        yield %v
    } : w;
    yield %squared
}

theorem squareSum_denote (w : Width) (x y : BitVec w.val) :
    (squareSum w).denote (.cons x (.cons y .nil)) = (x + y) * (x + y) := rfl

/-- The two arms can each use the same local name. The right
arm returns the enclosing default, skipping its unused argument. -/
def fallback (S : Sig) (A B : S.Ty) : Tm S .pure [.sum A B, A] A :=
  ssa%[Iter.backend S .pure] {
    ^entry(%choice : .sum A B, %other : A) : A =>
      %out = Iter.cases(%choice)
        region { ^left(%arg : A) : A => yield %arg }
        region { ^right(%arg : B) : A => yield %other } : A;
      yield %out
  }

theorem fallback_eq (S : Sig) (A B : S.Ty) :
    fallback S A B = .let_ (.case (.var .z) (.var .z) (.var (.s (.s .z)))) (.var .z) := rfl

/-- Bind the components of a heterogeneous product in written order. -/
def swap (S : Sig) (A B : S.Ty) : Tm S .pure [.prod A B] (.prod B A) :=
  ssa%[Iter.backend S .pure] {
    ^entry(%p : .prod A B) : .prod B A =>
      (%x : A, %y : B) = Iter.split(%p);
      %result = Iter.pair(%y, %x) : .prod B A;
      yield %result
  }

theorem swap_eq (S : Sig) (A B : S.Ty) :
    swap S A B = .letpair (.var .z) (.let_ (.pair (.var .z) (.var (.s .z))) (.var .z)) := rfl

end Silmaril.SSA.BlockSyntax.Examples

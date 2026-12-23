import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient

/-!
# Quotient stacks with a smooth space

## Main definitions

* `WebsterWilliamson.QuotientStack.HasSmoothSpace S`: the space of the quotient stack is smooth.
-/

open AlgebraicGeometry CategoryTheory

namespace WebsterWilliamson.QuotientStack

/-- The space of a quotient stack is smooth, if it is the functor of points of a smooth scheme over
`k`. The quotient by an affine algebraic group is a smooth stack then. -/
def HasSmoothSpace {k : Type} [Field k] (S : QuotientStack k) : Prop :=
  ∃ X : Over (Spec (.of k)), Smooth X.hom ∧
    Nonempty (S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

end WebsterWilliamson.QuotientStack

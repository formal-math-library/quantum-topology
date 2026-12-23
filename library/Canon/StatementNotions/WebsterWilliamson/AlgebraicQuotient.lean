import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Quotients of varieties by affine algebraic groups

The group and the space of a quotient stack are arbitrary functors. Here they are the functors of
points of an affine algebraic group and of a variety.

## Main definitions

* `WebsterWilliamson.QuotientStack.IsAlgebraic S`: the quotient stack is the quotient of a variety
  by an affine algebraic group.
-/

open AlgebraicGeometry CategoryTheory

namespace WebsterWilliamson.QuotientStack

/-- A quotient stack is algebraic, if it is the quotient of a variety over `k` by an affine
algebraic group: the group is the functor of points of a smooth affine scheme over `k`, and the
space is the functor of points of a separated scheme of finite type over `k`.

See more: webster-williamson-geometric-construction-colored p.14 -/
class IsAlgebraic {k : Type} [Field k] (S : QuotientStack k) : Prop where
  exists_group : ∃ G : Over (Spec (.of k)), IsAffine G.left ∧ Smooth G.hom ∧
    Nonempty (S.group ⋙ forget GrpCat ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj G)
  exists_space : ∃ X : Over (Spec (.of k)), LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧
    IsSeparated X.hom ∧ Nonempty (S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

end WebsterWilliamson.QuotientStack

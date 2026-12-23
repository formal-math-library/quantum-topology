/-
The product of the circle and a closed oriented manifold.
-/
import Canon.Lemmas.Links2.CircleProduct.Space
import Canon.Surface.Torus

/-!
# The closed oriented manifold `S¹ × X`

## Main definition

* `Published2.CircleProduct.closedManifold X`: the product of the circle and the closed oriented
  manifold `X`, as a closed oriented manifold of one dimension more.
-/

noncomputable section

open BordismB

namespace Published2.CircleProduct

/-- **The closed oriented manifold `S¹ × X`**: the product of the circle and the closed oriented
manifold `X` of dimension `d`.  It has the product orientation: at a point `(z, x)` the
counterclockwise direction of the circle followed by a positive basis of the tangent space of `X` is
a positive basis.

See more: standard textbooks
Convention: the circle is the first factor, so for `X` of odd dimension the exchange of the factors, from `S¹ × X` to `X × S¹`, reverses orientation. -/
def closedManifold {d : ℕ} (X : ClosedOrientedManifold d) : ClosedOrientedManifold (d + 1) where
  carrier := Space X
  orientation := Manifold.ModelChange.orientation (contMDiffOn_model d 1)
    (contMDiffOn_model_symm d 1) (Surface.circleOrientation.prod X.orientation)

end Published2.CircleProduct

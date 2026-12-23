import Canon.GukovManolescu.Plumbing
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The orbifold Euler number of a star-shaped plumbing

* `Published3.starEulerNumber b L`: the Euler number of the Seifert fibration of the 3-manifold that
  is plumbed along a star with centre `b` and arms `L`.
-/

namespace Published3

/-- The **orbifold Euler number** `e = b + ∑ aᵢ / bᵢ` of the star-shaped plumbing tree with central
weight `b`, whose arms carry the weights `-k₁, -k₂, …`, read from the centre outwards, for the lists
`[k₁, k₂, …]` of `L`. The number `bᵢ / aᵢ` is the continued fraction `k₁ - 1 / (k₂ - ⋯)` of the arm.
The 3-manifold that is plumbed along the tree is a Seifert fibration over the sphere with this Euler
number.

See more: gukov-manolescu-two-variable-series p.15
Convention: an arm with `aᵢ = 0` or `bᵢ = 0` adds zero; no Seifert fibration has `bᵢ = 0`. -/
def starEulerNumber (b : ℤ) (L : List (List ℤ)) : ℚ :=
  b + (L.map fun k => (Plumbing.chainFraction k)⁻¹).sum

end Published3

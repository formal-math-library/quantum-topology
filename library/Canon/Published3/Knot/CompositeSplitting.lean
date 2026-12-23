/-
The exterior of a connected sum of knots, cut into the exteriors of the summands and a product
piece.
-/
import Canon.Knot.Quandle

/-!
# Splittings of composite knot exteriors

The exterior of a connected sum of `n` knots is made of the exteriors of the summands and of one
further piece, a disc with `n` holes times a circle.  The pieces meet along the boundary tori of the
summands, and there the circle factor runs along the meridians.

## Main definitions

* `Published3.discWithHoles n`: the disc with `n` holes.
* `Published3.CompositeSplitting h hμ`: such a splitting of the exterior of a knot.
-/

open Metric Set

namespace Published3

/-- The closed unit disc of the complex plane with `n` round holes in a row: the open discs of
radius `1/(4n)` around the points `0, 1/n, …, (n - 1)/n` are removed. -/
def discWithHoles (n : ℕ) : Set ℂ :=
  {p | ‖p‖ ≤ 1 ∧ ∀ i : Fin n, 1 / 4 ≤ ‖n * p - i‖}

/-- A *splitting of the exterior of a composite knot* `k = K₁ # ⋯ # Kₙ` of the 3-sphere into the
exteriors of the summands `Kᵢ` and a product piece.  The exteriors are those left by oriented
tubular neighbourhoods `ν` of `k` and `μᵢ` of `Kᵢ`.  The product piece is a disc with `n` holes
times a circle, embedded in the exterior of `k`; the exteriors of the summands are embedded too,
away from each other, and all together fill the exterior of `k`.  The torus over the outer circle of
the disc is the boundary torus of `k`.  The torus over the `i`-th hole is the boundary torus of
`Kᵢ`, and only there does the product piece meet the exterior of `Kᵢ`.  On all these tori the
circles of the disc run along the knots and the circle factor around them: the meridians of the
summands are meridians of `k`.

See more: budney-jsj-knot-complements p.21
See more: standard textbooks
Convention: the holes have a fixed place and shape, no restriction, as all discs with `n` holes are homeomorphic; every circle runs counterclockwise; the tubular neighbourhoods have any framings, so that of `k` is the sum of the others; trivial summands and the numbers `n = 0` and `n = 1` are allowed. -/
structure CompositeSplitting {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Knot.IsOrientedNeighbourhood k ν) {n : ℕ}
    {K : Fin n → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {μ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hμ : ∀ i, Knot.IsOrientedNeighbourhood (K i) (μ i)) where
  /-- The map of the product piece. -/
  product : C(discWithHoles n × Circle, Knot.neighbourhoodExterior ν)
  /-- The maps of the exteriors of the summands. -/
  summand : ∀ i, C(Knot.neighbourhoodExterior (μ i), Knot.neighbourhoodExterior ν)
  /-- Over the outer circle of the disc lies the boundary torus of the knot. -/
  product_outer : ∀ (p : discWithHoles n) (z w : Circle), (p : ℂ) = z →
    product (p, w) = h.boundaryPoint (z, w)
  /-- The product piece meets the exterior of the `i`-th summand in the torus over the `i`-th hole,
  which is the boundary torus of the summand. -/
  product_eq_iff : ∀ (i : Fin n) (p : discWithHoles n) (w : Circle)
    (x : Knot.neighbourhoodExterior (μ i)), product (p, w) = summand i x ↔
      ∃ z : Circle, n * (p : ℂ) = i + z / 4 ∧ x = (hμ i).boundaryPoint (z, w)
  /-- The product piece is embedded. -/
  product_injective : Function.Injective product
  /-- The exteriors of the summands are embedded. -/
  summand_injective : ∀ i, Function.Injective (summand i)
  /-- The exteriors of the summands are apart from each other. -/
  disjoint_summand : Pairwise fun i j => Disjoint (range (summand i)) (range (summand j))
  /-- The pieces fill the exterior. -/
  range_union : range product ∪ ⋃ i, range (summand i) = univ

end Published3

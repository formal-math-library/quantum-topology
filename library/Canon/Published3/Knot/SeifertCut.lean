import Canon.Knot.SeifertMatrix
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Cutting the complement of a link along a Seifert surface

Let `F` be a Seifert surface of a link `L` in `ℝ³`.  The complement of the link is the union of two
open sets: the complement of `F` and an open bicollar of the surface `F ∖ L`.  They overlap in the
two sides of the bicollar, and gluing copies of the two sets along these sides gives the infinite
cyclic covering of the complement of the link.

## Main definition

* `Published3.IsSeifertCut L F ν Y N P Q`: the pieces of the complement of `L` cut along `F` are
  `Y`, `N`, `P` and `Q`.
-/

namespace Published3

open scoped Manifold Topology

/-- The **complement of the link `L` cut along the Seifert surface `F`** consists of the four open
sets `Y`, `N`, `P` and `Q` of `ℝ³`: the complement `Y` of the surface, an open bicollar `N` of the
surface in the complement of the link, the positive side `P` of the bicollar and its negative side
`Q`.  The positive side is the one to which the positive unit normal field `ν` of the surface
points.

See more: cimasoni-studying-multivariable-alexander p.6
Convention: the source's case of a link in `ℝ³` whose components all have multiplicity one; `F` contains the link, so the source's surface is `F ∖ L`, and its bicollar is written with `ℝ` for the interval `(-1, 1)`. -/
structure IsSeifertCut {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Y N P Q : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The set `F` is a Seifert surface of the link, with positive unit normal field `ν`. -/
  isOrientedSurface : Knot.IsSeifertMatrix.IsOrientedSurface L F ν
  /-- The first piece is the complement of the surface. -/
  complement : Y = Fᶜ
  /-- The other pieces are an open bicollar of the surface without its boundary, and the two sides
  of this bicollar. -/
  collar : ∃ c : ContinuousMap.Bicollar
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(F \ L.carrier), EuclideanSpace ℝ (Fin 3))),
    N = Set.range c.toFun ∧ P = c.toFun '' {p | 0 < p.2} ∧ Q = c.toFun '' {p | p.2 < 0}
  /-- The bicollar does not meet the link. -/
  disjoint : Disjoint N L.carrier
  /-- The normal field points to the positive side. -/
  normal : ∀ x ∈ F \ L.carrier, ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • ν x ∈ P

end Published3

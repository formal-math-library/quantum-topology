/-
Surfaces of finite type up to homeomorphism: the standard closed surface of genus `g` and the
surfaces obtained from it by removing open discs and points.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs

/-!
# Surfaces of type `(g, n, p)`

The topological type of a connected orientable surface of finite type is fixed by three numbers:
its genus `g`, the number `n` of boundary circles and the number `p` of punctures.  This file
gives one concrete closed surface of each genus and says that a topological space has type
`(g, n, p)` when it is homeomorphic to that surface with `n` open discs and `p` points removed.

## Main definitions

* `Surface.standard g`: the closed surface of genus `g` in `ℝ³`, the double of a disc with `g`
  holes.
* `Surface.IsOfType S g n p`: the space `S` is a connected orientable surface of genus `g` with
  `n` boundary circles and `p` punctures.

The predicate is purely topological, so it applies to subspaces of other spaces as well as to
manifolds.  A smooth structure and an orientation are separate data.
-/

open scoped BigOperators

namespace Surface

/-- The standard closed orientable surface of genus `g`, as a subset of `ℝ³`: the points
`(x, y, z)` with `z² = (1 - x² - y²) · ∏_{i < g} ((x - cᵢ)² + y² - r²)`, where the centres
`cᵢ = -1 + (2 i + 1) / g` lie on the `x`-axis and `r = 1 / (3 g)`.  The right-hand side is
positive inside the unit disc with the `g` open discs of radius `r` about the `cᵢ` removed, zero
on its boundary circles and negative elsewhere, so this is two copies of a disc with `g` holes
glued along their boundary.  For `g = 0` it is the unit sphere.

See more: standard textbooks -/
def standard (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
    ∏ i : Fin g, ((q 0 - (-1 + (2 * (i : ℝ) + 1) / g)) ^ 2 + q 1 ^ 2 - (1 / (3 * (g : ℝ))) ^ 2)}

/-- The topological space `S` is a connected orientable surface of genus `g` with `n` boundary
circles and `p` punctures: it is homeomorphic to what is left of the standard closed surface of
genus `g` after removing `n` open discs with pairwise disjoint closures and `p` further points
off the closed discs.  Each disc is the image of the open unit disc under an open embedding of
the plane into the surface, its closure the image of the closed unit disc.  So
`IsOfType S g 0 0` says that `S` is a closed orientable surface of genus `g`, and
`IsOfType S g n 0` that it is compact of genus `g` with `n` boundary circles.

See more: kock-frobenius-algebras-2d-tqft-notes p.14
See more: fkl-dimension-trace p.6
See more: detcherry-kalfagianni-gromov-norm p.4 -/
def IsOfType (S : Type*) [TopologicalSpace S] (g n p : ℕ) : Prop :=
  ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g) (P : Finset (standard g)),
    (∀ j, Topology.IsOpenEmbedding (D j)) ∧
    Pairwise (fun i j => Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)) ∧
    (∀ j, Disjoint (D j '' Metric.closedBall 0 1) (P : Set (standard g))) ∧
    P.card = p ∧
    Nonempty (S ≃ₜ ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ)

end Surface

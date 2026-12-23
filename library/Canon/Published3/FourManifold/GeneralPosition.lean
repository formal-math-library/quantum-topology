/-
Discs and spheres of a 4-manifold which meet in simple points.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Discs and spheres of a 4-manifold which meet in simple points

A family of smooth discs and a family of smooth spheres in a 4-manifold with boundary meet in simple
points when they have finitely many common points, all of them transverse, and each of these lies on
one sheet of either family.  General position of several surfaces of one kind is that the map of
their disjoint union is a generic immersion (`TopologicalFour.IsGenericImmersion`).

## Main definition

* `Published3.FourManifold.MeetInSimplePoints D S`: the discs `D i` and the spheres `S j` meet in
  simple points.
-/

open Set Function Metric
open scoped ContDiff Manifold

namespace Published3.FourManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] {ι κ : Type*}

/-- The points which a family of discs has in common with a family of spheres. -/
def commonPoints (D : ι → EuclideanSpace ℝ (Fin 2) → M)
    (S : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) : Set M :=
  (⋃ i, D i '' closedBall 0 1) ∩ ⋃ j, range (S j)

/-- The smooth discs `D i` and the smooth spheres `S j` in the 4-manifold `M` **meet in simple
points**: they have finitely many common points; each of these is the image of exactly one point of
the discs, which lies in the interior of its disc, and of exactly one point of the spheres; and
there the disc and the sphere are transverse.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Kasprowski, Powell, Ray, Teichner, Embedding surfaces in 4-manifolds,
arXiv:2201.03961, Definition 2.3)
Convention: a disc is a map of the plane of which only the values on the closed unit disc matter; that the discs and spheres are immersed is not part of the condition, which allows each family multiple points elsewhere. -/
structure MeetInSimplePoints [IsManifold (𝓡∂ 4) ∞ M] (D : ι → EuclideanSpace ℝ (Fin 2) → M)
    (S : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) : Prop where
  /-- The discs are smooth. -/
  contMDiffOn_disc : ∀ i, ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (D i) (closedBall 0 1)
  /-- The spheres are smooth. -/
  contMDiff_sphere : ∀ j, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (S j)
  /-- There are finitely many common points. -/
  finite : (commonPoints D S).Finite
  /-- One point of the discs lies over a common point. -/
  existsUnique_disc : ∀ p ∈ commonPoints D S,
    ∃! x : ι × EuclideanSpace ℝ (Fin 2), x.2 ∈ closedBall 0 1 ∧ D x.1 x.2 = p
  /-- One point of the spheres lies over a common point. -/
  existsUnique_sphere : ∀ p ∈ commonPoints D S,
    ∃! y : κ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S y.1 y.2 = p
  /-- The discs meet the spheres in interior points. -/
  mem_ball : ∀ i, ∀ x ∈ closedBall 0 1, ∀ j y, D i x = S j y → x ∈ ball 0 1
  /-- The discs are transverse to the spheres. -/
  transverse : ∀ i, ∀ x ∈ closedBall 0 1, ∀ j y, D i x = S j y →
    Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (D i) (S j) x y)

end Published3.FourManifold

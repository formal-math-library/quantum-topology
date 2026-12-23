/-
Geometrically dual systems of curves on a surface.
-/
import Canon.Manifold.Intersection
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Geometrically dual systems of curves

Two systems of simple closed curves on a surface, numbered by the same indices, are geometrically
dual when the two curves with the same number cross once and curves with different numbers are
disjoint. On a closed surface of genus `g`, two dual systems of `g` disjoint circles are the lower
and the upper circles of the standard Heegaard diagram of the 3-sphere.

## Main definition

* `Published2.Heegaard.IsGeometricallyDual J α β`: the systems `α` and `β` are geometrically dual.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Heegaard

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The systems `α` and `β` of smooth simple closed curves on the surface `S`, numbered by the
same indices, are **geometrically dual**: the curve `α i` is disjoint from `β j` for `i ≠ j`, and
`α i` and `β i` have exactly one common point, at which they are transverse.

See more: ni-knot-floer-fibred p.11
Convention: the curves are parametrised by the unit circle; the dimension two is not asked for, but a pair of transverse circles with a common point forces it to be at most two; nothing is asked of two curves of one system, which are disjoint in a Heegaard diagram. -/
structure IsGeometricallyDual {ι : Type*} (α β : ι → Circle → S) : Prop where
  /-- The curves of the first system are smooth simple closed curves. -/
  isSmoothEmbedding_left : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (α i)
  /-- The curves of the second system are smooth simple closed curves. -/
  isSmoothEmbedding_right : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (β i)
  /-- Curves with different numbers are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (α i)) (range (β j))
  /-- Curves with the same number have exactly one common point. -/
  existsUnique_mem : ∀ i, ∃! p, p ∈ range (α i) ∩ range (β i)
  /-- Curves with the same number are transverse. -/
  transverse : ∀ i, Manifold.Transverse (𝓡 1) (𝓡 1) J (α i) (β i)

end Published2.Heegaard

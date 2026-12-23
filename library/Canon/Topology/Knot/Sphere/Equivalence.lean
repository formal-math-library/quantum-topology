/-
Knots and links as subsets: coarse equivalence, the unknot of the 3-sphere, ambient isotopy.
-/
import Canon.Knot.PiecewiseLinear
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Defs

/-!
# Coarse equivalence, the unknot and ambient isotopy of knots and links

A link is identified with its image, a subset of the ambient space; a knot may also be given by
a parametrisation, a map of the unit circle.  The 3-sphere is the unit sphere of
`EuclideanSpace ℝ (Fin 4)`.

## Main definitions

* `SphereKnot.CoarseEquivalent L₁ L₂`: some homeomorphism of the ambient space onto itself maps
  the subset `L₁` onto the subset `L₂`.
* `SphereKnot.IsUnknot f`: the map `f` of the circle into the 3-sphere is the core of an embedded
  solid torus, and its image is coarsely equivalent to the great circle
  `SphereKnot.greatCircle`.
* `SphereKnot.AmbientIsotopic K₁ K₂`: a piecewise linear family of homeomorphisms of the
  3-sphere, parametrised by the unit interval, moves the subset `K₁` onto the subset `K₂`.
-/

open Metric

namespace SphereKnot

/-- Two subsets `L₁`, `L₂` of a space `M` (in the source: two tame links in a closed oriented
`3`-manifold, a knot being a link with one component) are *coarsely equivalent*, or simply
*equivalent*, if a homeomorphism of `M` onto itself maps `L₁` onto `L₂`.  Nothing more is asked
of the homeomorphism: it may reverse the orientation of `M`, and no orientation of the links
enters.

See more: kegel-legendrian-knot-complement p.3
Convention: the relation is stated for arbitrary subsets of an arbitrary topological space; the source's case is that of tame links in a closed oriented 3-manifold, whose orientation plays no role in the relation. -/
def CoarseEquivalent {M : Type*} [TopologicalSpace M] (L₁ L₂ : Set M) : Prop :=
  ∃ f : M ≃ₜ M, f '' L₁ = L₂

/-- The standard plane circle in the 3-sphere, as a map of the unit circle: the point `ζ` goes to
`(Re ζ, Im ζ, 0, 0)`.  Its image is the great circle of the points of the sphere whose last two
coordinates vanish. -/
noncomputable def greatCircle (ζ : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0], by
    have hζ := Circle.normSq_coe ζ
    rw [Complex.normSq_apply] at hζ
    have h : ‖(!₂[(ζ : ℂ).re, (ζ : ℂ).im, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp
      linear_combination hζ
    exact mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h)⟩

/-- A map `f` of the unit circle into the 3-sphere is an *unknot*, or *trivial knot*, if

* it is tame: there is a topological embedding `φ` of the solid torus `S¹ × D²` into the sphere
  with `φ (z, 0) = f z` for all `z`, so that `f` is the core of a tube; and
* its image is coarsely equivalent (`SphereKnot.CoarseEquivalent`), as a subset of the sphere,
  to the image of `SphereKnot.greatCircle`, the great circle cut out by the vanishing of the last
  two coordinates.

Here `S¹` is the unit circle and `D²` the closed unit disc of the complex plane.  Nothing is
assumed of `f`; a map with a tube is continuous and injective.

See more: cdm-vassiliev-book p.20
Convention: the solid torus is the unit circle times the closed unit disc of the complex plane, and the embedding of the tube is topological; the standard circle is the great circle in the plane of the first two coordinates. -/
def IsUnknot (f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (∃ φ : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsEmbedding φ ∧ ∀ z, φ (z, ⟨0, mem_closedBall_self zero_le_one⟩) = f z) ∧
    CoarseEquivalent (Set.range f) (Set.range greatCircle)

/-- Two subsets `K₁`, `K₂` of the 3-sphere (in the source: two knots, or two links with finitely
many components) are *ambient isotopic*, or *equivalent*, if there is an ambient isotopy from
`K₁` to `K₂`: a piecewise linear homotopy `h : S³ × [0, 1] → S³`
(`Knot.IsPiecewiseLinearHomotopy`) such that every `h (·, t)` is a homeomorphism of the sphere
onto itself, `h (·, 0)` maps `K₁` onto `K₁`, and `h (·, 1)` maps `K₁` onto `K₂`.  The sphere
carries the piecewise linear structure of the boundary of the cube `[-1, 1]⁴`, to which it is
projected radially.

See more: purcell-hyperbolic-knot-theory p.14
See more: purcell-hyperbolic-knot-theory p.13
Convention: the source lets the homotopy be piecewise linear or smooth; the piecewise linear reading is taken, for the cube structure of the sphere; the relation is stated for arbitrary subsets, which covers knots, links and the empty link alike. -/
def AmbientIsotopic (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Knot.IsPiecewiseLinearHomotopy h ∧ (∀ t : unitInterval, IsHomeomorph fun x => h (x, t)) ∧
      (fun x => h (x, 0)) '' K₁ = K₁ ∧ (fun x => h (x, 1)) '' K₁ = K₂

end SphereKnot

/-
Oriented surface-knots in four-space and their equivalences.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Knot.SmoothAmbient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Surface-knots

A surface-knot is a closed oriented surface smoothly embedded in `ℝ⁴`.  The surface is a type with
a smooth structure modelled on the plane; it need not be connected and may be empty.

## Main definitions

* `SurfaceKnot M`: surface-knots with underlying surface `M`.
* `SurfaceKnot.reverse`: the same surface with the opposite orientation.
* `SurfaceKnot.AmbientIsotopic`: an ambient isotopy of `ℝ⁴` carries one onto the other with
  orientations.
* `SurfaceKnot.Equivalent`: an orientation-preserving diffeomorphism of `ℝ⁴` does so.
* `SurfaceKnot.IsInvertible`: equivalence with the reversed surface-knot.
-/

open scoped Manifold ContDiff

/-- A surface-knot with underlying surface `M`: an orientation of the closed surface `M` and a
smooth embedding of `M` in `ℝ⁴`.  The surface is compact and Hausdorff and has no boundary; it
need not be connected.

See more: kamada-knot-invariants-derived p.8
See more: cjkls-quandle-cohomology-state p.9
Convention: the oriented knotted surfaces, to which the source's state sums apply: the orientation is part of the data. A smooth embedding is kept as a parametrization, an injective immersion of the compact surface. -/
structure SurfaceKnot (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [CompactSpace M]
    [T2Space M] where
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡 2) M
  /-- The embedding. -/
  toFun : M → EuclideanSpace ℝ (Fin 4)
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡 4) ∞ toFun
  /-- The embedding is injective. -/
  injective : Function.Injective toFun
  /-- The embedding is an immersion. -/
  mfderiv_injective : ∀ a, Function.Injective (mfderiv (𝓡 2) (𝓡 4) toFun a)

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]

/-- The surface-knot `-K`: the same surface with the opposite orientation.

See more: kamada-knot-invariants-derived p.10 -/
noncomputable def reverse (K : SurfaceKnot M) : SurfaceKnot M :=
  { K with orientation := -K.orientation }

/-- Two surface-knots are ambient isotopic: a smooth ambient isotopy of `ℝ⁴` ends in a
diffeomorphism that carries the first onto the second, taking the orientation of the first to that
of the second.

See more: cjkls-quandle-cohomology-state p.9
Convention: the surface-knots may have different underlying surfaces; the carried orientation is compared through the diffeomorphism that the isotopy induces between them. -/
def AmbientIsotopic (K : SurfaceKnot M) (K' : SurfaceKnot N) : Prop :=
  ∃ g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N, K.orientation.Preserves K'.orientation g ∧
    Knot.SmoothAmbientIsotopic (𝓡 4) K.toFun (K'.toFun ∘ g)

/-- A map of `ℝ⁴` to itself preserves orientation: the determinant of its derivative is positive
everywhere. -/
def IsOrientationPreserving (h : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ x, 0 < (fderiv ℝ h x).det

/-- Two surface-knots are equivalent: an orientation-preserving diffeomorphism of `ℝ⁴` carries
the first onto the second and its restriction preserves the orientations of the surfaces.

See more: standard textbooks
Convention: a diffeomorphism of `ℝ⁴` preserves orientation when the determinant of its derivative is positive everywhere. -/
def Equivalent (K : SurfaceKnot M) (K' : SurfaceKnot N) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N), IsOrientationPreserving h ∧
      K.orientation.Preserves K'.orientation g ∧ h ∘ K.toFun = K'.toFun ∘ g

/-- A surface-knot is invertible when it is equivalent to itself with the opposite orientation.

See more: standard textbooks -/
def IsInvertible (K : SurfaceKnot M) : Prop := K.Equivalent K.reverse

end SurfaceKnot

/-
Alexander's theorem on smooth spheres in three-space: statements.
-/
import Canon.Knot.SmoothAmbient
import Canon.Surface.Curve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth spheres in three-space

Three-space is `EuclideanSpace ℝ (Fin 3)`.  The smooth Schoenflies theorem is stated in two
forms: for the image of the unit sphere under a smooth embedding, and for a compact connected
surface, cut out by a regular smooth function, on which every simple closed curve separates.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Port

/-- The smooth Schoenflies theorem in three-space.  Let `f` be smooth at the points of the unit
sphere, injective on it, with differential injective on the vectors tangent to it.  Then the
image of the unit sphere under `f` is the image of the unit sphere under a map `g` that is
smoothly ambient isotopic to the identity: `g` is the time-one map of a smooth family of
diffeomorphisms of space starting at the identity.

Catalogue: qt-thm-w-port-exists-isotopy-image-sphere -/
theorem exists_smoothAmbientIsotopic_image_sphere
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContDiffAt ℝ ∞ f x)
    (hinj : Set.InjOn f (sphere 0 1))
    (himm : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ v,
      ⟪x, v⟫ = 0 → fderiv ℝ f x v = 0 → v = 0) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) id g ∧
        g '' sphere 0 1 = f '' sphere 0 1 :=
  sorry

/-- Alexander's theorem for surfaces of genus zero.  Let `S` be the zero set of a smooth function
on three-space whose differential vanishes at no point of `S`.  If `S` is compact and connected
and the complement in `S` of every simple closed curve of `S` is disconnected, then some
diffeomorphism of space carries `S` onto a round sphere.

Catalogue: qt-thm-w-port-isroundable-of-separatedbycircles -/
theorem exists_diffeomorph_image_eq_sphere
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (hu : ContDiff ℝ ∞ u)
    (hregular : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 3))) (hS : S = {x | u x = 0})
    (hcompact : IsCompact S) (hconnected : IsConnected S)
    (hseparated : ∀ C : Set S, Surface.IsSimpleClosedCurve C → ¬ IsPreconnected Cᶜ) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
      (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ Φ '' S = sphere c r :=
  sorry

end Port

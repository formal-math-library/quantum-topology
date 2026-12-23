/-
Tests for the sphere as a closed oriented manifold.
-/
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Published2.ClosedManifold.Sphere

/-!
# Tests for the sphere as a closed oriented manifold

The orientation is that of the boundary of the ball, and is computed at the point `(1, 0, …, 0)`
and in the dimensions zero and one; the sphere with the opposite orientation is another closed
oriented manifold, which a reflection identifies with the sphere.
-/

namespace Published2.ClosedManifold.SphereSanity

open scoped Manifold ContDiff
open BordismB Module

/-- Link. The sphere is the closed oriented manifold that the lemmas of the library use. -/
theorem sphere_eq (n : ℕ) : sphere n = ClosedOrientedManifold.sphere n :=
  rfl

/-- Property. For `n ≥ 1` the sphere is the oriented boundary of the closed unit ball with its
standard orientation, by the inclusion. -/
theorem sphere_isBoundary_ball (n : ℕ) [NeZero n] :
    (sphere n).orientation.IsBoundary (Manifold.ClosedBall.sphereInclusion n)
      (Manifold.ClosedBall.orientation (n + 1)) :=
  Manifold.ClosedBall.isBoundary_sphereInclusion n

/-- Value. At the point `(1, 0, …, 0)` the vectors `e₁, …, eₙ`, in this order, are a positive basis
of the tangent space. -/
theorem sphere_positive_basis (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
    (hb : ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
        (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1) :
    b.orientation = (sphere n).orientation.toFun x :=
  Manifold.basis_orientation_eq_sphereOrientation_of_eq_single n x hx b hb

/-- Value. The sphere `S⁰` consists of the point `1` with the sign `+` and the point `-1` with the
sign `-`: the orientation of the empty basis is that of the point `x` exactly when `x > 0`. -/
theorem sphere_zero_sign (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (TangentSpace (𝓡 0) x)) :
    b.orientation = (sphere 0).orientation.toFun x ↔
      0 < (x : EuclideanSpace ℝ (Fin 1)) 0 := by
  refine (Manifold.basis_orientation_eq_sphereOrientation_iff 0 x b).trans ?_
  rw [Basis.det_apply, Matrix.det_fin_one]
  simp [Basis.toMatrix_apply]

/-- Link. The circle of the complex numbers of modulus one, run counterclockwise, is the sphere
`S¹`, by the map `z ↦ (Re z, Im z)`. -/
theorem sphere_one_circle :
    ∃ φ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (sphere 1).carrier,
      circle.orientation.Preserves (sphere 1).orientation φ ∧
        ∀ z : Circle, (φ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).1 =
          !₂[(z : ℂ).re, (z : ℂ).im] :=
  ⟨circleSphereDiffeo, preserves_circleSphereDiffeo, fun z => by
    ext i
    fin_cases i <;> rfl⟩

/-- Non-example. The sphere with the opposite orientation is not the sphere. -/
theorem sphere_ne_reverse (n : ℕ) : (sphere n).orientation ≠ (sphere n).reverse.orientation :=
  Manifold.sphereOrientation_ne_neg n

/-- Property. A reflection identifies the sphere with the sphere of the opposite orientation. -/
theorem sphere_reflection (n : ℕ) :
    ∃ φ : (sphere n).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (sphere n).reverse.carrier,
      (sphere n).orientation.Preserves (sphere n).reverse.orientation φ :=
  ⟨sphereReflection n, preserves_sphereReflection n⟩

end Published2.ClosedManifold.SphereSanity

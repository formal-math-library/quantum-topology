/-
Tests for the frame bundle of the sphere as a space of tuples.
-/
import Canon.Published2.SphereFrames.Homeomorph

/-!
# Tests for the frame bundle of the sphere

A frame goes to its base point and the velocities in `ℝⁿ⁺¹` of curves on the sphere with the vectors
of the frame as velocities.  The frame that belongs to a tuple stands at the first vector, and the
inclusion of the sphere sends its vectors to the others.
-/

namespace Published2.SphereFrameHomeomorphSanity

open scoped Manifold ContDiff
open Module Metric

variable {n : ℕ} (p : Manifold.OrientedFrameBundle (Manifold.sphereOrientation n))

/-- Value. The first vector of the tuple of a frame is the point at which the frame stands. -/
theorem sphereFrameHomeomorph_zero : (sphereFrameHomeomorph n p).1 0 = p.1.1 := rfl

/-- Value. If a curve on the sphere leaves the point of a frame with one of the vectors of the frame
as velocity, then its velocity in `ℝⁿ⁺¹` is the corresponding vector of the tuple. -/
theorem hasDerivAt_sphereFrameHomeomorph_succ (j : Fin n)
    {c : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡 n) c 0) (h0 : c 0 = p.1.1)
    (hv : (mfderiv 𝓘(ℝ) (𝓡 n) c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
      p.vec (finCongr finrank_euclideanSpace_fin.symm j)) :
    HasDerivAt (fun t => (c t : EuclideanSpace ℝ (Fin (n + 1))))
      ((sphereFrameHomeomorph n p).1 j.succ) 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : DifferentiableAt ℝ (fun t => (c t : EuclideanSpace ℝ (Fin (n + 1)))) 0 :=
    ((((contMDiff_coe_sphere (m := 1)) (c 0)).mdifferentiableAt one_ne_zero).comp 0
      hc).differentiableAt
  have h1 := Manifold.fderiv_coe_sphere_comp_apply n hc (1 : ℝ)
  rw [fderiv_apply_one_eq_deriv, hv, h0] at h1
  exact hd.hasDerivAt.congr_deriv h1

/-- Value. The frame that belongs to the tuple `(x, u₁, …, uₙ)` stands at `x`, and the differential
of the inclusion of the sphere sends its vectors to `u₁, …, uₙ`. -/
theorem sphereFrameHomeomorph_symm (v : sphereFrames n) :
    ((sphereFrameHomeomorph n).symm v).1.1 = v.1 0 ∧
      ∀ j, mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) ((sphereFrameHomeomorph n).symm v).1.1
          (((sphereFrameHomeomorph n).symm v).vec (finCongr finrank_euclideanSpace_fin.symm j)) =
            v.1 j.succ := by
  have h := congrArg Subtype.val ((sphereFrameHomeomorph n).apply_symm_apply v)
  exact ⟨congrFun h 0, fun j => congrFun h j.succ⟩

end Published2.SphereFrameHomeomorphSanity

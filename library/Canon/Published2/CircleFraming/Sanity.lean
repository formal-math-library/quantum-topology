import Canon.Lemmas.Manifold.FramePush
import Canon.Published2.CircleFraming

/-!
# Tests of the tangent framing of the circle

* Value: the vector at a point is the position vector, turned by a right angle.
* Properties: it is the only positively oriented unit vector; the framing is invariant under
  rotations.
-/

namespace Published2.CircleFraming.Sanity

open Manifold Metric Module
open scoped Manifold

/-- Value.  The vector at the point `x` is `x`, turned by a right angle. -/
theorem mvfderiv_vec (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) x
      ((circleFraming x).vec i) = !₂[-x.1 1, x.1 0] := by
  obtain ⟨v, h0, h1⟩ := CircleRotation.exists_velocity_eq 1 x
  have h2 : (circleFraming x).vec i = v :=
    congrArg (fun q : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
      (q.2 : EuclideanSpace ℝ (Fin 1))) h0
  rw [h2, h1, one_smul]
  rfl

/-- Property.  Every positively oriented frame of length one is the frame of the framing. -/
theorem eq_circleFraming (p : OrientedFrameBundle (sphereOrientation 1))
    (h : ∀ i, ‖mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) p.1.1
      (p.vec i)‖ = 1) :
    p = circleFraming p.1.1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  obtain ⟨⟨x, w⟩, b, hb, hw⟩ := p
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  obtain ⟨v, h0, h1⟩ := CircleRotation.exists_velocity_eq 1 x
  refine (hw i).trans (Eq.trans ?_ h0.symm)
  refine congrArg (Bundle.TotalSpace.mk x) (injective_mvfderiv_subtypeVal_sphere (n := 1) x ?_)
  have h2 : mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) x (b i) ∈
      (ℝ ∙ (x : EuclideanSpace ℝ (Fin 2)))ᗮ := range_mvfderiv_subtypeVal (n := 1) x ▸ ⟨b i, rfl⟩
  have h3 : ‖mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) x (b i)‖ =
      1 := by
    have h := h i
    rwa [show OrientedFrameBundle.vec ⟨(x, w), b, hb, hw⟩ i = b i from
      congrArg (fun q : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
        (q.2 : EuclideanSpace ℝ (Fin 1))) (hw i)] at h
  have h4 := (basis_orientation_eq_sphereOrientation_iff 1 x b).1 hb
  obtain rfl : i = Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 1) :=
    Fin.cast_injective finrank_euclideanSpace_fin (Subsingleton.elim (α := Fin 1) _ _)
  have h5 := CircleRotation.sq_add_sq x
  rw [h1]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at h3
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h2
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, PiLp.inner_apply,
    Fin.sum_univ_two] at h2 h3 h4
  generalize mvfderiv (𝓡 1) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) x
    (b (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 1))) = u at h2 h3 h4 ⊢
  have h6 : x.1 0 * u 1 - u 0 * x.1 1 = 1 := by
    rw [← sq_eq_sq₀ (sub_pos.2 h4).le zero_le_one]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * h5 + h3 - (u 0 * x.1 0 + u 1 * x.1 1) * h2
  ext k
  fin_cases k
  · change u 0 = 1 * -x.1 1
    linear_combination -u 0 * h5 + x.1 0 * h2 - x.1 1 * h6
  · change u 1 = 1 * x.1 0
    linear_combination -u 1 * h5 + x.1 1 * h2 + x.1 0 * h6

/-- Property.  A rotation of the circle preserves the framing. -/
theorem tangentMap_circleFraming (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : 0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    tangentMap (𝓡 1) (𝓡 1) (sphereEquiv A) ((circleFraming x).1.2 i) =
      (circleFraming (sphereEquiv A x)).1.2 i := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  obtain ⟨v, h0, h1⟩ := CircleRotation.exists_velocity_eq 1 x
  have h2 : IsOrientedFrame (sphereOrientation 1)
      (sphereEquiv A x, fun _ => tangentMap (𝓡 1) (𝓡 1) (sphereEquiv A) ⟨x, v⟩) := h0 ▸
    OrientedFrameBundle.isOrientedFrame_tangentMap ((preserves_sphereEquiv_iff 1 A).2 hA) rfl
      (circleFraming x)
  have h3 := mvfderiv_coe_sphere_mfderiv_of_linear 1
    (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (sphereEquiv A) (fun _ => rfl) x ((contMDiff_sphereEquiv A).mdifferentiableAt (by simp)) v
  have h4 := eq_circleFraming ⟨_, h2⟩ fun i => by
    refine (congrArg norm h3).trans ((A.norm_map _).trans ?_)
    rw [h1, one_smul, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two, CircleRotation.quarterTurn, add_comm] using CircleRotation.sq_add_sq x
  change tangentMap (𝓡 1) (𝓡 1) (sphereEquiv A) (CircleRotation.velocity 1 x) = _
  rw [h0]
  exact congrFun (congrArg (fun p : OrientedFrameBundle (sphereOrientation 1) => p.1.2) h4) i

end Published2.CircleFraming.Sanity

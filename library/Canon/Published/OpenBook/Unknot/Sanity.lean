/-
Tests for the fibration of the complement of the unknot in the three-sphere.
-/
import Canon.Published.OpenBook.Unknot
import Canon.Lemmas.Manifold3.SphereOpenBook
import Canon.Manifold3.OpenBook

/-!
# Tests for the angular fibration of the unknot

* The angle along a meridian of the unknot is the angle of the meridian, so the fibration has no
  continuous logarithm.
* It is the angle of an open book of the oriented three-sphere with the unknot as binding.
* The closure of a page is a closed disc bounded by the unknot.
-/

namespace Published.OpenBook.UnknotSanity

open Metric Set Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Value: the angle of a point whose second complex coordinate is a positive multiple of `exp (it)`
is `t`. -/
theorem unknotFibration_eq_exp (x : ↥(Knot.sphereUnknotᶜ)) {b t : ℝ} (hb : 0 < b)
    (h2 : x.1.1 2 = b * Real.cos t) (h3 : x.1.1 3 = b * Real.sin t) :
    unknotFibration x = Circle.exp t := by
  have h : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = b * Circle.exp t := by
    rw [h2, h3, Circle.coe_exp]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [unknotFibration, h, Complex.arg_real_mul _ hb, Circle.exp_arg]

/-- The angular fibration has no continuous logarithm: it turns once around the circle along the
circle of the points `(0, exp (it))`, a meridian of the unknot. -/
theorem not_exists_log :
    ¬ ∃ f : ↥(Knot.sphereUnknotᶜ) → ℝ, Continuous f ∧ ∀ x, unknotFibration x = Circle.exp (f x) := by
  rintro ⟨f, hf, h⟩
  let dual (t : ℝ) : ↥(Knot.sphereUnknotᶜ) := ⟨⟨!₂[0, 0, Real.cos t, Real.sin t], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp⟩, fun h => by
    have h2 : Real.cos t = 0 := h.1
    have h3 : Real.sin t = 0 := h.2
    simpa [h2, h3] using Real.sin_sq_add_cos_sq t⟩
  have hd : Continuous dual := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hn : ∀ t, ∃ n : ℤ, f (dual t) - t = n * (2 * Real.pi) := fun t => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((h (dual t)).symm.trans
      (unknotFibration_eq_exp (dual t) one_pos (one_mul _).symm (one_mul _).symm))
    exact ⟨n, by linarith⟩
  have hp : dual (2 * Real.pi) = dual 0 := by simp [dual]
  obtain ⟨n, hn0⟩ := hn 0
  have hc : ContinuousOn (fun t => f (dual t) - t) (Icc 0 (2 * Real.pi)) :=
    ((hf.comp hd).sub continuous_id).continuousOn
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' Real.two_pi_pos.le hc
    (show (n - 1 / 2 : ℝ) * (2 * Real.pi) ∈ Icc (f (dual (2 * Real.pi)) - 2 * Real.pi)
        (f (dual 0) - 0) by
      rw [hp]
      constructor <;> nlinarith [Real.pi_pos])
  obtain ⟨m, hm⟩ := hn t
  have h2 : (n : ℝ) - 1 / 2 = m := mul_right_cancel₀ Real.two_pi_pos.ne' (ht.symm.trans hm)
  have h3 : (2 * n - 1 : ℤ) = 2 * m := by
    exact_mod_cast (by linarith : (2 * n - 1 : ℝ) = 2 * m)
  omega

/-- The second complex coordinate of the lemma library. -/
theorem z₂_eq (x : EuclideanSpace ℝ (Fin 4)) : Knot.OpenBook.z₂ x = ⟨x 2, x 3⟩ := by
  apply Complex.ext <;> simp

/-- The unknot is the axis of the lemma library. -/
theorem sphereUnknot_eq_axis : Knot.sphereUnknot = Knot.OpenBook.axis :=
  Set.ext fun _ => Knot.OpenBook.mem_axis_iff.symm

/-- The angular fibration is `z₂ / |z₂|`, the angular coordinate of the lemma library. -/
theorem unknotFibration_eq_proj (x : ↥(Knot.sphereUnknotᶜ)) :
    unknotFibration x = Knot.OpenBook.proj ⟨x, fun h => x.2 (sphereUnknot_eq_axis.symm.subset h)⟩ := by
  have h0 : Knot.OpenBook.z₂ x.1.1 ≠ 0 := fun h => x.2 (sphereUnknot_eq_axis.symm.subset h)
  apply Circle.ext
  rw [Knot.OpenBook.coe_proj, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)),
    unknotFibration, ← z₂_eq, Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The angular fibration is the angle of an open book of the oriented three-sphere whose binding is
the unknot. -/
theorem exists_openBook :
    ∃ B : Manifold3.OpenBook (Manifold.sphereOrientation 3), B.binding.carrier = Knot.sphereUnknot ∧
      ∀ x : ↥(Knot.sphereUnknotᶜ), B.proj x = unknotFibration x := by
  let g := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))
  have hg : 0 < LinearMap.det (g.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
    simp [g]
  refine ⟨⟨1, one_pos, _, _, Manifold3.SphereBook.isOpenBook_disc g hg⟩, ?_, fun x => ?_⟩
  · ext x
    show x ∈ (Knot.SphereTube.greatCircle.mapDiffeo (Manifold3.SphereBook.move g)).carrier ↔ _
    rw [Knot.Link.carrier_mapDiffeo, show ⇑(Manifold3.SphereBook.move g) = fun x => x from rfl,
      image_id', sphereUnknot_eq_axis]
    exact Manifold3.SphereBook.mem_greatCircle_iff x
  · rw [unknotFibration_eq_proj, Knot.OpenBook.coe_proj, div_eq_inv_mul, ← Complex.ofReal_inv,
      ← Complex.real_smul]
    rfl

/-- The closure of each page is a closed disc whose edge is the unknot. -/
theorem exists_closed_page (θ : Circle) :
    ∃ f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding f ∧
      range f = closure (Subtype.val '' (unknotFibration ⁻¹' {θ})) ∧
      f '' {w | ‖w.1‖ = 1} = Knot.sphereUnknot := by
  have hc : Continuous (Knot.OpenBook.lift θ) :=
    Knot.OpenBook.continuous_lift.comp (Continuous.prodMk continuous_const continuous_id)
  have hi : Function.Injective (Knot.OpenBook.lift θ) := fun w w' h => by
    apply Subtype.ext
    rw [← Knot.OpenBook.z₁_lift θ w, ← Knot.OpenBook.z₁_lift θ w', h]
  refine ⟨Knot.OpenBook.lift θ, (hc.isClosedEmbedding hi).isEmbedding, ?_, ?_⟩
  · rw [← Knot.OpenBook.page_eq_range, ← Knot.OpenBook.closure_image_fibre]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, fun h => y.2 (sphereUnknot_eq_axis.subset h)⟩,
        (unknotFibration_eq_proj _).trans hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, (unknotFibration_eq_proj y).symm.trans hy, rfl⟩
  · rw [sphereUnknot_eq_axis]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (Knot.OpenBook.lift_mem_axis_iff θ w).2 hw
    · intro hx
      exact ⟨⟨Knot.OpenBook.z₁ x, mem_closedBall_zero_iff.2 (Knot.OpenBook.norm_z₁_le x)⟩,
        Knot.OpenBook.mem_axis_iff_norm_z₁.1 hx,
        Knot.OpenBook.lift_z₁ (Knot.OpenBook.axis_subset_page θ hx)⟩

end Published.OpenBook.UnknotSanity

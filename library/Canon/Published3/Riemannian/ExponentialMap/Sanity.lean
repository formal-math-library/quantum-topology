/-
Tests for the exponential map of a Riemannian manifold.
-/
import Canon.Lemmas.Links3.Riemannian.ExponentialMap
import Canon.Lemmas.Links3.Riemannian.HyperbolicCurves
import Canon.Lemmas.Links3.Riemannian.IncompleteLine
import Canon.Published3.Riemannian.ExponentialMap
import Canon.Published3.Riemannian.GeodesicAt.Sanity

/-!
# Tests for the exponential map of a Riemannian manifold

* The exponential map follows every geodesic, and near the zero vector it is defined and smooth,
  with the identity as its derivative at zero.
* In Euclidean space `exp_p v` is `p + v`; in hyperbolic space a half circle orthogonal to the
  boundary gives a value that is not on the straight line.
* For the incomplete metric `e^{-2x} dx²` on the line, `exp_0 v` is `-log (1 - v)` for `v < 1`, and
  `1` is not in the domain.
-/

namespace Published3.Riemannian.ExponentialMapSanity

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open _root_.Riemannian (flatMetric hyperbolicMetric expMetric)

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Property.** Every geodesic from `p` passes, at the times `s` between `0` and `1`, through the
values of the exponential map at the multiples `s v` of its initial velocity `v`. -/
theorem exponentialMap_smul_eq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) (γ : ℝ → M)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsGeodesicAt g γ t) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    exponentialMap g (γ 0) (s • mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0 (1 : ℝ)) = γ s :=
  exponentialMap_smul ⟨rfl, rfl, h⟩ hs

/-- **Property.** Near the zero vector the exponential map is defined and smooth, and its derivative
at zero is the identity. -/
theorem exponentialMap_near_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) (p : M) :
    ∃ r > 0, (∀ v : E, ‖v‖ < r → v ∈ exponentialDomain g p) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun v : E => exponentialMap g p v) (Metric.ball 0 r) ∧
      HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v : E => exponentialMap g p v) 0
        (ContinuousLinearMap.id ℝ E) :=
  exists_contMDiffOn_exponentialMap g p

end Manifold

/-- **Value.** In the Euclidean plane `exp_p v` is `p + v`. -/
theorem exponentialMap_plane (p v : EuclideanSpace ℝ (Fin 2)) :
    exponentialMap (flatMetric (EuclideanSpace ℝ (Fin 2))) p v = p + v := by
  have h0 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have h : IsGeodesicFrom (flatMetric (EuclideanSpace ℝ (Fin 2))) p v fun t : ℝ => p + t • v :=
    ⟨by simp, by rw [mfderiv_eq_fderiv]; exact h0.deriv,
      fun t _ => (GeodesicAtSanity.isGeodesicAt_flatMetric_iff _).2 ⟨p, v, fun _ => rfl⟩ t⟩
  simpa using exponentialMap_eq h

/-- **Value.** In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the exponential map at the origin
sends `∂_μ` to the point with `r = log (cosh 1)` and `μ = tanh 1`. -/
theorem exponentialMap_hyperbolic :
    exponentialMap hyperbolicMetric 0 !₂[0, 1, 0] = !₂[Real.log (Real.cosh 1), Real.tanh 1, 0] := by
  refine exponentialMap_eq ⟨?_, ?_, fun t _ =>
    (GeodesicAtSanity.isUnitSpeedGeodesicAt_halfCircle t).1⟩
  · ext i
    fin_cases i <;> simp
  · rw [mfderiv_eq_fderiv]
    refine (HyperbolicCurves.hasDerivAt_halfCircle 0).deriv.trans ?_
    simp

/-- **Value.** For the incomplete metric `e^{-2x} dx²` on the line, the exponential map at `0` sends
`v < 1` to `-log (1 - v)`. -/
theorem exponentialMap_incomplete (v : ℝ) (hv : v < 1) :
    exponentialMap expMetric 0 v = -Real.log (1 - v) := by
  have h := exponentialMap_eq (g := expMetric) (p := 0) (v := v)
    (γ := fun t => -Real.log (1 - v * t)) ⟨by simp, IncompleteLine.mfderiv_zero v, fun t ht =>
      IncompleteLine.isGeodesicAt ?_⟩
  · rwa [mul_one] at h
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp
    · exact (mul_lt_mul_of_pos_right hv h0).trans_le ((one_mul t).trans_le ht.2)

/-- **Non-example.** For the incomplete metric `e^{-2x} dx²` on the line, the vector `1` is not in
the domain of the exponential map at `0`. -/
theorem one_notMem_exponentialDomain : (1 : ℝ) ∉ exponentialDomain expMetric 0 := by
  rintro ⟨γ, h0, h1, h⟩
  obtain ⟨t, ht, h'⟩ := IncompleteLine.exists_not_isGeodesicAt zero_lt_one h0 h1
  exact h' (h t (inv_one (G := ℝ) ▸ ht))

end Published3.Riemannian.ExponentialMapSanity

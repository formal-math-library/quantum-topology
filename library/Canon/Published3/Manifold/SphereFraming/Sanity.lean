/-
Tests for the standard stable framing of the sphere and the Lie framing of the circle.
-/
import Canon.Published3.Manifold.SphereFraming
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published3.sphereStableFraming` and `Published3.circleLieFraming`

The stable framing of the sphere sends the basis vector of the trivial line to the outward unit
normal vector, and the tangent vectors to the vectors orthogonal to it. At the two points of the
sphere of dimension `0` it has opposite signs. The Lie framing of the circle sends the velocity of
the curve `(cos t, sin t)` to `1`, and in the stable framing these tangent vectors turn once round
the origin.
-/

namespace Published3.SphereFramingSanity

open scoped Manifold ContDiff
open Metric

/-- Value. The basis vector of the trivial line goes to the outward unit normal vector. -/
theorem sphere_normal (n : ℕ) (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereStableFraming n).equivAt z (0, 1) = z := by
  change mvfderiv (𝓡 n) (Subtype.val : _ → EuclideanSpace ℝ (Fin (n + 1))) z 0 + (1 : ℝ) • z.1 = z
  rw [map_zero, one_smul, zero_add]

/-- Property. The velocity of a curve in the sphere goes to its velocity in `ℝⁿ⁺¹`. -/
theorem sphere_velocity (n : ℕ) (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) :
    (sphereStableFraming n).equivAt (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ), 0) =
      deriv (fun s => (γ s : EuclideanSpace ℝ (Fin (n + 1)))) t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp t ((contMDiff_coe_sphere (m := 1) (γ t)).mdifferentiableAt one_ne_zero) hγ
  rw [mfderiv_eq_fderiv] at h
  have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => L 1) h
  rw [← fderiv_apply_one_eq_deriv]
  refine Eq.trans ?_ h1.symm
  change mvfderiv (𝓡 n) (Subtype.val : _ → EuclideanSpace ℝ (Fin (n + 1))) (γ t) _ +
    (0 : ℝ) • (γ t).1 = _
  rw [zero_smul, add_zero]
  rfl

/-- Value. At the two points `1` and `-1` of the sphere of dimension `0` the stable framing has
opposite signs. -/
theorem sphere_zero (z : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (ε : ℝ)
    (hz : z.1 = EuclideanSpace.single 0 ε) (s : ℝ) :
    (sphereStableFraming 0).equivAt z (0, s) = EuclideanSpace.single 0 (s * ε) := by
  have h : ((0 : TangentSpace (𝓡 0) z), s) = s • ((0 : TangentSpace (𝓡 0) z), (1 : ℝ)) := by
    simp
  rw [h, map_smul, sphere_normal, hz]
  ext i
  simp

/-- Value. The anticlockwise velocity of the circle has the coordinate `1` in the Lie framing. -/
theorem circle_velocity (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hγ : ∀ t, (γ t : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos t, Real.sin t]) (t : ℝ) :
    circleLieFraming.equivAt (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ), 0) = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 γ := by
    have h1 : ContDiff ℝ 1 fun t : ℝ => (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 fun t => (γ t).1 := by
      simp only [hγ]
      exact h1.contMDiff
    exact h2.codRestrict_sphere fun t => (γ t).2
  have hd : deriv (fun s => (γ s : EuclideanSpace ℝ (Fin 2))) t = !₂[-Real.sin t, Real.cos t] := by
    have h1 : HasDerivAt (fun t : ℝ => ![Real.cos t, Real.sin t]) ![-Real.sin t, Real.cos t] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_sin t
    simp only [hγ]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h1).deriv
  have h := sphere_velocity 1 γ t (hs.mdifferentiableAt one_ne_zero)
  have h1 : mvfderiv (𝓡 1) (Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)) = !₂[-Real.sin t, Real.cos t] := by
    refine Eq.trans ?_ (h.trans hd)
    exact (add_eq_left.2 (zero_smul ℝ (γ t).1)).symm
  refine (congrArg (inner ℝ (circleTangent (γ t).1)) h1).trans ?_
  rw [hγ, PiLp.inner_apply, Fin.sum_univ_two]
  change -Real.sin t * -Real.sin t + Real.cos t * Real.cos t = 1
  linear_combination Real.sin_sq_add_cos_sq t

/-- Property. The stable framing sends the unit tangent vector of the Lie framing at the point
`(x, y)` of the circle to `(-y, x)`. These vectors turn once round the origin, while the stable
framing of the circle that comes from the Lie framing keeps them constant. -/
theorem circle_symm (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) z)
    (hv : circleLieFraming.equivAt z (v, 0) = 1) :
    (sphereStableFraming 1).equivAt z (v, 0) = !₂[-z.1 1, z.1 0] := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hz : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere z
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
    simpa using h
  refine (add_eq_left.2 (zero_smul ℝ z.1)).trans ?_
  set u := mvfderiv (𝓡 1) (Subtype.val : _ → EuclideanSpace ℝ (Fin 2)) z v
  have h1 : inner ℝ (circleTangent z) u = 1 := hv
  have h2 : inner ℝ z.1 u = 0 := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    rw [← range_mvfderiv_subtypeVal (n := 1) z]
    exact ⟨v, rfl⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_two, circleTangent, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  change u = _
  ext i
  fin_cases i
  · change u 0 = -z.1 1
    linear_combination z.1 0 * h2 - z.1 1 * h1 - u 0 * hz
  · change u 1 = z.1 0
    linear_combination z.1 1 * h2 + z.1 0 * h1 - u 1 * hz

end Published3.SphereFramingSanity

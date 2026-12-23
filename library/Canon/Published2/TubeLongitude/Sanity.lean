/-
Tests for the longitude of a knot determined by a tube.
-/
import Canon.Published2.TubeLongitude
import Canon.Knot.Peripheral.Sanity

/-!
# Tests for the longitude determined by a tube

* The values of the longitude; it is a simple closed curve on the boundary torus, it meets the
  meridian circle in one point, and in the ambient space it is homotopic to the knot.
* It represents the parallel of the tube in the knot group, and in the 3-sphere the preferred
  longitude exactly if it is trivial in homology.
* The longitude of the standard tube of the great circle of the 3-sphere, in coordinates, and the
  longitudes of the twisted tubes, which wind around the great circle any number of times.
* The longitude of a smooth tube is its parallel.
-/

namespace Published2.TubeLongitudeSanity

open Published2.TubeLongitude Knot Topology Metric
open scoped unitInterval Manifold

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- Value. The longitude of the tube `ν` passes through the points `ν (z, 1)`. -/
theorem coe_longitude (h : IsTube K ν) (z : Circle) :
    (longitude h z : M) = ν (z, ⟨1, by simp⟩) := by
  rw [longitude, ContinuousMap.coe_mk, h.coe_boundaryTorus]
  simp

/-- Example. The longitude of the solid torus `S¹ × D²` as a tube of its core is the circle
`z ↦ (z, 1)`. -/
theorem longitude_id_core
    (h : IsTube {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} id) (z : Circle) :
    (longitude h z).1.1 = z ∧ ((longitude h z).1.2 : ℂ) = 1 :=
  ⟨rfl, rfl⟩

/-- Property. The longitude is a simple closed curve. -/
theorem injective_longitude (h : IsTube K ν) : Function.Injective (longitude h) := fun _ _ hz =>
  congrArg Prod.fst (h.injective_boundaryTorus hz)

/-- Property. The longitude meets the circle `ν ({z} × S¹)` of the meridian at `z` in one point
only. -/
theorem longitude_eq_boundaryTorus_iff (h : IsTube K ν) (z u w : Circle) :
    longitude h u = h.boundaryTorus (z, w) ↔ u = z ∧ w = 1 := by
  refine h.injective_boundaryTorus.eq_iff.trans (Prod.ext_iff.trans ?_)
  simp only [eq_comm]

/-- Property. The longitude runs alongside the knot: in the ambient space it is homotopic to the
core `z ↦ ν (z, 0)` of the tube, through the circles `ν (S¹ × {s})` with `0 ≤ s ≤ 1`. -/
theorem exists_homotopy_longitude (h : IsTube K ν) :
    ∃ F : C(I × Circle, M), (∀ z, F (0, z) = ν (z, 0)) ∧ (∀ z, F (1, z) = longitude h z) ∧
      ∀ s z, F (s, z) ∈ K ↔ s = 0 := by
  have hs : ∀ s : I, ((s : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun s => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact s.2.2
  refine ⟨⟨fun p => ν (p.2, ⟨((p.1 : ℝ) : ℂ), hs p.1⟩),
    h.1.continuous.comp (by fun_prop)⟩, fun z => ?_, fun z => ?_, fun s z => ?_⟩
  · exact congrArg (fun w => ν (z, w)) (Subtype.ext (by simp))
  · rw [coe_longitude]
    exact congrArg (fun w => ν (z, w)) (Subtype.ext (by simp))
  · have hK : ν (z, ⟨((s : ℝ) : ℂ), hs s⟩) ∈ K ↔ ((s : ℝ) : ℂ) = 0 := by
      conv_lhs => rw [← h.2.1]
      refine ⟨fun ⟨q, hq, hqs⟩ => ?_, fun h0 => ⟨_, h0, rfl⟩⟩
      rw [h.1.injective hqs] at hq
      exact hq
    refine hK.trans ⟨fun h0 => Subtype.ext (by simpa using h0), fun h0 => by simp [h0]⟩

/-- Property. In the knot group the longitude, run once from `z = 1`, represents the parallel of
the tube. -/
theorem fromPath_longitude (h : IsTube K ν)
    (γ : Path (h.boundaryTorus (1, 1)) (h.boundaryTorus (1, 1)))
    (hγ : ∀ t : I, γ t = longitude h (Circle.exp (2 * Real.pi * t))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = h.parallel (1, 1) :=
  (h.parallel_eq_of_forall (1, 1) γ fun t => by rw [hγ, one_mul]; rfl).symm

/-- Property. In the 3-sphere the longitude represents the preferred longitude `h.longitude` of the
knot, the one that is trivial in homology, exactly if it is itself trivial in homology. -/
theorem fromPath_longitude_eq_longitude_iff {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube K ν) (γ : Path (h.boundaryTorus (1, 1)) (h.boundaryTorus (1, 1)))
    (hγ : ∀ t : I, γ t = longitude h (Circle.exp (2 * Real.pi * t))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = h.longitude (1, 1) ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  have h1 := h.longitude_eq_parallel_mul_meridian_zpow_iff (1, 1) 0
  rw [zpow_zero, mul_one] at h1
  rw [fromPath_longitude h γ hγ]
  exact eq_comm.trans h1

/-- Example. The longitude of the standard tube of the great circle `x₂ = x₃ = 0` of the 3-sphere
is the circle `z ↦ (√3 / 2 * z, 1 / 2)`, parallel to the great circle. -/
theorem longitude_sphereTube (h : IsTube Sphere3.greatCircle sphereTube) (z : Circle) :
    (longitude h z).1.1 = !₂[√3 / 2 * (z : ℂ).re, √3 / 2 * (z : ℂ).im, 1 / 2, 0] := by
  have h3 : √(1 - 1 / 4) = √3 / 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [coe_longitude]
  ext i
  fin_cases i <;> simp [sphereTube, tubeRadius, ← h3]

/-- Property. The longitude of the tube twisted `k` times around the knot is the curve
`z ↦ ν (z, z ^ k)`. -/
theorem longitude_twist (h : IsTube K ν) (k : ℤ) (z : Circle) :
    longitude (h.twist k) z = h.boundaryTorus (z, z ^ k) := by
  refine Subtype.ext (congrArg ν (Prod.ext rfl (Subtype.ext ?_)))
  show ((z ^ k : Circle) : ℂ) * ((1 : Circle) : ℂ) = ((z ^ k : Circle) : ℂ)
  simp

/-- Non-example. The longitude depends on the tube: for every integer `k` some tube of the great
circle has a longitude that represents the `k`-th power of the generator of the knot group. -/
theorem exists_longitude_eq (k : ℤ) :
    ∃ (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsTube Sphere3.greatCircle ν)
      (γ : Path (h.boundaryTorus (1, 1)) (h.boundaryTorus (1, 1))),
      (∀ t : I, γ t = longitude h (Circle.exp (2 * Real.pi * t))) ∧
        Sphere3.fundamentalGroupGreatCircleCompl _
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd k := by
  have h := isTube_sphereTube.twist k
  refine ⟨_, h, (torusParallelLoop (1, 1)).map h.boundaryTorus.continuous, fun t => ?_, ?_⟩
  · exact congrArg (fun z => h.boundaryTorus (z, 1)) (one_mul _)
  · exact parallel_twist_sphereTube k h (1, 1)

/-- Property. For the solid torus `(z, w) ↦ T (arg z, w)` of a smooth tube `T` of a knot in a
3-manifold the longitude is the parallel of `T`. -/
theorem longitude_tube {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {L : Link (𝓡 3) N 1} (T : Tube L)
    (t : ℝ) : (longitude (isTube_tube_arg T) (Circle.exp t) : N) = T.parallel 0 0 t := by
  rw [coe_longitude]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = Complex.arg (Circle.exp t : ℂ) + k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t)).symm
    exact ⟨k, hk⟩
  have hp : Function.Periodic (fun s => T 0 (s, 1)) (2 * Real.pi) := fun s => T.periodic 0 s 1
  show T 0 (Complex.arg (Circle.exp t : ℂ), 1) = T 0 (t, 1)
  conv_rhs => rw [hk]
  exact ((hp.int_mul k) _).symm

end Published2.TubeLongitudeSanity

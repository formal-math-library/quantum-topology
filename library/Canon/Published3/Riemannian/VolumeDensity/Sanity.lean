/-
Tests for the volume density of a metric in coordinates.
-/
import Canon.Published3.Riemannian.VolumeDensity
import Canon.Riemannian.Volume
import Canon.Riemannian.Witnesses
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Tests for the volume density

* Euclidean space has density `1`; in the plane the density is `√(EG - F²)`, so that the hyperbolic
  plane `(dx² + dy²) / y²` has density `1 / y²`, polar coordinates `dr² + r² dθ²` have density
  `|r|`, and the constant metric `2 dx² + 2 dx dy + 2 dy²` has density `√3`.
* The density of a metric is positive; that of a degenerate form and that of `dx² - dy²` is `0`.
* Multiplying the metric by `c ≥ 0` multiplies the density by `√(cⁿ)`, and a linear change of
  coordinates `A` multiplies it by `|det A|`.
* The density of a metric on a manifold in a chart, `Riemannian.chartVolumeDensity`, is the
  density of its coordinate expression.
-/

namespace Published3.Riemannian.VolumeDensitySanity

open scoped Manifold ContDiff
open Bundle

/-- Euclidean space has the density `1`. -/
theorem volumeDensity_flat (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    volumeDensity (fun _ => innerSL ℝ) y = 1 := by
  have h : (Matrix.of fun i j : Fin n => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 1 := by
    ext i j
    simp [Matrix.one_apply, EuclideanSpace.inner_single_left]
  rw [volumeDensity, h, Matrix.det_one, Real.sqrt_one]

section Plane

variable {g : EuclideanSpace ℝ (Fin 2) →
  EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}

/-- The density of a metric `E dx² + 2 F dx dy + G dy²` on the plane is `√(EG - F²)`. -/
theorem volumeDensity_plane {e f h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ y u v, g y u v = e y * (u 0 * v 0) + f y * (u 0 * v 1 + u 1 * v 0) +
      h y * (u 1 * v 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    volumeDensity g y = √(e y * h y - f y ^ 2) := by
  rw [volumeDensity, Matrix.det_fin_two]
  simp [hg, sq]

/-- In the upper half-plane, with the metric `(dx² + dy²) / y²` of the hyperbolic plane, the
density is `1 / y²`. -/
theorem volumeDensity_halfPlane (hg : ∀ y u v, g y u v = (u 0 * v 0 + u 1 * v 1) / y 1 ^ 2)
    (x y : ℝ) : volumeDensity g !₂[x, y] = 1 / y ^ 2 := by
  rw [volumeDensity_plane (e := fun y => 1 / y 1 ^ 2) (f := fun _ => 0)
    (h := fun y => 1 / y 1 ^ 2) fun y u v => by rw [hg]; ring]
  have h : 1 / y ^ 2 * (1 / y ^ 2) - 0 ^ 2 = (1 / y ^ 2) ^ 2 := by ring
  change √(1 / y ^ 2 * (1 / y ^ 2) - 0 ^ 2) = 1 / y ^ 2
  rw [h, Real.sqrt_sq (by positivity)]

/-- In polar coordinates `dr² + r² dθ²` the density of the plane is `|r|`. -/
theorem volumeDensity_polar (hg : ∀ y u v, g y u v = u 0 * v 0 + y 0 ^ 2 * (u 1 * v 1))
    (r t : ℝ) : volumeDensity g !₂[r, t] = |r| := by
  rw [volumeDensity_plane (e := fun _ => 1) (f := fun _ => 0) (h := fun y => y 0 ^ 2)
    fun y u v => by rw [hg]; ring]
  simp [Real.sqrt_sq_eq_abs]

/-- The constant metric `2 dx² + 2 dx dy + 2 dy²` has the density `√3`: the mixed terms count. -/
theorem volumeDensity_mixed
    (hg : ∀ y u v, g y u v = 2 * (u 0 * v 0) + (u 0 * v 1 + u 1 * v 0) + 2 * (u 1 * v 1))
    (y : EuclideanSpace ℝ (Fin 2)) : volumeDensity g y = √3 := by
  rw [volumeDensity_plane (e := fun _ => 2) (f := fun _ => 1) (h := fun _ => 2)
    fun y u v => by rw [hg]; ring]
  norm_num

/-- The form `dx² - dy²`, which is no Riemannian metric, has the value `0`. -/
theorem volumeDensity_lorentz (hg : ∀ y u v, g y u v = u 0 * v 0 - u 1 * v 1)
    (y : EuclideanSpace ℝ (Fin 2)) : volumeDensity g y = 0 := by
  rw [volumeDensity_plane (e := fun _ => 1) (f := fun _ => 0) (h := fun _ => -1)
    fun y u v => by rw [hg]; ring]
  exact Real.sqrt_eq_zero_of_nonpos (by norm_num)

end Plane

section General

open _root_.Riemannian.LeviCivita (apply_eq_sum)

variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- A bilinear form in terms of its matrix in the standard basis. -/
theorem apply_eq_sum_matrix
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    B u v = ∑ j, (∑ i, u i * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * v j := by
  have h : ∀ x, B x v = ∑ j, v j * B x (EuclideanSpace.single j 1) := fun x =>
    apply_eq_sum B.flip v x
  simp_rw [h u, apply_eq_sum B u (EuclideanSpace.single _ 1), mul_comm]

/-- Multiplying the metric by `c ≥ 0` multiplies the density by `√(cⁿ)`. -/
theorem volumeDensity_const_smul {c : ℝ} (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin n)) :
    volumeDensity (fun z => c • g z) y = √(c ^ n) * volumeDensity g y := by
  have h : (Matrix.of fun i j : Fin n => (c • g y) (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = c • Matrix.of fun i j : Fin n =>
        g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext i j
    simp
  rw [volumeDensity, h, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
    volumeDensity]

/-- After a linear change of coordinates `A` the density is multiplied by `|det A|`. -/
theorem volumeDensity_comp_linear
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    volumeDensity (fun z => (g (A z)).bilinearComp A A) y =
      |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
        volumeDensity g (A y) := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A (EuclideanSpace.single j 1) i
  have hP : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      P.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    congr 1
  have h : (Matrix.of fun i j : Fin n => (g (A y)).bilinearComp A A
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      P.transpose * (Matrix.of fun i j : Fin n =>
        g (A y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P]
    exact apply_eq_sum_matrix (g (A y)) _ _
  rw [volumeDensity, h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, volumeDensity,
    mul_comm P.det, mul_assoc, ← sq, mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The density of a Riemannian metric is positive. -/
theorem volumeDensity_pos {y : EuclideanSpace ℝ (Fin n)} (hs : ∀ u v, g y u v = g y v u)
    (hp : ∀ u, u ≠ 0 → 0 < g y u u) : 0 < volumeDensity g y := by
  refine Real.sqrt_pos.2 (Matrix.PosDef.det_pos ?_)
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp [hs]
  · have := hp (WithLp.toLp 2 x) (by simpa using hx)
    rw [apply_eq_sum_matrix] at this
    rw [Matrix.dotProduct_mulVec]
    exact this

/-- Where some non-zero vector is orthogonal to all vectors, the density is `0`. -/
theorem volumeDensity_eq_zero {y u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (h : ∀ v, g y u v = 0) : volumeDensity g y = 0 := by
  rw [volumeDensity, Matrix.exists_vecMul_eq_zero_iff.1 ⟨u, ?_, ?_⟩, Real.sqrt_zero]
  · simpa using hu
  · funext j
    simpa [Matrix.vecMul, dotProduct, ← apply_eq_sum] using h (EuclideanSpace.single j 1)

end General

/-- The density in a chart of a metric on a manifold is the density of the coordinate expression of
the metric. -/
theorem chartVolumeDensity_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)) :
    Riemannian.chartVolumeDensity g e y = ENNReal.ofReal (volumeDensity
      (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) y) :=
  rfl

end Published3.Riemannian.VolumeDensitySanity

/-
Tests for the norm of the curvature tensor.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.WarpedExpCurvature
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.Witnesses

/-!
# Tests for the norm of the curvature tensor

* Flat metrics have norm `0`; a metric of constant curvature `κ` in dimension `n` has
  `|Rm|² = 2 n (n - 1) κ²`, so hyperbolic three-space has `|Rm|² = 12`.
* The product of the hyperbolic plane and a line has `|Rm|² = 4`; its Ricci tensor has norm
  squared `2`, so the two norms are told apart; as a smooth manifold it has `|Rm| = 2`.
* Multiplying the metric by `c` divides `|Rm|²` by `c²`, and the norm is the same in every chart.
* In an orthonormal frame `|Rm|²` is the sum of the squares of the `n⁴` components; in
  particular the number under the square root is never negative.
-/

namespace Riemannian.CurvatureNormSanity

open scoped Manifold ContDiff
open Bundle

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ}

section Coordinates

variable {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- A metric with constant coefficients has `|Rm| = 0`. -/
theorem const (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : curvatureNormSq (fun _ => B) y = 0 := by
  simp [curvatureNormSq, Constant.curvature_eq_zero]

/-- If the coordinate vectors are orthogonal for `g` at `y`, then `|Rm|²` is the sum over
`i, j, k` of `|R(e_i, e_j) e_k|² / (g_ii g_jj g_kk)`. -/
theorem of_orthogonal
    (ho : ∀ i a, i ≠ a → g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1) = 0)
    (h0 : ∀ i, g y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≠ 0) :
    curvatureNormSq g y = ∑ i, ∑ j, ∑ k,
      g y (curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1))
        (curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) /
        (g y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) *
          g y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) *
          g y (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) := by
  set d : Fin n → ℝ := fun i => g y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) with hd
  have hG : (Matrix.of fun i a : Fin n =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1))⁻¹ =
      Matrix.diagonal fun i => (d i)⁻¹ := by
    have : (Matrix.of fun i a : Fin n =>
        g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1)) = Matrix.diagonal d := by
      ext i a
      rcases eq_or_ne i a with rfl | h
      · simp [hd]
      · simp [Matrix.diagonal, h, ho i a h]
    rw [this]
    refine Matrix.inv_eq_right_inv ?_
    simp [Matrix.diagonal_mul_diagonal, hd, h0]
  simp only [curvatureNormSq, hG]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [hd, div_eq_mul_inv, mul_inv]
  ring

/-- Multiplying the metric by `c ≠ 0` divides `|Rm|²` by `c²`. -/
theorem const_smul {c : ℝ} (hc : c ≠ 0)
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (Matrix.of fun i a : Fin n =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1)).det) :
    curvatureNormSq (fun z => c • g z) y = (c ^ 2)⁻¹ * curvatureNormSq g y := by
  set G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i a => g y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1) with hG
  have h1 : (Matrix.of fun i a : Fin n =>
      (c • g y) (EuclideanSpace.single i 1) (EuclideanSpace.single a 1))⁻¹ = c⁻¹ • G⁻¹ := by
    rw [show (Matrix.of fun i a : Fin n =>
        (c • g y) (EuclideanSpace.single i 1) (EuclideanSpace.single a 1)) = c • G from rfl]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv G hdet]
  simp only [curvatureNormSq, LeviCivita.curvature_const_smul hc]
  rw [h1, ← hG]
  simp only [Matrix.smul_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_
  field_simp

/-- **The value in an orthonormal frame.** If the linear map `A` carries the standard basis to an
orthonormal basis of `g` at `y`, then `|Rm|²` is the sum of the squares of the components
`g(R(A e_i, A e_j) A e_k, A e_l)`. -/
theorem orthonormal_frame {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U) (hy : y ∈ U)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ u v, g y (A u) (A v) = inner ℝ u v) :
    curvatureNormSq g y = ∑ i, ∑ j, ∑ k, ∑ l,
      g y (curvature g y (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1))
        (A (EuclideanSpace.single k 1))) (A (EuclideanSpace.single l 1)) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearMap
  let g' := fun z => (g (L z)).bilinearComp L L
  have hg' : IsMetricOn g' (L ⁻¹' U) := by
    refine ⟨hg.isOpen.preimage L.continuous, ?_, fun z u v => hg.symm _ _ _, fun z hz u hu =>
      hg.pos _ hz _ fun h => hu (A.injective (h.trans (map_zero A).symm))⟩
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    exact ((hg.contDiffOn.comp L.contDiff.contDiffOn fun z hz => hz).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  obtain ⟨z, hz⟩ := A.surjective y
  have hz' : L z = y := hz
  have hzU : z ∈ L ⁻¹' U := by
    show L z ∈ U
    rw [hz']
    exact hy
  have hp : PullsBackNear g' g L z :=
    PullsBackNear.of_forall (fun w u v => by simp [g', L.fderiv]) z
  have hzy : L z ∈ U := hzU
  have h1 := curvatureNormSq_pullback hg' hg hzU hzy L.contDiff.contDiffAt hp
  have hR : ∀ u v w, A (curvature g' z u v w) = curvature g y (A u) (A v) (A w) := fun u v w => by
    have := fderiv_curvature hg' hg hzU hzy L.contDiff.contDiffAt hp u v w
    rw [L.fderiv, hz'] at this
    exact this
  rw [hz'] at h1
  have hg'z : ∀ u v, g' z u v = inner ℝ u v := fun u v => by
    show g (L z) (L u) (L v) = _
    rw [hz']
    exact hA u v
  rw [h1, of_orthogonal (fun i a h => by simp [hg'z, EuclideanSpace.inner_single_left, h.symm])
    (fun i => by simp [hg'z])]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [← hR, hA, hg'z, PiLp.inner_apply]
  simp [sq]

/-- The number under the square root is never negative. -/
theorem nonneg {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U) (hy : y ∈ U) :
    0 ≤ curvatureNormSq g y := by
  obtain ⟨P, F, -, hF, hPF⟩ := Coord.exists_frame hg hy
  have hFP : F * P = 1 := mul_eq_one_comm.1 <| Matrix.ext fun i j => by
    simp [Matrix.mul_apply, Matrix.one_apply, hPF]
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) P)
  have hinv : ∀ u i, ∑ l, F i l * T u l = u i := fun u i => by
    show F.mulVec (P.mulVec u.ofLp) i = _
    rw [Matrix.mulVec_mulVec, hFP, Matrix.one_mulVec]
  have hT : Function.Injective T := fun u v h => by
    ext i
    rw [← hinv u i, ← hinv v i, h]
  let A := (LinearEquiv.ofBijective T
    ⟨hT, LinearMap.surjective_of_injective hT⟩).toContinuousLinearEquiv
  have hA : ∀ u v, g y (A u) (A v) = inner ℝ u v := fun u v => by
    have hq : ∀ w, g y (T w) (T w) = inner ℝ w w := fun w => by
      rw [Coord.apply_self_eq_sum_sq hF, PiLp.inner_apply]
      simp [hinv, sq]
    have h2 := hq (u + v)
    simp only [map_add, add_apply, inner_add_left, inner_add_right, hq u, hq v,
      hg.symm y (T v) (T u), real_inner_comm u v] at h2
    show g y (T u) (T v) = _
    linarith
  rw [orthonormal_frame hg hy A hA]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => sq_nonneg _

end Coordinates

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The norm may be computed in any chart of the atlas. -/
theorem any_chart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) :
    curvatureNorm g x = Real.sqrt (curvatureNormSq (chartMetric g.inner e) (e x)) :=
  curvatureNorm_eq_sqrt g he hx

/-- A metric of constant sectional curvature `κ` has `|Rm| = √(2 n (n - 1)) |κ|`. -/
theorem of_hasConstantCurvature {κ : ℝ} (hg : HasConstantCurvature g κ) (x : M) :
    curvatureNorm g x = Real.sqrt (2 * n * (n - 1)) * |κ| :=
  hg.curvatureNorm_eq x

end Manifold

section Examples

/-- Euclidean space has `|Rm| = 0`. -/
theorem euclidean (x : EuclideanSpace ℝ (Fin n)) :
    curvatureNorm (flatMetric (EuclideanSpace ℝ (Fin n))) x = 0 := by
  have hc : chartMetric (M := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin n))).inner (OpenPartialHomeomorph.refl _) =
      fun _ => innerSL ℝ := funext fun y => Pinched.chartMetric_refl (fun _ => innerSL ℝ) y
  rw [curvatureNorm, chartAt_self_eq, hc, const, Real.sqrt_zero]

/-- In the identity chart of three-space the coordinate expression of `hyperbolicMetric` is
`dr² + e^{2r} (dμ² + dλ²)`. -/
theorem chartMetric_hyperbolicMetric :
    chartMetric (M := EuclideanSpace ℝ (Fin 3)) hyperbolicMetric.inner
      (OpenPartialHomeomorph.refl _) = warpedMetric Real.exp Real.exp :=
  funext fun z => Pinched.chartMetric_refl (warpedMetric Real.exp Real.exp) z

/-- Hyperbolic three-space has constant curvature `-1`. -/
theorem hasConstantCurvature_hyperbolicMetric : HasConstantCurvature hyperbolicMetric (-1) := by
  intro e he y _ u v huv
  rw [chartedSpaceSelf_atlas] at he
  subst he
  rw [chartMetric_hyperbolicMetric]
  exact Warped.sectionalCurvature_exp y huv

/-- Hyperbolic three-space has `|Rm| = √12` at every point. -/
theorem hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    curvatureNorm hyperbolicMetric x = Real.sqrt 12 := by
  rw [of_hasConstantCurvature hasConstantCurvature_hyperbolicMetric x]
  norm_num

/-- Hyperbolic three-space scaled by `4`, of curvature `-1/4`, has `|Rm| = √12 / 4`. -/
theorem hyperbolic_scaled (x : EuclideanSpace ℝ (Fin 3)) :
    curvatureNorm (scaleMetric hyperbolicMetric 4) x = Real.sqrt 12 / 4 := by
  rw [of_hasConstantCurvature (κ := -1 / 4) (hasConstantCurvature_hyperbolicMetric.scaleMetric
    (by norm_num)) x]
  norm_num
  ring

/-- The product of the hyperbolic plane and a line has `|Rm|² = 4`: the four components
`±R₀₁₀₁`, `±R₁₀₀₁` in an orthonormal frame are `±1` and all others vanish. -/
theorem product (y : EuclideanSpace ℝ (Fin 3)) :
    curvatureNormSq (warpedMetric Real.exp fun _ => 1) y = 4 := by
  have he : (Real.exp (y 0)) ≠ 0 := Real.exp_ne_zero _
  have hR : ∀ u v w : EuclideanSpace ℝ (Fin 3),
      curvature (warpedMetric Real.exp fun _ => 1) y u v w =
        (u 0 * v 1 - u 1 * v 0) •
          (w 0 • EuclideanSpace.single 1 1 -
            (Real.exp (y 0) ^ 2 * w 1) • EuclideanSpace.single 0 (1 : ℝ)) := by
    intro u v w
    have key := fun t => Warped.curvature_apply (f := Real.exp) (h := fun _ => 1) (y := y)
      Real.contDiff_exp.contDiffAt contDiffAt_const he one_ne_zero u v w t
    ext i
    have := key (EuclideanSpace.single i 1)
    fin_cases i <;>
      simp [warpedMetric_apply, Real.deriv_exp] at this ⊢
    all_goals first
      | linarith
      | (field_simp at this; linarith)
  rw [of_orthogonal (fun i a h => by fin_cases i <;> fin_cases a <;>
      first | exact absurd rfl h | simp [warpedMetric_apply])
    (fun i => by fin_cases i <;> simp [warpedMetric_apply])]
  simp [Fin.sum_univ_three, hR, warpedMetric_apply]
  field_simp
  ring

/-- As a Riemannian manifold the product of the hyperbolic plane and a line has `|Rm| = 2` at
every point, while the second and third directions are scaled differently. -/
theorem hyperbolicPlaneLine (x : EuclideanSpace ℝ (Fin 3)) :
    curvatureNorm hyperbolicPlaneLineMetric x = 2 := by
  have hc : chartMetric (M := EuclideanSpace ℝ (Fin 3)) hyperbolicPlaneLineMetric.inner
      (OpenPartialHomeomorph.refl _) = warpedMetric Real.exp fun _ => 1 :=
    funext fun z => Pinched.chartMetric_refl (warpedMetric Real.exp fun _ => 1) z
  simp only [curvatureNorm, chartAt_self_eq, hc, OpenPartialHomeomorph.refl_apply, id_eq, product]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

end Examples

end Riemannian.CurvatureNormSanity

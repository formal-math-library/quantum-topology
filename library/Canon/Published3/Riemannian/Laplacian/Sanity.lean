/-
Tests for the Laplacian of a function.
-/
import Canon.Published3.Riemannian.Hessian.Sanity
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.VolumeDensity.Sanity
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-!
# Tests for the Laplacian

* It is the contraction of the Hessian with the inverse metric `inverseMetric`, and the divergence
  of the gradient: the trace of the covariant derivative of the vector field dual to the
  differential. On Euclidean space it is Mathlib's Laplacian.
* For `dr² + f(r)² dμ² + h(r)² dλ²` and a function `F` of `r` it is `F'' + (f'/f + h'/h) F'`. So
  half the square of the distance from a line has Laplacian `2`, and in hyperbolic space the
  function `eʳ` has Laplacian `3 eʳ`, while `e⁻²ʳ` is harmonic and `r` is not.
* It is additive, with the product rule `Δ(fh) = f Δh + h Δf + 2 ⟨df, dh⟩`, and `Δ_{cg} = c⁻¹ Δ_g`.
* It does not depend on the coordinates.
-/

namespace Published3.Riemannian.LaplacianSanity

open Matrix
open scoped Topology
open _root_.Riemannian (warpedMetric warpedMetric_apply IsMetricOn PullsBackNear E3)

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {y : E}

/-- The covariant derivative of the gradient `X` of a function `f` is the Hessian of `f` with its
second index raised: `⟨∇_v X, w⟩ = ∇²f (v, w)`. -/
theorem inner_covariant_gradient (hs : ∀ z u v, g z u v = g z v u) (hg : DifferentiableAt ℝ g y)
    (hy : (g y).IsInvertible) (hf : ContDiffAt ℝ 2 f y) (v w : E) :
    g y (fderiv ℝ (fun z => (g z).inverse (fderiv ℝ f z)) y v
        + _root_.Riemannian.christoffel g y v ((g y).inverse (fderiv ℝ f y))) w =
      hessian g f y v w := by
  have hev : ∀ᶠ z in 𝓝 y, (g z).IsInvertible := by
    obtain ⟨L, hL⟩ := hy
    have := hg.continuousAt.eventually (hL ▸ L.nhds)
    exact this.mono fun z ⟨L', hL'⟩ => ⟨L', hL'⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hi : DifferentiableAt ℝ (fun z => (g z).inverse) y := by
    obtain ⟨L, hL⟩ := hy
    have h1 : DifferentiableAt ℝ ContinuousLinearMap.inverse (g y) :=
      hL ▸ (contDiffAt_map_inverse (n := 1) L).differentiableAt (by norm_num)
    exact DifferentiableAt.comp (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) (G := (E →L[ℝ] ℝ) →L[ℝ] E)
      (f := g) y h1 hg
  have hX : DifferentiableAt ℝ (fun z => (g z).inverse (fderiv ℝ f z)) y := hi.clm_apply hdf
  have heq : (fun z => g z ((g z).inverse (fderiv ℝ f z))) =ᶠ[𝓝 y] fderiv ℝ f :=
    hev.mono fun z hz => hz.self_apply_inverse _
  have h1 := (hg.hasFDerivAt.clm_apply hX.hasFDerivAt).congr_of_eventuallyEq heq.symm
  have h2 := congrArg (fun L => L v w) h1.fderiv
  have h3 := _root_.Riemannian.LeviCivita.christoffel_compatible hs hy v
    ((g y).inverse (fderiv ℝ f y)) w
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h2
  rw [h3, hy.self_apply_inverse] at h2
  rw [hessian, h2, map_add, _root_.add_apply]
  ring

end Gradient

section General

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {f h : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}

/-- The Laplacian is the contraction `∑ g^{ij} ∇_i∇_j f` with the inverse metric. -/
theorem laplacian_eq_sum_inverseMetric :
    laplacian g f y = ∑ i, ∑ j, inverseMetric g y i j *
      hessian g f y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- The Laplacian is the divergence of the gradient: `X` is the gradient of `f`, the vector field
with `⟨X, w⟩ = df(w)`, and the sum is the trace of its covariant derivative
`v ↦ ∂_v X + Γ(v, X)`. -/
theorem laplacian_eq_div_grad (hs : ∀ z u v, g z u v = g z v u) (hg : DifferentiableAt ℝ g y)
    (hy : (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0)
    (hf : ContDiffAt ℝ 2 f y) {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ z, X z = (g z).inverse (fderiv ℝ f z)) :
    laplacian g f y =
      ∑ i, (fderiv ℝ X y (EuclideanSpace.single i 1)
        + _root_.Riemannian.christoffel g y (EuclideanSpace.single i 1) (X y)) i := by
  obtain rfl : X = fun z => (g z).inverse (fderiv ℝ f z) := funext hX
  have hy' := _root_.Riemannian.LeviCivita.isInvertible_of_det_ne_zero _ hy
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := _root_.Riemannian.LeviCivita.inverse_apply_eq_sum _ hy (g y
    (fderiv ℝ (fun z => (g z).inverse (fderiv ℝ f z)) y (EuclideanSpace.single i 1)
      + _root_.Riemannian.christoffel g y (EuclideanSpace.single i 1)
        ((g y).inverse (fderiv ℝ f y)))) i
  rw [hy'.inverse_apply_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_covariant_gradient hs hg hy' hf, mul_comm]
  congr 1
  have hsymm : (Matrix.of fun i j : Fin n =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).IsSymm := by
    ext i j
    exact hs _ _ _
  exact congrFun (congrFun hsymm.inv j) i

/-- The Laplacian is additive. -/
theorem laplacian_add (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    laplacian g (fun z => f z + h z) y = laplacian g f y + laplacian g h y := by
  have d1 : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 2 f y →
      ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z := fun hf =>
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have d2 : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffAt ℝ 2 f y →
      DifferentiableAt ℝ (fderiv ℝ f) y := fun hf =>
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => f z + h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ h z :=
    ((d1 hf).and (d1 hh)).mono fun z hz => fderiv_fun_add hz.1 hz.2
  simp only [laplacian, hessian, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h1.fderiv_eq, h1.self_of_nhds, fderiv_fun_add (d2 hf) (d2 hh)]
  simp only [_root_.add_apply]
  ring

/-- Where the coordinate fields are orthogonal, the Laplacian is the sum of the second covariant
derivatives `∇_i∇_i f` divided by `g_ii`. -/
theorem laplacian_of_diagonal {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    (hg : ∀ i j, g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      if i = j then d i else 0) :
    laplacian g f y = ∑ i, hessian g f y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) / d i := by
  have h : (Matrix.of fun i j => g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ =
      diagonal fun i => (d i)⁻¹ := by
    have h1 : (Matrix.of fun i j =>
        g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = diagonal d := by
      ext i j
      simp [hg, diagonal_apply]
    rw [h1]
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  simp only [laplacian, h, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]

/-- For the metric of Euclidean space the Laplacian is that of Mathlib. -/
theorem laplacian_euclidean (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun _ => innerSL ℝ) f y = Laplacian.laplacian f y := by
  have h1 : ∀ i j : Fin n, innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := fun i j => by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [laplacian_of_diagonal (d := fun _ => 1) (fun _ => one_ne_zero) h1,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessian_const_metric, div_one, iteratedFDeriv_two_apply]
  simp

/-- On the line with the metric `4 dx²` the function `x²` has the Laplacian `1/2`. -/
theorem laplacian_line (y : EuclideanSpace ℝ (Fin 1)) :
    laplacian (fun _ => (4 : ℝ) • innerSL ℝ) (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) y =
      1 / 2 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) = fun z => (2 * z 0) • p := by
    funext z
    have h : fderiv ℝ (fun x => p x ^ 2) z = (2 * p z) • p := by
      simpa using ((p.hasFDerivAt (x := z)).pow 2).fderiv
    exact h
  have h2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => (2 * z 0) • p) y =
      ((2 : ℝ) • p).smulRight p :=
    (((p.hasFDerivAt (x := y)).const_mul 2).smul_const p).fderiv
  have h3 : ∀ i j : Fin 1, (4 : ℝ) * innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) = if i = j then 4 else 0 := fun i j => by
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [laplacian_of_diagonal (d := fun _ => 4) (fun _ => by norm_num) h3, Fin.sum_univ_one,
    hessian_const_metric, h1, h2]
  simp [p]
  norm_num

/-- Multiplying the metric by a constant `c ≠ 0` divides the Laplacian by `c`. -/
theorem laplacian_const_smul {c : ℝ} (hc : c ≠ 0) :
    laplacian (fun z => c • g z) f y = c⁻¹ * laplacian g f y := by
  have h1 : (Matrix.of fun i j : Fin n => (c • g y) (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)))⁻¹ = c⁻¹ • (Matrix.of fun i j : Fin n =>
        g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ := by
    have h2 : (Matrix.of fun i j : Fin n => (c • g y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))) = c • Matrix.of fun i j : Fin n =>
          g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext i j
      simp
    rw [h2]
    set G := Matrix.of fun i j : Fin n =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    by_cases hd : IsUnit G.det
    · exact inv_smul' _ (Units.mk0 c hc) hd
    · rw [nonsing_inv_apply_not_isUnit _ hd, nonsing_inv_apply_not_isUnit, smul_zero]
      simpa [det_smul, hc] using hd
  simp only [laplacian, h1, hessian, _root_.Riemannian.LeviCivita.christoffel_const_smul hc]
  simp [Finset.mul_sum, mul_assoc]

/-- The product rule `Δ(fh) = f Δh + h Δf + 2 ∑ g^{ij} ∂_i f ∂_j h`. -/
theorem laplacian_mul (hg : ∀ z u v, g z u v = g z v u) (hf : ContDiffAt ℝ 2 f y)
    (hh : ContDiffAt ℝ 2 h y) :
    laplacian g (fun z => f z * h z) y = f y * laplacian g h y + h y * laplacian g f y +
      2 * ∑ i, ∑ j, (Matrix.of fun i j =>
          g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ i j *
        (fderiv ℝ f y (EuclideanSpace.single i 1) * fderiv ℝ h y (EuclideanSpace.single j 1)) := by
  set G := Matrix.of fun i j : Fin n =>
    g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hG
  have hs : ∀ i j, G⁻¹ i j = G⁻¹ j i := fun i j => by
    have h1 : Gᵀ = G := by
      ext i j
      exact hg y _ _
    rw [← transpose_apply G⁻¹, transpose_nonsing_inv, h1]
  have h1 : ∑ i, ∑ j, G⁻¹ i j * (fderiv ℝ h y (EuclideanSpace.single i 1) *
      fderiv ℝ f y (EuclideanSpace.single j 1)) = ∑ i, ∑ j, G⁻¹ i j *
        (fderiv ℝ f y (EuclideanSpace.single i 1) *
          fderiv ℝ h y (EuclideanSpace.single j 1)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs, mul_comm (fderiv ℝ h y _)]
  rw [two_mul]
  nth_rewrite 1 [← h1]
  simp only [laplacian, ← hG, hessian_mul hf hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The Laplacian does not depend on the coordinates: if `τ` pulls the metric `m'` back to `m`, then
`Δ(f ∘ τ) = Δf ∘ τ`. -/
theorem laplacian_comp {m m' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin n))}
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hm : IsMetricOn m U)
    (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 2 τ y)
    (hp : PullsBackNear m m' τ y) (hf : ContDiffAt ℝ 2 f (τ y)) :
    laplacian m (fun z => f (τ z)) y = laplacian m' f (τ y) := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    fderiv ℝ τ y (EuclideanSpace.single j 1) i
  have hP : IsUnit P.det := by
    have h1 : LinearMap.det (fderiv ℝ τ y).toLinearMap = P.det := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
      congr 1
    rw [← h1]
    exact LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ τ y).toLinearMap
      ⟨_root_.Riemannian.injective_fderiv_of_pullsBack hm hy hp,
        _root_.Riemannian.surjective_fderiv_of_pullsBack hm hy hp⟩)
  have hB : ∀ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      (Matrix.of fun i j => B (fderiv ℝ τ y (EuclideanSpace.single i 1))
        (fderiv ℝ τ y (EuclideanSpace.single j 1))) =
      Pᵀ * (Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
        P := by
    intro B
    ext i j
    simp only [mul_apply, transpose_apply, of_apply, P]
    exact VolumeDensitySanity.apply_eq_sum_matrix B _ _
  have hl : ∀ (q : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (k : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)), laplacian q k z =
        ((Matrix.of fun i j =>
          q z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ *
          (Matrix.of fun i j =>
            hessian q k z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))ᵀ).trace :=
    fun q k z => by simp [laplacian, Matrix.trace, mul_apply]
  have hG : (Matrix.of fun i j => m y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      Pᵀ * (Matrix.of fun i j =>
        m' (τ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * P := by
    rw [← hB]
    ext i j
    exact hp.self_of_nhds _ _
  have hH : (Matrix.of fun i j => hessian m (fun z => f (τ z)) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) = Pᵀ * (Matrix.of fun i j =>
        hessian m' f (τ y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) * P := by
    have h1 := hB (fderiv ℝ (fderiv ℝ f) (τ y) - (ContinuousLinearMap.compL ℝ _ _ ℝ
      (fderiv ℝ f (τ y))).comp (_root_.Riemannian.christoffelCLM m' (τ y)))
    refine Eq.trans ?_ h1
    ext i j
    exact hessian_comp hm hm' hy hy' hτ hp hf _ _
  have hPt : IsUnit Pᵀ.det := by rwa [det_transpose]
  rw [hl, hl, hG, hH, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hPt,
    ← Matrix.mul_assoc _ _ P, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hP, Matrix.one_mul]

end General

section Warped

/-- The Laplacian of a function `F` of `r` for the metric `dr² + f(r)² dμ² + h(r)² dλ²` is
`F'' + (f'/f + h'/h) F'`. -/
theorem laplacian_warped {f h F : ℝ → ℝ} {y : E3} (hf : DifferentiableAt ℝ f (y 0))
    (hh : DifferentiableAt ℝ h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    (hF : ContDiffAt ℝ 2 F (y 0)) :
    laplacian (warpedMetric f h) (fun z => F (z 0)) y = deriv (deriv F) (y 0) +
      (deriv f (y 0) / f (y 0) + deriv h (y 0) / h (y 0)) * deriv F (y 0) := by
  rw [laplacian_of_diagonal (d := ![1, f (y 0) ^ 2, h (y 0) ^ 2])]
  · simp only [hessian_warped hf hh hf0 hh0 hF, Fin.sum_univ_three]
    simp
    field_simp
    ring
  · intro i
    fin_cases i <;> simp [hf0, hh0]
  · intro i j
    rw [warpedMetric_apply]
    fin_cases i <;> fin_cases j <;> simp

/-- Half the square of the distance from the axis, in cylindrical coordinates `dr² + r² dμ² + dλ²`
of flat space, has the Laplacian `2`. -/
theorem laplacian_cylindrical {y : E3} (hy : y 0 ≠ 0) :
    laplacian (warpedMetric (fun r => r) fun _ => 1) (fun z => z 0 ^ 2 / 2) y = 2 := by
  have hF : deriv (fun r : ℝ => r ^ 2 / 2) = fun r => r := by
    funext r
    simp
  rw [laplacian_warped (f := fun r => r) (h := fun _ => 1) (F := fun r => r ^ 2 / 2)
    differentiableAt_id (differentiableAt_const _) hy one_ne_zero (by fun_prop), hF]
  simp [hy]
  norm_num

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `eʳ` has the Laplacian `3 eʳ`. -/
theorem laplacian_hyperbolic (y : E3) :
    laplacian (warpedMetric Real.exp Real.exp) (fun z => Real.exp (z 0)) y =
      3 * Real.exp (y 0) := by
  rw [laplacian_warped Real.differentiableAt_exp Real.differentiableAt_exp (Real.exp_ne_zero _)
    (Real.exp_ne_zero _) Real.contDiff_exp.contDiffAt]
  simp
  ring

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `e⁻²ʳ` is harmonic. -/
theorem laplacian_hyperbolic_harmonic (y : E3) :
    laplacian (warpedMetric Real.exp Real.exp) (fun z => Real.exp (-2 * z 0)) y = 0 := by
  have h : deriv (fun r : ℝ => Real.exp (-2 * r)) = fun r => -2 * Real.exp (-2 * r) := by
    funext r
    simp [mul_comm]
  rw [laplacian_warped (F := fun r => Real.exp (-2 * r)) Real.differentiableAt_exp
    Real.differentiableAt_exp (Real.exp_ne_zero _) (Real.exp_ne_zero _) (by fun_prop), h,
    deriv_const_mul_field', h]
  simp
  ring

/-- In hyperbolic space the function `r` is not harmonic: its Laplacian is `2`. -/
theorem laplacian_hyperbolic_coord (y : E3) :
    laplacian (warpedMetric Real.exp Real.exp) (fun z => z 0) y = 2 := by
  rw [laplacian_warped (F := fun r => r) Real.differentiableAt_exp Real.differentiableAt_exp
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) contDiffAt_id]
  simp
  norm_num

end Warped

end Published3.Riemannian.LaplacianSanity

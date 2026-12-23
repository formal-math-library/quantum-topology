import Canon.Geometry.Hyperbolic.RegularSimplex
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron
import Canon.Lemmas.Links3.Hyperbolic.PosDefFinTwo
import Canon.Published2.HermitianModel
import Canon.Published3.Hyperbolic.FutureCone.Sanity
import Canon.Published3.Hyperbolic.RayPoint

/-!
# Tests for the points of hyperbolic space on the rays of the future cone

* The central projection: a computed value; the projection of `X` is the only point of the
  hyperboloid on the ray of `X`, and it fixes the points of the hyperboloid.
* The point of the upper half-space: computed values; it is constant on rays and tells different
  rays apart; every point of the upper half-space is reached; it is an isometry from the
  hyperboloid; it is the composite of the projections to the ball, to the hemisphere and to the
  half-space; in dimension three it is the point of a positive definite Hermitian matrix.
-/

namespace Published3.Hyperbolic

open Hyperboloid

variable {n : ℕ}

/-! ### The central projection -/

/-- The central projection of `(3, 1, 2, 0)` is `(3/2, 1/2, 1, 0)`. -/
theorem centralProjection_example (X : futureCone 3) (hX : (X : Fin 4 → ℝ) = ![3, 1, 2, 0]) :
    (centralProjection X : Fin 4 → ℝ) = ![3 / 2, 1 / 2, 1, 0] := by
  have h : lorentzForm 3 ![3, 1, 2, 0] = -(2 ^ 2) := by
    rw [lorentzForm_eq]
    simp [Fin.sum_univ_succ]
    norm_num
  change (√(-lorentzForm 3 X))⁻¹ • (X : Fin 4 → ℝ) = _
  rw [hX, h, neg_neg, Real.sqrt_sq two_pos.le]
  ext i
  fin_cases i <;> simp; norm_num

/-- The central projection of a vector is a positive multiple of it. -/
theorem exists_centralProjection_eq_smul (X : futureCone n) :
    ∃ c : ℝ, 0 < c ∧ (centralProjection X : Fin (n + 1) → ℝ) = c • (X : Fin (n + 1) → ℝ) :=
  ⟨_, inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 X.2.1)), rfl⟩

/-- The central projection of a vector is the only point of the hyperboloid on its ray. -/
theorem centralProjection_unique (X : futureCone n) {c : ℝ} (hc : 0 < c)
    (h : c • (X : Fin (n + 1) → ℝ) ∈ sheet n) :
    (centralProjection X : Fin (n + 1) → ℝ) = c • (X : Fin (n + 1) → ℝ) := by
  have h1 := h.1
  rw [QuadraticMap.map_smul, smul_eq_mul] at h1
  have h2 : -lorentzForm n X = c⁻¹ ^ 2 := by
    field_simp
    linarith
  change (√(-lorentzForm n X))⁻¹ • (X : Fin (n + 1) → ℝ) = _
  rw [h2, Real.sqrt_sq (inv_pos.2 hc).le, inv_inv]

/-- The central projection fixes the points of the hyperboloid. -/
theorem centralProjection_of_mem_sheet (X : futureCone n) (h : (X : Fin (n + 1) → ℝ) ∈ sheet n) :
    (centralProjection X : Fin (n + 1) → ℝ) = X := by
  have := centralProjection_unique X one_pos (by rwa [one_smul])
  rwa [one_smul] at this

/-! ### The point of the upper half-space -/

/-- The horizontal coordinates of the point of a ray. -/
theorem rayPoint_castSucc (X : futureCone (n + 1)) (i : Fin n) :
    (rayPoint X).coe i.castSucc = (X : Fin (n + 2) → ℝ) i.castSucc.succ /
      ((X : Fin (n + 2) → ℝ) 0 - (X : Fin (n + 2) → ℝ) (Fin.last (n + 1))) := by
  simp [rayPoint, div_eq_inv_mul]

/-- The height of the point of a ray. -/
theorem rayPoint_last (X : futureCone (n + 1)) :
    (rayPoint X).coe (Fin.last n) = √(-lorentzForm (n + 1) X) /
      ((X : Fin (n + 2) → ℝ) 0 - (X : Fin (n + 2) → ℝ) (Fin.last (n + 1))) := by
  simp [rayPoint, div_eq_inv_mul]

/-- The ray of `(3, 1, 2, 0)` gives the point `(1/3, 2/3, 2/3)` of the upper half-space. -/
theorem rayPoint_example (X : futureCone 3) (hX : (X : Fin 4 → ℝ) = ![3, 1, 2, 0]) :
    (rayPoint X).coe = !₂[1 / 3, 2 / 3, 2 / 3] := by
  have h : lorentzForm 3 ![3, 1, 2, 0] = -(2 ^ 2) := by
    rw [lorentzForm_eq]
    simp [Fin.sum_univ_succ]
    norm_num
  ext i
  fin_cases i
  · exact (rayPoint_castSucc _ 0).trans (by simp [hX, Fin.last])
  · exact (rayPoint_castSucc _ 1).trans (by simp [hX, Fin.last])
  · refine (rayPoint_last _).trans ?_
    rw [hX, h, neg_neg, Real.sqrt_sq two_pos.le]
    simp [Fin.last]

/-- The points `(cosh s, 0, …, 0, sinh s)` of the hyperboloid go to the points at height `eˢ` of the
vertical line over the origin. -/
theorem rayPoint_cosh_sinh (s : ℝ) (X : futureCone 3)
    (hX : (X : Fin 4 → ℝ) = ![Real.cosh s, 0, 0, Real.sinh s]) :
    (rayPoint X).coe = !₂[0, 0, Real.exp s] := by
  have h : lorentzForm 3 ![Real.cosh s, 0, 0, Real.sinh s] = -1 := by
    rw [lorentzForm_eq]
    simp [Fin.sum_univ_succ]
    linarith [Real.cosh_sq s]
  have h1 : Real.cosh s - Real.sinh s = (Real.exp s)⁻¹ := by
    rw [Real.cosh_sub_sinh, Real.exp_neg]
  ext i
  fin_cases i
  · exact (rayPoint_castSucc _ 0).trans (by simp [hX])
  · exact (rayPoint_castSucc _ 1).trans (by simp [hX])
  · refine (rayPoint_last _).trans ?_
    rw [hX, h]
    simp [Fin.last, h1]

/-- Vectors of one ray give the same point. -/
theorem rayPoint_smul (X : futureCone (n + 1)) {c : ℝ} (hc : 0 < c) :
    rayPoint ⟨c • (X : Fin (n + 2) → ℝ), smul_mem_futureCone X.2 hc⟩ = rayPoint X := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [rayPoint_last, rayPoint_last]
    simp only [QuadraticMap.map_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_neg]
    rw [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le, mul_div_mul_left _ _ hc.ne']
  | cast i =>
    rw [rayPoint_castSucc, rayPoint_castSucc]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rw [mul_div_mul_left _ _ hc.ne']

/-- The product of two points of the hyperboloid in terms of their points `p` and `q` of the upper
half-space: it is `-(1 + |p - q|² / (2 s t))`, where `s` and `t` are the heights of `p` and `q`. -/
theorem minkowskiForm_eq_rayPoint (X Y : futureCone (n + 1)) (hX : (X : Fin (n + 2) → ℝ) ∈ sheet (n + 1))
    (hY : (Y : Fin (n + 2) → ℝ) ∈ sheet (n + 1)) :
    minkowskiForm (X : Fin (n + 2) → ℝ) Y =
      -(1 + ‖(rayPoint X).coe - (rayPoint Y).coe‖ ^ 2 /
        (2 * ((rayPoint X).coe (Fin.last n) * (rayPoint Y).coe (Fin.last n)))) := by
  have ha : 0 < (X : Fin (n + 2) → ℝ) 0 - (X : Fin (n + 2) → ℝ) (Fin.last (n + 1)) := by
    have := lt_of_mem_futureCone X.2 (Fin.last n)
    rw [Fin.succ_last] at this
    linarith
  have hb : 0 < (Y : Fin (n + 2) → ℝ) 0 - (Y : Fin (n + 2) → ℝ) (Fin.last (n + 1)) := by
    have := lt_of_mem_futureCone Y.2 (Fin.last n)
    rw [Fin.succ_last] at this
    linarith
  have h1 := hX.1
  have h2 := hY.1
  rw [lorentzForm_eq, Fin.sum_univ_castSucc, Fin.succ_last] at h1 h2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, rayPoint_last, rayPoint_castSucc, Real.norm_eq_abs, sq_abs, hX.1, hY.1,
    neg_neg, Real.sqrt_one]
  rw [minkowskiForm, Fin.sum_univ_castSucc, Fin.succ_last]
  obtain ⟨X, hX'⟩ := X
  obtain ⟨Y, hY'⟩ := Y
  simp only at *
  generalize X (Fin.last (n + 1)) = u at *
  generalize Y (Fin.last (n + 1)) = v at *
  generalize X 0 = x at *
  generalize Y 0 = y at *
  have hs : ∑ i : Fin n, (X i.castSucc.succ / (x - u) - Y i.castSucc.succ / (y - v)) ^ 2 =
      (∑ i : Fin n, X i.castSucc.succ ^ 2) / (x - u) ^ 2 +
        (∑ i : Fin n, Y i.castSucc.succ ^ 2) / (y - v) ^ 2 -
        2 * (∑ i : Fin n, X i.castSucc.succ * Y i.castSucc.succ) / ((x - u) * (y - v)) := by
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  rw [hs]
  generalize ∑ i : Fin n, X i.castSucc.succ ^ 2 = A at *
  generalize ∑ i : Fin n, Y i.castSucc.succ ^ 2 = B at *
  generalize ∑ i : Fin n, X i.castSucc.succ * Y i.castSucc.succ = C at *
  obtain rfl : A = x ^ 2 - u ^ 2 - 1 := by linarith
  obtain rfl : B = y ^ 2 - v ^ 2 - 1 := by linarith
  have ha' := ha.ne'
  have hb' := hb.ne'
  field_simp
  ring

/-- The map from the hyperboloid to the upper half-space is an isometry of hyperbolic 3-space. -/
theorem hyperbolicDist_rayPoint (X Y : futureCone 3) (hX : (X : Fin 4 → ℝ) ∈ sheet 3)
    (hY : (Y : Fin 4 → ℝ) ∈ sheet 3) :
    UpperHalfSpace.hyperbolicDist (rayPoint X) (rayPoint Y) =
      Hyperboloid.hyperbolicDist (X : Fin 4 → ℝ) Y := by
  have hp : 0 < (rayPoint X).coe 2 := (rayPoint X).last_pos
  have hq : 0 < (rayPoint Y).coe 2 := (rayPoint Y).last_pos
  rw [Hyperboloid.hyperbolicDist, minkowskiForm_eq_rayPoint X Y hX hY, neg_neg,
    UpperHalfSpace.hyperbolicDist]
  set u := ‖(rayPoint X).coe - (rayPoint Y).coe‖ /
    (2 * √((rayPoint X).coe 2 * (rayPoint Y).coe 2)) with hu
  have hu0 : 0 ≤ u := by positivity
  have h : 1 + ‖(rayPoint X).coe - (rayPoint Y).coe‖ ^ 2 /
      (2 * ((rayPoint X).coe 2 * (rayPoint Y).coe 2)) = Real.cosh (2 * Real.arsinh u) := by
    rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, hu, div_pow, mul_pow,
      Real.sq_sqrt (mul_pos hp hq).le]
    have := hp.ne'
    have := hq.ne'
    field_simp
    ring
  exact (Real.arcosh_cosh (mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.2 hu0))).symm.trans
    (congrArg Real.arcosh h.symm)

/-- Vectors that give the same point of the upper half-space lie on one ray. -/
theorem exists_eq_smul_of_rayPoint_eq {X Y : futureCone (n + 1)} (h : rayPoint X = rayPoint Y) :
    ∃ c : ℝ, 0 < c ∧ (X : Fin (n + 2) → ℝ) = c • (Y : Fin (n + 2) → ℝ) := by
  have ha := lt_of_mem_futureCone X.2 (Fin.last n)
  have hb := lt_of_mem_futureCone Y.2 (Fin.last n)
  have hc : ∀ i : Fin n, _ := fun i => (rayPoint_castSucc X i).symm.trans
    ((congrArg (fun p : UpperHalfSpace n => p.coe i.castSucc) h).trans (rayPoint_castSucc Y i))
  have hl := (rayPoint_last X).symm.trans
    ((congrArg (fun p : UpperHalfSpace n => p.coe (Fin.last n)) h).trans (rayPoint_last Y))
  have hX := Real.sq_sqrt (neg_pos.2 X.2.1).le
  have hY := Real.sq_sqrt (neg_pos.2 Y.2.1).le
  obtain ⟨X, hX'⟩ := X
  obtain ⟨Y, hY'⟩ := Y
  simp only [Fin.succ_last] at *
  generalize √(-lorentzForm (n + 1) X) = r at *
  generalize √(-lorentzForm (n + 1) Y) = s at *
  rw [lorentzForm_eq, Fin.sum_univ_castSucc, Fin.succ_last] at hX hY
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℝ, 0 < c ∧ X 0 - X (Fin.last (n + 1)) =
      c * (Y 0 - Y (Fin.last (n + 1))) :=
    ⟨_, div_pos (sub_pos.2 ha) (sub_pos.2 hb), (div_mul_cancel₀ _ (sub_pos.2 hb).ne').symm⟩
  have hb0 := (sub_pos.2 hb).ne'
  rw [hc1] at hl
  have hc2 : ∀ i : Fin n, X i.castSucc.succ = c * Y i.castSucc.succ := fun i => by
    have := hc i
    rw [hc1] at this
    field_simp at this
    exact this
  have hsum : ∑ i : Fin n, X i.castSucc.succ ^ 2 = c ^ 2 * ∑ i : Fin n, Y i.castSucc.succ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc2 i, mul_pow]
  obtain rfl : r = c * s := by
    field_simp at hl
    exact hl
  rw [hsum] at hX
  have hadd : X 0 + X (Fin.last (n + 1)) = c * (Y 0 + Y (Fin.last (n + 1))) := by
    refine mul_left_cancel₀ (mul_pos hc0 (sub_pos.2 hb)).ne' ?_
    rw [← hc1]
    linear_combination c ^ 2 * hY - hX - c * (Y 0 + Y (Fin.last (n + 1))) * hc1
  refine ⟨c, hc0, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  induction i using Fin.cases with
  | zero => linarith
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last]; linarith
    | cast i => exact hc2 i

/-- Every point of the upper half-space is the point of a ray: `p = (x, y, t)` is the point of the
ray of its vector `toMinkowski p` of the hyperboloid. -/
theorem rayPoint_toMinkowski (p : UpperHalfSpace) :
    ∃ h : UpperHalfSpace.toMinkowski p ∈ futureCone 3,
      rayPoint ⟨UpperHalfSpace.toMinkowski p, h⟩ = p := by
  have ht : 0 < p.coe 2 := p.last_pos
  have ht' := ht.ne'
  have hQ : lorentzForm 3 (UpperHalfSpace.toMinkowski p) = -1 := by
    rw [lorentzForm_eq]
    simp [UpperHalfSpace.toMinkowski, Fin.sum_univ_succ]
    field_simp
    ring
  refine ⟨⟨by rw [hQ]; exact neg_one_lt_zero, ?_⟩, ?_⟩
  · simp only [UpperHalfSpace.toMinkowski, Matrix.cons_val_zero]
    positivity
  · have hD : (UpperHalfSpace.toMinkowski p) 0 - (UpperHalfSpace.toMinkowski p) 3 = (p.coe 2)⁻¹ := by
      simp only [UpperHalfSpace.toMinkowski, Matrix.cons_val_zero, Matrix.cons_val]
      field_simp
      ring
    ext i
    fin_cases i
    · refine (rayPoint_castSucc _ 0).trans ?_
      change (UpperHalfSpace.toMinkowski p) 1 / ((UpperHalfSpace.toMinkowski p) 0 -
        (UpperHalfSpace.toMinkowski p) 3) = _
      rw [hD]
      simp [UpperHalfSpace.toMinkowski, ht']
    · refine (rayPoint_castSucc _ 1).trans ?_
      change (UpperHalfSpace.toMinkowski p) 2 / ((UpperHalfSpace.toMinkowski p) 0 -
        (UpperHalfSpace.toMinkowski p) 3) = _
      rw [hD]
      simp [UpperHalfSpace.toMinkowski, ht']
    · refine (rayPoint_last _).trans ?_
      change √(-lorentzForm 3 (UpperHalfSpace.toMinkowski p)) / ((UpperHalfSpace.toMinkowski p) 0 -
        (UpperHalfSpace.toMinkowski p) 3) = _
      rw [hD, hQ]
      simp

/-- The point of a ray is found by the projections between the models: the vector `X` goes to the
point `u = (X₁ / X₀, …, Xₙ₊₁ / X₀)` of the unit ball, then to the point `(u, √(1 - |u|²))` of the
upper hemisphere, then by the stereographic projection from `(0, …, 0, 1, 0)` to the half-space. -/
theorem rayPoint_eq_stereographic (X : futureCone (n + 1)) (u : Fin (n + 1) → ℝ)
    (hu : ∀ i, u i = (X : Fin (n + 2) → ℝ) i.succ / (X : Fin (n + 2) → ℝ) 0) :
    (∀ i : Fin n, (rayPoint X).coe i.castSucc = u i.castSucc / (1 - u (Fin.last n))) ∧
      (rayPoint X).coe (Fin.last n) = √(1 - ∑ i, u i ^ 2) / (1 - u (Fin.last n)) := by
  have h0 := X.2.2
  have h0' := h0.ne'
  have hd : 1 - u (Fin.last n) = ((X : Fin (n + 2) → ℝ) 0 - (X : Fin (n + 2) → ℝ) (Fin.last (n + 1))) /
      (X : Fin (n + 2) → ℝ) 0 := by
    rw [hu, Fin.succ_last, sub_div, div_self h0']
  refine ⟨fun i => ?_, ?_⟩
  · rw [rayPoint_castSucc, hd, hu, div_div_div_cancel_right₀ h0']
  · have h1 : 1 - ∑ i, u i ^ 2 = -lorentzForm (n + 1) X / (X : Fin (n + 2) → ℝ) 0 ^ 2 := by
      simp only [hu, div_pow]
      rw [← Finset.sum_div, lorentzForm_eq]
      field_simp
      ring
    rw [rayPoint_last, hd, h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h0.le,
      div_div_div_cancel_right₀ h0']

open scoped ComplexOrder in
/-- In dimension three the point of the ray of `X` is that of the positive definite Hermitian matrix
`(X₀ + X₃, X₁ + i X₂; X₁ - i X₂, X₀ - X₃)`. -/
theorem ofHermitian_eq_rayPoint (X : futureCone 3) :
    ∃ h : (!![((X.1 0 + X.1 3 : ℝ) : ℂ), ⟨X.1 1, X.1 2⟩; (starRingEnd ℂ) ⟨X.1 1, X.1 2⟩,
        ((X.1 0 - X.1 3 : ℝ) : ℂ)] : Matrix _ _ ℂ).PosDef,
      (Published2.HermitianModel.ofHermitian _ h).z =
          ⟨(rayPoint X).coe 0, (rayPoint X).coe 1⟩ ∧
        (Published2.HermitianModel.ofHermitian _ h).t = (rayPoint X).coe 2 := by
  have h3 : 0 < X.1 0 - X.1 3 := sub_pos.2 (lt_of_mem_futureCone X.2 2)
  have hq : -lorentzForm 3 X.1 =
      (X.1 0 + X.1 3) * (X.1 0 - X.1 3) - Complex.normSq ⟨X.1 1, X.1 2⟩ := by
    rw [lorentzForm_eq, Fin.sum_univ_three, Complex.normSq_mk]
    change -(X.1 1 ^ 2 + X.1 2 ^ 2 + X.1 3 ^ 2 - X.1 0 ^ 2) = _
    ring
  refine ⟨HermitianPoint.posDef_of_pos h3 ?_, ?_, ?_⟩
  · have := X.2.1
    linarith
  · change (⟨X.1 1, X.1 2⟩ : ℂ) / ((X.1 0 - X.1 3 : ℝ) : ℂ) =
      ⟨(X.1 0 - X.1 3)⁻¹ * X.1 1, (X.1 0 - X.1 3)⁻¹ * X.1 2⟩
    rw [div_eq_inv_mul, ← Complex.ofReal_inv]
    exact Complex.ext (Complex.re_ofReal_mul _ _) (Complex.im_ofReal_mul _ _)
  · change √(Complex.re (Matrix.det _)) / (X.1 0 - X.1 3) = (X.1 0 - X.1 3)⁻¹ * √(-lorentzForm 3 X.1)
    rw [hq, Matrix.det_fin_two_of, Complex.mul_conj, div_eq_inv_mul]
    norm_cast

end Published3.Hyperbolic

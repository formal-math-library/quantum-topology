import Canon.Lemmas.Links2.Fuchsian.Annulus
import Canon.Published2.DisplacementLength.Sanity
import Canon.Published2.Fuchsian.Uniformization
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for Fuchsian uniformisations and closed geodesics

* A group that uniformises a surface is isomorphic to the fundamental group of the surface.  For a
  compact surface the matrices of the non-trivial elements are hyperbolic.
* The axis of a hyperbolic matrix is a geodesic, which the matrix translates by the displacement
  length `|log (x / y)|`, for the eigenvalues `x` and `y`.
* Every class whose deck transformation is hyperbolic contains a closed geodesic, which is unique up
  to the starting point.  No closed geodesic is constant.
* The punctured disc is uniformised by the translations by integers, which are parabolic.
* The annulus is uniformised by the multiplications by the powers of `4`.  The circle under the
  imaginary axis is simple, and it is the closed geodesic of the multiplication by `4` alone; run
  through `n` times it is the closed geodesic of the multiplication by `4 ^ n`.
-/

namespace Published2.Fuchsian.UniformizationSanity

open scoped UpperHalfPlane MatrixGroups
open Links DisplacementLengthSanity

section Uniformization

variable {G S : Type*} [Group G] [TopologicalSpace S] {ρ : G →* SL(2, ℝ)} {p : ℍ → S}

/-- The group is isomorphic to the fundamental group of the surface. -/
theorem nonempty_mulEquiv (h : IsUniformization ρ p) (z : ℍ) :
    Nonempty (FundamentalGroup S (p z) ≃* G) :=
  ⟨((h.isQuotientCoveringMap.fundamentalGroupEquiv ⟨z, rfl⟩).trans
    (MulEquiv.inv' ρ.range).symm).trans (MonoidHom.ofInjective h.injective).symm⟩

/-- Two points over one point of the surface are moved to each other by the matrix of exactly one
element of the group. -/
theorem apply_eq_apply_iff (h : IsUniformization ρ p) {z w : ℍ} :
    p z = p w ↔ ∃! g, ρ g • w = z := by
  refine h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
  · rintro ⟨⟨_, g, rfl⟩, hg⟩
    have := h.isQuotientCoveringMap.isCancelSMul
    refine ⟨g, hg, fun g' hg' => h.injective (congrArg Subtype.val
      (IsCancelSMul.right_cancel (⟨_, g', rfl⟩ : ρ.range) ⟨_, g, rfl⟩ w (hg'.trans hg.symm)))⟩
  · rintro ⟨g, hg, -⟩
    exact ⟨⟨_, g, rfl⟩, hg⟩

/-- For a compact surface the matrices of the non-trivial elements are hyperbolic. -/
theorem isHyperbolic_of_compactSpace [CompactSpace S] (h : IsUniformization ρ p) {g : G}
    (hg : g ≠ 1) : (ρ g : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  have hq := h.isQuotientCoveringMap
  -- a deck transformation that moves a point of a small ball into the ball is trivial
  have hball (e : ℍ) : ∃ ε > 0, ∀ (B : ρ.range) (z : ℍ), dist z e < 2 * ε → dist (B • z) e < 2 * ε →
      B = 1 := by
    obtain ⟨U, hU, hdis⟩ := hq.disjoint e
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε / 2, half_pos hε, fun B z hz hz' => ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero] at hz hz'
    exact hdis B ⟨_, ⟨z, hb hz, rfl⟩, hb hz'⟩
  choose ε hε hball using hball
  -- the images of finitely many of these balls cover the surface
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun e => p '' Metric.ball e (ε e))
    (fun e => hq.isCoveringMap.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball) fun x _ => by
      obtain ⟨e, rfl⟩ := hq.surjective x
      exact Set.mem_iUnion.2 ⟨e, e, Metric.mem_ball_self (hε e), rfl⟩
  have hcov (z : ℍ) : ∃ e ∈ t, ∃ w, dist w e < ε e ∧ p w = p z := by
    simpa using ht (Set.mem_univ (p z))
  obtain ⟨e₀, -, hmin⟩ := t.exists_min_image ε ((hcov UpperHalfPlane.I).imp fun _ h => h.1)
  -- otherwise some point is moved by less than the radius of each of these balls
  by_contra hA
  have h0 : displacementLength (ρ g) = 0 := by
    refine displacementLength_eq_zero _ (not_lt.1 fun h2 => ?_)
    rw [Matrix.IsHyperbolic, Matrix.discr_fin_two, (ρ g).det_coe, ← sq_abs] at hA
    nlinarith
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (h0.trans_lt (hε e₀))
  obtain ⟨e, he, w, hw, hwz⟩ := hcov z
  obtain ⟨B, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hwz
  have h1 := hball e (B * ⟨ρ g, g, rfl⟩ * B⁻¹) (B • z) (hw.trans (lt_two_mul_self (hε e))) <| by
    have h2 : (B * ⟨ρ g, g, rfl⟩ * B⁻¹) • B • z = B • ρ g • z := by
      rw [mul_smul, inv_smul_smul, mul_smul]
      rfl
    have h3 : dist (B • ρ g • z) (B • z) < ε e := by
      refine ((dist_smul (B : SL(2, ℝ)) _ _).trans (dist_comm _ _)).trans_lt ?_
      exact hz.trans_le (hmin e he)
    rw [h2]
    linarith [dist_triangle (B • ρ g • z) (B • z) e]
  refine hg (h.injective ((congrArg Subtype.val (conj_eq_one_iff.1 h1)).trans (map_one ρ).symm))

end Uniformization

section Axis

variable {A : SL(2, ℝ)}

/-- The hyperbolic matrices are those with a positive displacement length. -/
theorem isHyperbolic_iff :
    (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic ↔ 0 < displacementLength A := by
  rw [displacementLength_pos_iff, Matrix.IsHyperbolic, Matrix.discr_fin_two, A.det_coe, sub_pos,
    ← sq_abs, show (4 * 1 : ℝ) = 2 ^ 2 by norm_num,
    pow_lt_pow_iff_left₀ zero_le_two (abs_nonneg _) two_ne_zero]

/-- The axis of a hyperbolic matrix consists of the points that are moved by the displacement
length. -/
theorem mem_axis_iff (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic) {z : ℍ} :
    z ∈ HyperbolicAxis.axis A ↔ dist z (A • z) = displacementLength A := by
  have htr := (displacementLength_pos_iff A).1 (isHyperbolic_iff.1 hA)
  have hz : z ∈ HyperbolicAxis.axis A ↔ offset A z = 0 := by
    rw [offset, div_eq_zero_iff,
      or_iff_left (mul_pos two_pos z.im_pos).ne', sq, sq]
    rfl
  have hle : ∀ w : ℍ, offset A z = 0 →
      dist z (A • z) ≤ dist w (A • w) := fun w h0 => by
    have h1 := cosh_half_dist_sq A z
    have h2 := cosh_half_dist_sq A w
    rw [h0] at h1
    have h3 : Real.cosh (dist z (A • z) / 2) ≤ Real.cosh (dist w (A • w) / 2) :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg (offset A w)])
        (Real.cosh_pos _).le
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h3
    linarith
  rw [hz]
  constructor
  · intro h0
    exact le_antisymm (le_ciInf fun w => hle w h0)
      (displacementLength_le A z)
  · intro h0
    obtain ⟨w, hw⟩ := exists_offset_eq_zero A htr
    have h1 := cosh_half_dist_sq A z
    have h2 := cosh_half_dist_sq A w
    have h3 : Real.cosh (dist z (A • z) / 2) ≤ Real.cosh (dist w (A • w) / 2) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), h0]
      have := displacementLength_le A w
      linarith
    have h4 := pow_le_pow_left₀ (Real.cosh_pos _).le h3 2
    rw [h1, h2, hw] at h4
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))

/-- A hyperbolic matrix is conjugate to a diagonal one. -/
theorem exists_conj_eq_diagonal
    (hA : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (P : SL(2, ℝ)) (a : ℝ) (ha : a ≠ 0), 1 < |a| ∧ A = P * diagonal a ha * P⁻¹ := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two, A.det_coe]
  rw [Matrix.trace_fin_two] at hA
  -- the matrix has an eigenvalue `a` with `|a| > 1`
  obtain ⟨a, ha1, ha⟩ : ∃ a : ℝ, 1 < |a| ∧ a ^ 2 - (A 0 0 + A 1 1) * a + 1 = 0 := by
    generalize A 0 0 + A 1 1 = s at hA
    have h4 : 0 < s ^ 2 - 4 := by
      rw [← sq_abs]
      nlinarith
    have hr := Real.sq_sqrt h4.le
    have hr0 := Real.sqrt_pos.2 h4
    rcases lt_abs.1 hA with hs | hs
    · refine ⟨(s + √(s ^ 2 - 4)) / 2, ?_, by linear_combination hr / 4⟩
      rw [abs_of_pos (by positivity)]
      linarith
    · refine ⟨(s - √(s ^ 2 - 4)) / 2, ?_, by linear_combination hr / 4⟩
      rw [abs_of_neg (by linarith)]
      linarith
  have ha0 : a ≠ 0 := fun h => by norm_num [h] at ha1
  have hane : a - a⁻¹ ≠ 0 := fun h => by
    have h1 := congrArg abs (sub_eq_zero.1 h)
    rw [abs_inv] at h1
    exact absurd (inv_lt_one_of_one_lt₀ ha1) (by linarith)
  -- eigenvectors for `a` and its inverse
  have hv (b : ℝ) (hb : b ^ 2 - (A 0 0 + A 1 1) * b + 1 = 0) :
      ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ A 0 0 * x + A 0 1 * y = b * x ∧
        A 1 0 * x + A 1 1 * y = b * y := by
    by_cases h : A 0 1 = 0 ∧ A 0 0 = b
    · by_cases h' : A 1 0 = 0 ∧ A 1 1 = b
      · exact ⟨1, 0, by simp, by rw [h.2]; ring, by rw [h'.1]; ring⟩
      · refine ⟨b - A 1 1, A 1 0, ?_, by rw [h.1, h.2]; ring, by ring⟩
        by_contra! hc
        exact h' ⟨hc.2, by linarith [hc.1]⟩
    · refine ⟨A 0 1, b - A 0 0, ?_, by ring, by linear_combination -hb - hdet⟩
      by_contra! hc
      exact h ⟨hc.1, by linarith [hc.2]⟩
  obtain ⟨x, y, hxy, h1, h2⟩ := hv a ha
  obtain ⟨z, w, hzw, h3, h4⟩ := hv a⁻¹ (by
    field_simp
    linear_combination ha)
  have hd : x * w - z * y ≠ 0 := fun hd => by
    have hxw : x * w = 0 := (mul_eq_zero.1 (by
      linear_combination -w * h1 + y * h3 + (A 0 0 - a⁻¹) * hd :
        (a - a⁻¹) * (x * w) = 0)).resolve_left hane
    have hzy : z * y = 0 := by linear_combination hxw - hd
    rcases mul_eq_zero.1 hxw with rfl | rfl
    · have hy := hxy.resolve_left fun h => h rfl
      obtain rfl := (mul_eq_zero.1 hzy).resolve_right hy
      have hw := hzw.resolve_left fun h => h rfl
      exact hane (sub_eq_zero.2 ((mul_right_cancel₀ hy (by linarith : a * y = A 1 1 * y)).trans
        (mul_right_cancel₀ hw (by linarith : A 1 1 * w = a⁻¹ * w))))
    · have hz := hzw.resolve_right fun h => h rfl
      obtain rfl := (mul_eq_zero.1 hzy).resolve_left hz
      have hx := hxy.resolve_right fun h => h rfl
      exact hane (sub_eq_zero.2 ((mul_right_cancel₀ hx (by linarith : a * x = A 0 0 * x)).trans
        (mul_right_cancel₀ hz (by linarith : A 0 0 * z = a⁻¹ * z))))
  let P : SL(2, ℝ) := ⟨!![x, z / (x * w - z * y); y, w / (x * w - z * y)], by
    rw [Matrix.det_fin_two_of]
    field_simp⟩
  refine ⟨P, a, ha0, ha1, eq_mul_inv_of_mul_eq (Subtype.ext ?_)⟩
  change (A : Matrix (Fin 2) (Fin 2) ℝ) * !![x, z / (x * w - z * y); y, w / (x * w - z * y)] =
    !![x, z / (x * w - z * y); y, w / (x * w - z * y)] * !![a, 0; 0, a⁻¹]
  rw [Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ), Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0 * x + A 0 1 * y = x * a + z / (x * w - z * y) * 0
    linear_combination h1
  · change A 0 0 * (z / (x * w - z * y)) + A 0 1 * (w / (x * w - z * y)) =
      x * 0 + z / (x * w - z * y) * a⁻¹
    linear_combination h3 / (x * w - z * y)
  · change A 1 0 * x + A 1 1 * y = y * a + w / (x * w - z * y) * 0
    linear_combination h2
  · change A 1 0 * (z / (x * w - z * y)) + A 1 1 * (w / (x * w - z * y)) =
      y * 0 + w / (x * w - z * y) * a⁻¹
    linear_combination h4 / (x * w - z * y)

/-- The axis of a hyperbolic matrix is a geodesic: it is parametrised by its length.  The matrix
translates it by the displacement length. -/
theorem exists_line (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic) :
    ∃ Γ : ℝ → ℍ, (∀ s t, dist (Γ s) (Γ t) = |s - t|) ∧
      (∀ t, A • Γ t = Γ (t + displacementLength A)) ∧ HyperbolicAxis.axis A = Set.range Γ := by
  obtain ⟨P, a, ha, ha1, hP⟩ :=
    exists_conj_eq_diagonal ((displacementLength_pos_iff A).1 (isHyperbolic_iff.1 hA))
  have hL : displacementLength A = 2 * Real.log |a| := by
    rw [hP, displacementLength_conj, displacementLength_diagonal, ← Real.log_abs,
      abs_of_pos (Real.log_pos ha1)]
  let J (t : ℝ) : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩
  have hJ (s t : ℝ) : dist (J s) (J t) = |s - t| := by
    refine (UpperHalfPlane.dist_of_re_eq (z := J s) (w := J t) rfl).trans ?_
    change |Real.log (Real.exp s) - Real.log (Real.exp t)| = _
    rw [Real.log_exp, Real.log_exp]
  have hD (t : ℝ) : diagonal a ha • J t = J (t + displacementLength A) := by
    refine UpperHalfPlane.ext ?_
    have hexp : Real.exp (displacementLength A) = a * a := by
      rw [hL, two_mul, Real.exp_add, Real.exp_log (abs_pos.2 ha), abs_mul_abs_self]
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((a : ℂ) * ⟨0, Real.exp t⟩ + ((0 : ℝ) : ℂ)) / (((0 : ℝ) : ℂ) * ⟨0, Real.exp t⟩ +
      ((a⁻¹ : ℝ) : ℂ)) = ⟨0, Real.exp (t + displacementLength A)⟩
    rw [Real.exp_add, hexp, Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_inv,
      div_inv_eq_mul]
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  have hdist (s t : ℝ) : dist (P • J s) (P • J t) = |s - t| := (dist_smul _ _ _).trans (hJ s t)
  have htrans (t : ℝ) : A • P • J t = P • J (t + displacementLength A) := by
    rw [← hD, smul_smul, smul_smul, hP, inv_mul_cancel_right]
  refine ⟨fun t => P • J t, hdist, htrans, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
  · have hDh : (diagonal a ha : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
      rwa [isHyperbolic_iff, ← displacementLength_conj _ P, ← hP, ← isHyperbolic_iff]
    have hw : P⁻¹ • z ∈ HyperbolicAxis.axis (diagonal a ha) := by
      rw [mem_axis_iff hDh, ← displacementLength_conj _ P, ← hP, ← (mem_axis_iff hA).1 hz,
        ← dist_smul P, smul_inv_smul, smul_smul, smul_smul, ← hP]
    have hre : (P⁻¹ • z).re = 0 := by
      have h : (0 : ℝ) * Complex.normSq (P⁻¹ • z : ℍ) + (a⁻¹ - a) * (P⁻¹ • z).re - 0 = 0 := hw
      rw [zero_mul, zero_add, sub_zero] at h
      refine (mul_eq_zero.1 h).resolve_left fun h0 => ?_
      have h1 := congrArg abs (sub_eq_zero.1 h0)
      rw [abs_inv] at h1
      exact absurd (inv_lt_one_of_one_lt₀ ha1) (by linarith)
    exact ⟨Real.log (P⁻¹ • z).im, (smul_eq_iff_eq_inv_smul P).2 (UpperHalfPlane.ext
      (Complex.ext hre.symm (Real.exp_log (P⁻¹ • z).im_pos)))⟩
  · rintro ⟨t, rfl⟩
    rw [mem_axis_iff hA, htrans, hdist, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (displacementLength_nonneg A)]

/-- **The displacement length by the eigenvalues** `x` and `y`: it is `|log (x / y)|`. -/
theorem displacementLength_eq_abs_log {x y : ℝ} (h : (A : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
    (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y)) :
    displacementLength A = |Real.log (x / y)| := by
  rw [Matrix.charpoly_fin_two, A.det_coe] at h
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at h0 h1
  have hxy : x * y = 1 := by linarith
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have htr : (A : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (diagonal x hx : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [Matrix.trace_fin_two (diagonal x hx : Matrix (Fin 2) (Fin 2) ℝ)]
    change _ = x + x⁻¹
    rw [← hy]
    linarith
  have hd : displacementLength A = displacementLength (diagonal x hx) := by
    rcases le_or_gt |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| 2 with h2 | h2
    · rw [displacementLength_eq_zero _ h2, displacementLength_eq_zero _ (htr ▸ h2)]
    · rw [displacementLength_eq_arcosh _ h2, displacementLength_eq_arcosh _ (htr ▸ h2), htr]
  rw [hd, displacementLength_diagonal, hy, div_inv_eq_mul, ← sq, Real.log_pow, abs_mul]
  simp

end Axis

section ClosedGeodesic

variable {G S : Type*} [Group G] [TopologicalSpace S] {ρ : G →* SL(2, ℝ)} {p : ℍ → S}

/-- **Every class whose deck transformation is hyperbolic contains a closed geodesic**, and it is
unique up to the starting point. -/
theorem exists_isClosedGeodesic_iff (h : IsUniformization ρ p) {g : G}
    (hg : (ρ g : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic) :
    ∃ c : Circle → S, ∀ c', IsClosedGeodesic h g c' ↔ ∃ z, c' = fun w => c (z * w) := by
  obtain ⟨Γ, hdist, htrans, haxis⟩ := exists_line hg
  have hL := isHyperbolic_iff.1 hg
  have hp (z : ℍ) : p (ρ g • z) = p z :=
    h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨_, g, rfl⟩, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = displacementLength (ρ g) := ⟨_, rfl⟩
  rw [← hLd] at hL htrans
  have hq : Function.Periodic (fun t => p (Γ (L * t))) 1 := fun t => by
    change p (Γ (L * (t + 1))) = _
    rw [mul_add, mul_one, ← htrans, hp]
  obtain ⟨c, hc⟩ : ∃ c : Circle → S, ∀ t, c (Circle.exp (2 * Real.pi * t)) = p (Γ (L * t)) := by
    refine ⟨fun w => p (Γ (L * ((w : ℂ).arg / (2 * Real.pi)))), fun t => ?_⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
    refine Eq.trans ?_ (hq.int_mul n t)
    change p (Γ (L * (_ / _))) = p (Γ (L * _))
    rw [hn, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', mul_div_assoc,
      div_self Real.two_pi_pos.ne']
  have hexp (z : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z :=
    ⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  refine ⟨c, fun c' => ⟨?_, ?_⟩⟩
  · rintro ⟨-, γ, hγ, hγd, hγt, hc'⟩
    rw [haxis] at hγ
    choose f hf using hγ
    have hfd (s t : ℝ) : |f s - f t| = L * |s - t| := by
      rw [← hdist, hf, hf, hγd, hLd]
    have hinj (s t : ℝ) (hst : Γ s = Γ t) : s = t := by
      rw [← sub_eq_zero, ← abs_eq_zero, ← hdist, hst, dist_self]
    have hf1 : f 1 = f 0 + L := hinj _ _ (by rw [hf, ← htrans, hf, ← hγt, zero_add])
    have hft (t : ℝ) : f t = L * (f 0 / L + t) := by
      have e0 := congrArg (· ^ 2) (hfd t 0)
      have e1 := congrArg (· ^ 2) (hfd t 1)
      simp only [sq_abs, mul_pow, hf1] at e0 e1
      rw [mul_add, mul_div_cancel₀ _ hL.ne']
      refine mul_left_cancel₀ hL.ne' ?_
      linear_combination (e0 - e1) / 2
    refine ⟨Circle.exp (2 * Real.pi * (f 0 / L)), funext fun w => ?_⟩
    obtain ⟨t, rfl⟩ := hexp w
    rw [hc', ← Circle.exp_add, ← mul_add, hc, ← hf, hft]
  · rintro ⟨z, rfl⟩
    obtain ⟨r, rfl⟩ := hexp z
    refine ⟨hg, fun t => Γ (L * (r + t)), fun t => haxis ▸ ⟨_, rfl⟩, fun s t => ?_, fun t => ?_,
      fun t => ?_⟩
    · rw [hdist, ← mul_sub, abs_mul, abs_of_pos hL, add_sub_add_left_eq_sub, ← hLd]
    · exact (congrArg Γ (by ring)).trans (htrans _).symm
    · change c (_ * _) = _
      rw [← Circle.exp_add, ← mul_add, hc]

/-- Conjugate elements have the same closed geodesics. -/
theorem isClosedGeodesic_conj (h : IsUniformization ρ p) {g : G} {c : Circle → S}
    (hc : IsClosedGeodesic h g c) (k : G) : IsClosedGeodesic h (k * g * k⁻¹) c := by
  obtain ⟨hA, γ, haxis, hdist, hper, hp⟩ := hc
  have hk : ρ (k * g * k⁻¹) = ρ k * ρ g * (ρ k)⁻¹ := by rw [map_mul, map_mul, map_inv]
  have hl : displacementLength (ρ (k * g * k⁻¹)) = displacementLength (ρ g) := by
    rw [hk, displacementLength_conj]
  have hA' : (ρ (k * g * k⁻¹) : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
    rwa [isHyperbolic_iff, hl, ← isHyperbolic_iff]
  have hper' (t : ℝ) : ρ (k * g * k⁻¹) • ρ k • γ t = ρ k • γ (t + 1) := by
    rw [hk, smul_smul, inv_mul_cancel_right, mul_smul, hper]
  refine ⟨hA', fun t => ρ k • γ t, fun t => ?_, fun s t => ?_, fun t => (hper' t).symm,
    fun t => (hp t).trans ?_⟩
  · rw [mem_axis_iff hA', hper', dist_smul, hl, hper, ← mem_axis_iff hA]
    exact haxis t
  · rw [dist_smul, hl]
    exact hdist s t
  · exact (h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨_, k, rfl⟩, rfl⟩).symm

/-- No closed geodesic is constant. -/
theorem not_isClosedGeodesic_const (h : IsUniformization ρ p) (g : G) (x : S) :
    ¬ IsClosedGeodesic h g fun _ => x := by
  rintro ⟨hA, γ, -, hdist, -, hp⟩
  have hl := isHyperbolic_iff.1 hA
  obtain ⟨U, hU, hdis⟩ := h.isQuotientCoveringMap.disjoint (γ 0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have ht : γ (ε / 2 / displacementLength (ρ g)) ∈ U := hball (by
    rw [Metric.mem_ball, hdist, sub_zero, abs_of_pos (by positivity), mul_div_cancel₀ _ hl.ne']
    exact half_lt_self hε)
  obtain ⟨B, hB⟩ := h.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    ((hp (ε / 2 / displacementLength (ρ g))).symm.trans (hp 0))
  have hB1 := hdis B ⟨_, ⟨γ 0, mem_of_mem_nhds hU, hB⟩, ht⟩
  have h0 := hdist (ε / 2 / displacementLength (ρ g)) 0
  rw [← show B • γ 0 = γ (ε / 2 / displacementLength (ρ g)) from hB, hB1, one_smul, dist_self,
    sub_zero, abs_of_pos (by positivity), mul_div_cancel₀ _ hl.ne'] at h0
  linarith

end ClosedGeodesic

section Puncture

/-- The matrices of the translations by integers. -/
def translation : Multiplicative ℤ →* SL(2, ℝ) where
  toFun n := ⟨!![1, n.toAdd; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' m n := Subtype.ext (by
    change _ = !![1, (m.toAdd : ℝ); 0, 1] * !![1, (n.toAdd : ℝ); 0, 1]
    simp [add_comm])

theorem coe_translation_smul (n : Multiplicative ℤ) (z : ℍ) :
    ((translation n • z : ℍ) : ℂ) = z + n.toAdd := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((1 : ℝ) : ℂ) * z + ((n.toAdd : ℝ) : ℂ)) / (((0 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ)) = _
  simp

/-- The quotient of the upper half-plane by the translations by integers is a disc with a puncture.
Its uniformisation has parabolic elements. -/
theorem isUniformization_puncturedDisc :
    IsUniformization translation
        (Quotient.mk _ : ℍ → Quotient (MulAction.orbitRel translation.range ℍ)) ∧
      ¬ (translation (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  refine ⟨⟨⟨isQuotientMap_quotient_mk', ⟨fun A => continuous_const_smul (A : SL(2, ℝ))⟩,
    Quotient.eq, fun e => ⟨{w : ℍ | |w.re - e.re| < 1 / 2}, ?_, ?_⟩⟩, fun m n h => ?_⟩, ?_⟩
  · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    simp
  · rintro ⟨_, n, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    have h1 : (translation n • w).re = w.re + n.toAdd := by
      rw [← UpperHalfPlane.coe_re, coe_translation_smul]
      simp
    have h2 : |(n.toAdd : ℝ)| < 1 := by
      have h3 := abs_sub (w.re + n.toAdd - e.re) (w.re - e.re)
      have h4 : |w.re + n.toAdd - e.re| < 1 / 2 := h1 ▸ hw'
      have h5 : |w.re - e.re| < 1 / 2 := hw
      rw [sub_sub_sub_cancel_right, add_sub_cancel_left] at h3
      linarith
    have h6 : n = 1 := Multiplicative.toAdd.injective (Int.abs_lt_one_iff.1 (by exact_mod_cast h2))
    exact Subtype.ext ((congrArg translation h6).trans (map_one translation))
  · have h1 := congrArg (fun A : SL(2, ℝ) => A 0 1) h
    exact Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) h1)
  · change ¬ 0 < (!![1, ((1 : ℤ) : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).discr
    norm_num [Matrix.discr_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]

end Puncture

section Annulus

/-- The annulus is uniformised by the multiplications by the powers of `4`. -/
theorem isUniformization_annulusProj : IsUniformization scaling annulusProj :=
  ⟨isQuotientCoveringMap_annulusProj, scaling_injective⟩

/-- The displacement length of the multiplication by `4 ^ n`. -/
theorem displacementLength_scaling (n : ℕ) :
    displacementLength (scaling (Multiplicative.ofAdd (n : ℤ))) = n * Real.log 4 := by
  have h : scaling (Multiplicative.ofAdd (n : ℤ)) =
      diagonal (2 ^ n) (by positivity) := Subtype.ext (by
    change !![(2 : ℝ) ^ (n : ℤ), 0; 0, 2 ^ (-(n : ℤ))] = !![2 ^ n, 0; 0, (2 ^ n)⁻¹]
    rw [zpow_neg, zpow_natCast])
  rw [h, displacementLength_diagonal, Real.log_pow,
    abs_of_nonneg (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The circle under the imaginary axis, run through `n` times, is the closed geodesic of the
multiplication by `4 ^ n`. -/
theorem isClosedGeodesic_annulusCurve_pow (n : ℕ) (hn : n ≠ 0) :
    IsClosedGeodesic isUniformization_annulusProj (Multiplicative.ofAdd (n : ℤ))
      fun z => annulusCurve (z ^ n) := by
  refine ⟨isHyperbolic_scaling _ fun h => hn (by simpa using h), fun t => axisPoint (n * t),
    fun t => ?_, fun s t => ?_, fun t => ?_, fun t => ?_⟩
  · change (0 : ℝ) * _ + _ * 0 - 0 = 0
    ring
  · refine (UpperHalfPlane.dist_of_re_eq (z := axisPoint (n * s)) (w := axisPoint (n * t))
      rfl).trans ?_
    rw [displacementLength_scaling]
    change |Real.log (4 ^ (n * s)) - Real.log (4 ^ (n * t))| = _
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), ← sub_mul, ← mul_sub, abs_mul,
      abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)), Nat.abs_cast]
    ring
  · rw [scaling_smul_axisPoint]
    push_cast
    ring_nf
  · change annulusCurve (Circle.exp _ ^ n) = _
    rw [← Circle.exp_nsmul, nsmul_eq_mul, ← annulusCurve_exp]
    ring_nf

/-- Run through once it is the closed geodesic of the multiplication by `4` and of no other one. -/
theorem isClosedGeodesic_annulusCurve_iff (h : IsUniformization scaling annulusProj) (k : ℤ) :
    IsClosedGeodesic h (Multiplicative.ofAdd k) annulusCurve ↔ k = 1 := by
  constructor
  · rintro ⟨-, γ, -, hdist, hper, hp⟩
    obtain ⟨n, hn⟩ := exists_eq_axisPoint
      (LipschitzWith.of_dist_le' fun s t => (hdist s t).le).continuous hp
    have h := hper 0
    rw [hn, hn, scaling_smul_axisPoint] at h
    have h1 := (Real.rpow_right_inj four_pos (by norm_num)).1 (congrArg UpperHalfPlane.im h)
    exact_mod_cast (by linarith : (k : ℝ) = 1)
  · rintro rfl
    simpa using isClosedGeodesic_annulusCurve_pow 1 one_ne_zero

/-- It is a simple closed geodesic. -/
theorem injective_annulusCurve : Function.Injective annulusCurve :=
  annulusCurve_injective

end Annulus

end Published2.Fuchsian.UniformizationSanity

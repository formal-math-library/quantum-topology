import Canon.Lemmas.Links2.Fuchsian.Annulus
import Canon.Published2.Earthquake.TwistCocycle
import Canon.Published2.HyperbolicAxis

/-!
# Tests for the infinitesimal twist along a family of geodesics

* The generator has trace zero and its square is `1/4`, so it generates a translation of speed one.
* For the imaginary axis: the generator, and the twist between two points on the two sides, on the
  same side and on the axis.
* The twist is a cocycle, it does not depend on the directions of the axes, and a Möbius
  transformation of everything conjugates it.
-/

namespace Published2.Earthquake.TwistCocycleSanity

open scoped UpperHalfPlane MatrixGroups
open Links

/-! ### The generator -/

theorem coe_inv_eq (A : SL(2, ℝ)) :
    ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem trace_generator (A : SL(2, ℝ)) : (generator A).trace = 0 := by
  rw [generator, Matrix.trace_smul, Matrix.trace_sub, coe_inv_eq, Matrix.trace_fin_two,
    Matrix.trace_fin_two_of, add_comm, sub_self, smul_zero]

/-- The square of the generator is `1/4`. -/
theorem generator_mul_self (A : SL(2, ℝ)) (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic) :
    generator A * generator A = (1 / 4 : ℝ) • 1 := by
  have h : ((A : Matrix (Fin 2) (Fin 2) ℝ) - (A⁻¹ : SL(2, ℝ))) *
      ((A : Matrix (Fin 2) (Fin 2) ℝ) - (A⁻¹ : SL(2, ℝ))) =
        (A : Matrix (Fin 2) (Fin 2) ℝ).discr • 1 := by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [coe_inv_eq, Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [generator, smul_mul_smul_comm, h, smul_smul]
  congr 1
  rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt hA.le]
  have : (A : Matrix (Fin 2) (Fin 2) ℝ).discr ≠ 0 := hA.ne'
  field_simp
  norm_num

/-- The generator of the translations upwards along the imaginary axis: the same for the
multiplication by `4` and for its powers. -/
theorem generator_scaling (n : ℕ) (hn : n ≠ 0) :
    generator (scaling (Multiplicative.ofAdd (n : ℤ))) = !![1 / 2, 0; 0, -1 / 2] := by
  let a : ℝ := 2 ^ n
  have ha : 1 < a := one_lt_pow₀ one_lt_two hn
  have h0 : 0 < a - a⁻¹ := sub_pos.2 ((inv_lt_one_of_one_lt₀ ha).trans ha)
  have hA : ((scaling (Multiplicative.ofAdd (n : ℤ)) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a, 0; 0, a⁻¹] := by
    change !![(2 : ℝ) ^ (n : ℤ), 0; 0, 2 ^ (-(n : ℤ))] = _
    rw [zpow_neg, zpow_natCast]
  have hd : (!![a, 0; 0, a⁻¹] : Matrix (Fin 2) (Fin 2) ℝ).discr = (a - a⁻¹) ^ 2 := by
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    ring
  have h2 : (2 * (a - a⁻¹))⁻¹ * (a - a⁻¹) = 1 / 2 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one, one_div]
  rw [generator, coe_inv_eq, hA, hd, Real.sqrt_sq h0.le]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h2
  · simp
  · simp
  · change (2 * (a - a⁻¹))⁻¹ * (a⁻¹ - a) = -1 / 2
    rw [← neg_sub a, mul_neg, h2, neg_div]

/-! ### The sides -/

/-- The side of the axis of `A` on which a point lies. -/
noncomputable def side (A : SL(2, ℝ)) (z : ℍ) : ℝ :=
  SignType.sign (A 1 0 * Complex.normSq z + (A 1 1 - A 0 0) * z.re - A 0 1)

theorem twistCocycle_eq {ι : Type*} (A : ι → SL(2, ℝ)) (z w : ℍ) :
    twistCocycle A z w = ∑ᶠ i, ((side (A i) z - side (A i) w) / 2) • generator (A i) :=
  rfl

/-- The points on neither side are those of the axis. -/
theorem side_eq_zero_iff (A : SL(2, ℝ)) (z : ℍ) : side A z = 0 ↔ z ∈ HyperbolicAxis.axis A := by
  have h : ∀ s : SignType, (s : ℝ) = 0 ↔ s = 0 := fun s => by cases s <;> simp
  exact (h _).trans sign_eq_zero_iff

/-! ### The cocycle -/

/-- The side of the imaginary axis is given by the real part. -/
theorem side_scaling (z : ℍ) :
    side (scaling (Multiplicative.ofAdd 1)) z = SignType.sign (-z.re) := by
  refine Eq.trans (congrArg (fun x : ℝ => (SignType.sign x : ℝ)) ?_) (b := (SignType.sign
    (3 / 2 * -z.re) : ℝ)) (by rw [sign_mul, sign_pos (by norm_num), one_mul])
  change 0 * _ + ((2 : ℝ) ^ (-1 : ℤ) - 2 ^ (1 : ℤ)) * z.re - 0 = _
  norm_num

/-- The twist between two points, one to the right and one to the left of the imaginary axis: for an
observer on the right of it the points beyond move downwards. -/
theorem twistCocycle_scaling {z w : ℍ} (hz : 0 < z.re) (hw : w.re < 0) :
    twistCocycle (fun _ : Unit => scaling (Multiplicative.ofAdd 1)) z w =
      !![-1 / 2, 0; 0, 1 / 2] := by
  rw [twistCocycle_eq, finsum_unique, side_scaling, side_scaling, sign_neg (neg_neg_of_pos hz),
    sign_pos (neg_pos_of_neg hw), show generator (scaling (Multiplicative.ofAdd 1)) = _ from
      generator_scaling 1 one_ne_zero]
  norm_num

/-- Two points on the same side are not twisted against each other. -/
theorem twistCocycle_scaling_same {z w : ℍ} (hz : 0 < z.re) (hw : 0 < w.re) :
    twistCocycle (fun _ : Unit => scaling (Multiplicative.ofAdd 1)) z w = 0 := by
  rw [twistCocycle_eq, finsum_unique, side_scaling, side_scaling, sign_neg (neg_neg_of_pos hz),
    sign_neg (neg_neg_of_pos hw), sub_self, zero_div, zero_smul]

section Family

variable {ι : Type*} [Finite ι] (A : ι → SL(2, ℝ)) (z w u : ℍ)

/-- The twist is a cocycle. -/
theorem twistCocycle_add : twistCocycle A z w + twistCocycle A w u = twistCocycle A z u := by
  rw [twistCocycle_eq, twistCocycle_eq, twistCocycle_eq,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun i => ?_
  rw [← add_smul]
  ring_nf

omit [Finite ι] in
/-- The axes have no preferred direction. -/
theorem twistCocycle_inv : twistCocycle (fun i => (A i)⁻¹) z w = twistCocycle A z w := by
  have hs : ∀ (B : SL(2, ℝ)) (z : ℍ), side B⁻¹ z = -side B z := fun B z => by
    have h : ∀ x : ℝ, ((SignType.sign (-x) : SignType) : ℝ) = -(SignType.sign x : SignType) :=
      fun x => by rw [Left.sign_neg, SignType.coe_neg]
    refine Eq.trans ?_ (h _)
    rw [side, coe_inv_eq]
    congr 2
    simp
    ring
  have hg : ∀ B : SL(2, ℝ), generator B⁻¹ = -generator B := fun B => by
    have hd : ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).discr =
        (B : Matrix (Fin 2) (Fin 2) ℝ).discr := by
      rw [Matrix.discr_fin_two, Matrix.discr_fin_two, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, coe_inv_eq, Matrix.trace_fin_two_of, Matrix.trace_fin_two,
        add_comm]
    rw [generator, generator, hd, inv_inv, ← smul_neg, neg_sub]
  refine finsum_congr fun i => ?_
  change ((side (A i)⁻¹ z - side (A i)⁻¹ w) / 2) • generator (A i)⁻¹ = _
  rw [hs, hs, hg, smul_neg, ← neg_smul]
  congr 1
  change _ = (side (A i) z - side (A i) w) / 2
  ring

omit [Finite ι] in
/-- A Möbius transformation moves the sides along. -/
theorem side_conj (A B : SL(2, ℝ)) (z : ℍ) : side (B * A * B⁻¹) (B • z) = side A z := by
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hD : 0 < Complex.normSq (B 1 0 * z + B 1 1) := by
    refine Complex.normSq_pos.2 fun h => ?_
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp [z.im_pos.ne'] at h1 h2
    simp [h1] at h2
    simp [h1, h2] at hdet
  have h : ∀ x : ℝ, ((SignType.sign (x / Complex.normSq (B 1 0 * z + B 1 1)) : SignType) : ℝ) =
      (SignType.sign x : SignType) := fun x => by
    rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hD), mul_one]
  refine Eq.trans ?_ (h _)
  rw [side]
  congr 2
  have hw : ((B • z : ℍ) : ℂ) = (B 0 0 * z + B 0 1) / (B 1 0 * z + B 1 1) :=
    UpperHalfPlane.coe_specialLinearGroup_apply B z
  have hre : (B • z : ℍ).re = (((B 0 0 * z + B 0 1) / (B 1 0 * z + B 1 1) : ℂ)).re := by
    rw [← hw]
    rfl
  rw [eq_div_iff hD.ne', hre, hw, map_div₀, Complex.div_re, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, coe_inv_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  simp [Complex.normSq_apply] at hD ⊢
  rw [mul_comm (B 1 0), mul_comm (B 1 0)] at hD
  rw [mul_sub, mul_div_cancel₀ _ hD.ne']
  linear_combination ((B 0 0 * B 1 1 - B 0 1 * B 1 0 + 1) * (A 1 0 * (z.re * z.re + z.im * z.im) +
    (A 1 1 - A 0 0) * z.re - A 0 1)) * hdet

/-- A Möbius transformation conjugates the twist. -/
theorem twistCocycle_conj (B : SL(2, ℝ)) :
    twistCocycle (fun i => B * A i * B⁻¹) (B • z) (B • w) =
      (B : Matrix (Fin 2) (Fin 2) ℝ) * twistCocycle A z w * (B⁻¹ : SL(2, ℝ)) := by
  have hg : ∀ A : SL(2, ℝ), generator (B * A * B⁻¹) =
      (B : Matrix (Fin 2) (Fin 2) ℝ) * generator A * (B⁻¹ : SL(2, ℝ)) := fun A => by
    have hd : ((B * A * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).discr =
        (A : Matrix (Fin 2) (Fin 2) ℝ).discr := by
      rw [Matrix.discr_fin_two, Matrix.discr_fin_two, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    have hinv : (B * A * B⁻¹)⁻¹ = B * A⁻¹ * B⁻¹ := by group
    rw [generator, generator, hd, hinv, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
  cases nonempty_fintype ι
  rw [twistCocycle_eq, twistCocycle_eq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [side_conj, side_conj, hg, Matrix.mul_smul, Matrix.smul_mul]

end Family

end Published2.Earthquake.TwistCocycleSanity

import Canon.Published3.Seifert.HopfMap
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for the Hopf map

The Hopf map takes the unit sphere of `ℂ²` onto the unit sphere of `ℝ³`, its value at `(u, v)` has
the stereographic coordinate `u / v`, and two points of the three-sphere have the same image
exactly when they lie on one orbit of the diagonal action of the circle.
-/

noncomputable section

namespace Published3

namespace HopfMapSanity

open ComplexConjugate Metric

variable (z w : EuclideanSpace ℂ (Fin 2))

/-- The first two coordinates, as a complex number. -/
theorem first_two : (⟨hopfMap z 0, hopfMap z 1⟩ : ℂ) = 2 * (z 0 * conj (z 1)) := by
  apply Complex.ext <;> simp [hopfMap]

theorem third : hopfMap z 2 = ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 := by
  simp [hopfMap]

/-- The length of the image is the square of the length. -/
theorem norm_hopfMap : ‖hopfMap z‖ = ‖z‖ ^ 2 := by
  have h0 : hopfMap z 0 ^ 2 + hopfMap z 1 ^ 2 = (2 * (‖z 0‖ * ‖z 1‖)) ^ 2 := by
    have h := congrArg (fun x : ℂ => ‖x‖ ^ 2) (first_two z)
    simp only [Complex.sq_norm, Complex.normSq_mk] at h
    rw [pow_two, pow_two, h, ← Complex.sq_norm]
    simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, third]
  ring

/-- The Hopf map takes the unit sphere of `ℂ²` to the unit sphere of `ℝ³`. -/
theorem mem_sphere (hz : z ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfMap z ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  rw [norm_hopfMap, hz, one_pow]

theorem sq_add_sq (hz : ‖z‖ = 1) : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq z
  rw [hz, Fin.sum_univ_two] at h
  linarith

/-- The stereographic coordinate of the image of `(u, v)`, from the north pole, is `u / v`. -/
theorem stereographic (hz : ‖z‖ = 1) (hv : z 1 ≠ 0) :
    (⟨hopfMap z 0, hopfMap z 1⟩ : ℂ) / (1 - hopfMap z 2 : ℝ) = z 0 / z 1 := by
  have h1 : (1 - hopfMap z 2 : ℝ) = 2 * ‖z 1‖ ^ 2 := by
    rw [third, ← sq_add_sq z hz]
    ring
  have h2 : ((‖z 1‖ ^ 2 : ℝ) : ℂ) = z 1 * conj (z 1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : conj (z 1) ≠ 0 := (map_ne_zero _).2 hv
  rw [first_two, h1, Complex.ofReal_mul, h2, Complex.ofReal_ofNat,
    mul_div_mul_left _ _ two_ne_zero, mul_div_mul_right _ _ h3]

/-- The points of the three-sphere over the north pole are those with `v = 0`. -/
theorem eq_north_iff (hz : ‖z‖ = 1) : hopfMap z = !₂[0, 0, 1] ↔ z 1 = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x 2) h
    have h3 := sq_add_sq z hz
    simp only [third] at h2
    have h4 : ‖z 1‖ ^ 2 = 0 := by
      simp at h2
      linarith
    simpa using h4
  · intro h
    have h3 := sq_add_sq z hz
    rw [h, norm_zero] at h3
    ext i
    fin_cases i
    · simp [hopfMap, h]
    · simp [hopfMap, h]
    · change hopfMap z 2 = 1
      rw [third, h, norm_zero]
      linarith

/-- The diagonal action of the circle does not change the image. -/
theorem hopfMap_circle_smul (c : Circle) : hopfMap ((c : ℂ) • z) = hopfMap z := by
  have h : (c : ℂ) * z 0 * conj ((c : ℂ) * z 1) = z 0 * conj (z 1) := by
    have hc : (c : ℂ) * conj (c : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [map_mul]
    linear_combination z 0 * conj (z 1) * hc
  simp only [hopfMap, PiLp.smul_apply, smul_eq_mul, h, norm_mul, Circle.norm_coe, one_mul]

/-- The fibres of the Hopf map on the three-sphere are the orbits of the circle. -/
theorem eq_iff (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    hopfMap z = hopfMap w ↔ ∃ c : Circle, w = (c : ℂ) • z := by
  constructor
  · intro h
    have hz2 := sq_add_sq z hz
    have hw2 := sq_add_sq w hw
    have h2 : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2 := by
      rw [← third, ← third, h]
    have h0 : ‖z 0‖ = ‖w 0‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      linarith
    have h1 : ‖z 1‖ = ‖w 1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      linarith
    have h01 : z 0 * conj (z 1) = w 0 * conj (w 1) := by
      have h3 := first_two z
      rw [h, first_two w] at h3
      exact (mul_left_cancel₀ two_ne_zero h3).symm
    by_cases hz1 : z 1 = 0
    · have hw1 : w 1 = 0 := by
        rw [← norm_eq_zero, ← h1, hz1, norm_zero]
      have hz0 : z 0 ≠ 0 := by
        intro h4
        rw [h4, hz1, norm_zero] at hz2
        norm_num at hz2
      refine ⟨⟨w 0 / z 0, ?_⟩, ?_⟩
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [norm_div, ← h0, div_self (norm_ne_zero_iff.2 hz0)]
      · ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ hz0]
        · simp [hz1, hw1]
    · have hw1 : w 1 ≠ 0 := by
        rw [← norm_ne_zero_iff, ← h1]
        exact norm_ne_zero_iff.2 hz1
      refine ⟨⟨w 1 / z 1, ?_⟩, ?_⟩
      · refine mem_sphere_zero_iff_norm.2 ?_
        rw [norm_div, h1, div_self (norm_ne_zero_iff.2 hw1)]
      · ext i
        fin_cases i
        · have h5 : conj (w 1) * w 1 = conj (z 1) * z 1 := by
            rw [mul_comm, Complex.mul_conj, mul_comm, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1]
          have h6 : conj (w 1) ≠ 0 := (map_ne_zero _).2 hw1
          have h7 : w 0 * z 1 = w 1 * z 0 := by
            apply mul_right_cancel₀ h6
            linear_combination -z 1 * h01 - z 0 * h5
          simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hz1]
          exact h7
        · simp [div_mul_cancel₀ _ hz1]
  · rintro ⟨c, rfl⟩
    exact (hopfMap_circle_smul z c).symm

/-- The Hopf map takes the three-sphere onto the two-sphere. -/
theorem surjOn : Set.SurjOn hopfMap (sphere 0 1) (sphere 0 1) := by
  intro p hp
  rw [mem_sphere_zero_iff_norm] at hp
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq p
    rw [hp, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  by_cases h : p 2 = 1
  · refine ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq], ?_⟩
    have h0 : p 0 = 0 := by
      rw [h] at hp2
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by
      rw [h] at hp2
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    ext i
    fin_cases i <;> simp [hopfMap, h, h0, h1]
  · have hlt : 0 < 1 - p 2 := by
      have h2 : p 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      exact sub_pos.2 (lt_of_le_of_ne h2 h)
    set s := Real.sqrt ((1 - p 2) / 2) with hs
    have hs2 : s ^ 2 = (1 - p 2) / 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hu : ‖(⟨p 0, p 1⟩ : ℂ) / (2 * s)‖ ^ 2 = (1 + p 2) / 2 := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_mk, norm_mul, Complex.norm_real,
        mul_pow, Real.norm_eq_abs, sq_abs, hs2, Complex.norm_ofNat]
      rw [div_eq_iff (by positivity)]
      nlinarith
    have hv : ‖(s : ℂ)‖ ^ 2 = (1 - p 2) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs2]
    refine ⟨!₂[(⟨p 0, p 1⟩ : ℂ) / (2 * s), (s : ℂ)], ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(⟨p 0, p 1⟩ : ℂ) / (2 * s)‖ ^ 2 + ‖(s : ℂ)‖ ^ 2 = 1 ^ 2
      rw [hu, hv]
      ring
    · have hc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
      have h01 : (⟨p 0, p 1⟩ : ℂ) / (2 * s) * conj (s : ℂ) = (⟨p 0, p 1⟩ : ℂ) / 2 := by
        rw [Complex.conj_ofReal]
        field_simp
      ext i
      fin_cases i
      · change 2 * ((⟨p 0, p 1⟩ : ℂ) / (2 * s) * conj (s : ℂ)).re = p 0
        rw [h01, Complex.div_ofNat_re, mul_div_cancel₀ _ two_ne_zero]
      · change 2 * ((⟨p 0, p 1⟩ : ℂ) / (2 * s) * conj (s : ℂ)).im = p 1
        rw [h01, Complex.div_ofNat_im, mul_div_cancel₀ _ two_ne_zero]
      · change ‖(⟨p 0, p 1⟩ : ℂ) / (2 * s)‖ ^ 2 - ‖(s : ℂ)‖ ^ 2 = p 2
        rw [hu, hv]
        ring

/-- The point `(1, 1) / √2`, up to its length, lies over `(1, 0, 0)`, and `(1, i) / √2` over
`(0, -1, 0)`. -/
theorem values : hopfMap !₂[1, 1] = !₂[2, 0, 0] ∧ hopfMap !₂[1, Complex.I] = !₂[0, -2, 0] := by
  constructor <;> ext i <;> fin_cases i <;> simp [hopfMap]

/-- In quaternions: the three imaginary coordinates of `q̄ k q` are the second, the first and the
third coordinate of the image of `(a + d i, b + c i)`, for `q = a + b i + c j + d k`. -/
theorem quaternion (k q : Quaternion ℝ) (hk : k = ⟨0, 0, 0, 1⟩) :
    star q * k * q =
      ⟨0, hopfMap !₂[⟨q.re, q.imK⟩, ⟨q.imI, q.imJ⟩] 1,
        hopfMap !₂[⟨q.re, q.imK⟩, ⟨q.imI, q.imJ⟩] 0,
        hopfMap !₂[⟨q.re, q.imK⟩, ⟨q.imI, q.imJ⟩] 2⟩ := by
  have h0 : k.re = 0 := by rw [hk]
  have h1 : k.imI = 0 := by rw [hk]
  have h2 : k.imJ = 0 := by rw [hk]
  have h3 : k.imK = 1 := by rw [hk]
  ext <;> simp [hopfMap, Complex.sq_norm, Complex.normSq, h0, h1, h2, h3] <;> ring

/-- A map that is no Hopf map: the projection `(u, v) ↦ (Re u, Im u, Re v)` is not constant on the
orbits of the circle. -/
theorem ne_projection :
    hopfMap ≠ fun z => !₂[(z 0).re, (z 0).im, (z 1).re] := fun h => by
  have h1 := congrArg (fun x => x 0) (congrFun h !₂[1, 1])
  simp [hopfMap] at h1

end HopfMapSanity

end Published3

end

/-
Tests for the h-length of a corner of a decorated ideal triangle.
-/
import Canon.Lemmas.Links2.Penner.PlaneVectors
import Canon.Published2.Penner.HLength
import Canon.Published2.Penner.Horocycle.Sanity

/-!
# Tests for the h-length

* The h-length is the length of a piece of a horocycle (`abs_hLength_eq`).
* Over every field it is the coefficient of a translation along the first vector (`hLength_smul`),
  changes its sign with the order of the sides (`hLength_swap`), adds up when corners are put side
  by side (`hLength_add_hLength`), and satisfies Penner's coupling (`hLength_mul_hLength`).
* It is Penner's quotient of the lambda lengths of the sides, which may be any numbers
  (`hLength_eq_div`).
* A value: the triangle of `(1, 0)`, `(0, 1)` and `(2, 3)` (`hLength_example`).
-/

namespace Published2.Penner.HLengthSanity

open Matrix UpperHalfPlane HorocycleSanity
open scoped MatrixGroups

variable {K : Type*} [Field K]

/-- The vectors `v` and `w`, scaled to determinant `1` with `u`, differ by `u` times the
h-length. -/
theorem hLength_smul {u v w : Fin 2 → K} (hv : det (of ![u, v]) ≠ 0) (hw : det (of ![u, w]) ≠ 0) :
    hLength u v w • u = (det (of ![u, v]))⁻¹ • v - (det (of ![u, w]))⁻¹ • w := by
  have h : det (of ![v, w]) • u = det (of ![u, w]) • v - det (of ![u, v]) • w := by
    funext i
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    fin_cases i <;> simp <;> ring
  rw [hLength, div_eq_inv_mul, mul_smul, h, smul_sub, smul_smul, smul_smul, mul_inv,
    inv_mul_cancel_right₀ hw, mul_comm (det (of ![u, v]))⁻¹, inv_mul_cancel_right₀ hv]

/-- The h-length changes its sign when the two other vertices are exchanged. -/
theorem hLength_swap (u v w : Fin 2 → K) : hLength u w v = -hLength u v w := by
  unfold hLength
  rw [mul_comm, ← neg_div]
  congr 1
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The h-lengths of two corners side by side at the same vertex add up. -/
theorem hLength_add_hLength {u v w x : Fin 2 → K} (hv : det (of ![u, v]) ≠ 0)
    (hw : det (of ![u, w]) ≠ 0) (hx : det (of ![u, x]) ≠ 0) :
    hLength u v w + hLength u w x = hLength u v x := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hv (by rw [det_fin_two]; simp)
  refine smul_left_injective K hu ?_
  change (_ + _) • u = _ • u
  rw [add_smul, hLength_smul hv hw, hLength_smul hw hx, hLength_smul hv hx, sub_add_sub_cancel]

/-- The coupling of the h-lengths at the two ends of a side: their product is the inverse square of
the lambda length of the side. -/
theorem hLength_mul_hLength {u v w : Fin 2 → K} (h : det (of ![u, w]) ≠ 0)
    (h' : det (of ![v, w]) ≠ 0) : hLength u v w * hLength v w u = (det (of ![u, v]) ^ 2)⁻¹ := by
  have h1 : det (of ![w, u]) = -det (of ![u, w]) := by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    ring
  have h2 : det (of ![v, u]) = -det (of ![u, v]) := by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    ring
  rw [hLength, hLength, h1, h2]
  by_cases h3 : det (of ![u, v]) = 0
  · simp [h3]
  · field_simp

/-- The geometric meaning: let `p` and `q` be the points where the sides `u v` and `u w` meet the
horocycle of `u`, which are its points nearest to the horocycles of `v` and `w`.  The absolute value
of the h-length is the length of the horocycle between `p` and `q`, which is `2 sinh (d / 2)` for
the distance `d` of `p` and `q`. -/
theorem abs_hLength_eq {u v w : Fin 2 → ℝ} (hv : det (of ![u, v]) ≠ 0) (hw : det (of ![u, w]) ≠ 0)
    {p q : ℍ} (hp : p ∈ horocycle u) (hq : q ∈ horocycle u)
    (hpv : conePairing v p = det (of ![u, v]) ^ 2) (hqw : conePairing w q = det (of ![u, w]) ^ 2) :
    |hLength u v w| = 2 * Real.sinh (dist p q / 2) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hv (by rw [det_fin_two]; simp)
  obtain ⟨g, rfl⟩ := exists_mulVec_one_zero_eq hu
  obtain ⟨v, rfl⟩ := exists_mulVec_eq g v
  obtain ⟨w, rfl⟩ := exists_mulVec_eq g w
  rw [← image_horocycle] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  simp only [hLength, det_mulVec_mulVec, conePairing_smul, dist_smul] at *
  replace hp := (conePairing_eq _ p).symm.trans hp
  replace hq := (conePairing_eq _ q).symm.trans hq
  rw [conePairing_eq] at hpv hqw
  rw [div_eq_one_iff_eq p.im_pos.ne'] at hp
  rw [div_eq_one_iff_eq q.im_pos.ne'] at hq
  have hp1 : p.im = 1 := by simpa using hp.symm
  have hq1 : q.im = 1 := by simpa using hq.symm
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, one_mul, zero_mul, sub_zero] at *
  rw [hp1, div_one, mul_one, add_eq_right, sq_eq_zero_iff, sub_eq_zero] at hpv
  rw [hq1, div_one, mul_one, add_eq_right, sq_eq_zero_iff, sub_eq_zero] at hqw
  rw [UpperHalfPlane.sinh_half_dist, hp1, hq1, hpv, hqw]
  have h1 : (v 1 * p.re * w 1 - v 1 * (w 1 * q.re)) / (v 1 * w 1) = p.re - q.re := by
    field_simp
  have h2 : dist (p : ℂ) q = |p.re - q.re| := Complex.dist_of_im_eq (hp1.trans hq1.symm)
  rw [h1, h2, mul_one, Real.sqrt_one, mul_one, mul_div_cancel₀ _ two_ne_zero]

/-- The formula of Penner: a decorated ideal triangle with the lambda lengths `a` and `b` of the two
sides at a vertex and `c` of the third side has there the h-length `c / (a b)`.  There is such a
triangle for all numbers `a ≠ 0`, `b` and `c` of a field. -/
theorem hLength_eq_div {a : K} (ha : a ≠ 0) (b c : K) :
    (∃ u v w : Fin 2 → K, det (of ![u, v]) = a ∧ det (of ![u, w]) = b ∧ det (of ![v, w]) = c) ∧
      ∀ u v w : Fin 2 → K, det (of ![u, v]) = a → det (of ![u, w]) = b → det (of ![v, w]) = c →
        hLength u v w = c / (a * b) := by
  refine ⟨exists_det_eq ha b c, ?_⟩
  rintro u v w rfl rfl rfl
  rfl

/-- A value. -/
theorem hLength_example : hLength (K := ℚ) ![1, 0] ![0, 1] ![2, 3] = -(2 / 3) := by
  simp [hLength, det_fin_two]
  norm_num

end Published2.Penner.HLengthSanity

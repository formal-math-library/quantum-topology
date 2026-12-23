/-
Tests for the volume of an ideal tetrahedron from its dihedral angles.
-/
import Canon.Lemmas.Checks.Lobachevsky.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Published2.IdealTetrahedron.AngleVolume
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tests for `Published2.IdealTetrahedron.angleVolume`

* It is the hyperbolic volume of the ideal tetrahedron with the vertices `∞`, `0`, `1`, `z`.
* Values: `3 Λ(π/3)` for the regular tetrahedron, `2 Λ(π/4)` at `i`, and `0` for the flat
  tetrahedra, those with real `z`.
* Conjugate numbers, whose tetrahedra are mirror images, have the same value.
-/

namespace Published2.IdealTetrahedron.Sanity

open Complex Hyperbolic
open scoped EuclideanGeometry OnePoint Real ComplexConjugate

/-- The angles of the triangle `0`, `1`, `z` are `arg z`, `-arg (1 - z)` and the rest of `π`. -/
theorem angles {z : ℂ} (hz : 0 < z.im) :
    ∠ (1 : ℂ) 0 z = arg z ∧ ∠ (0 : ℂ) 1 z = -arg (1 - z) ∧
      ∠ (0 : ℂ) z 1 = π - arg z + arg (1 - z) := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : 1 - z ≠ 0 := fun h => by simp [← sub_eq_zero.1 h] at hz
  have e0 : ∠ (1 : ℂ) 0 z = arg z := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, angle_one_left h0,
      abs_of_nonneg (arg_nonneg_iff.2 hz.le)]
  have e1 : ∠ (0 : ℂ) 1 z = -arg (1 - z) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← InnerProductGeometry.angle_neg_neg,
      neg_sub, neg_sub, sub_zero, angle_one_left h1, abs_of_neg (arg_neg_iff.2 (by simpa using hz))]
  refine ⟨e0, e1, ?_⟩
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z (zero_ne_one' ℂ)
  rw [e0, EuclideanGeometry.angle_comm z 1 0, e1] at h
  linarith

/-- Comparison. The ideal tetrahedron with the vertices `∞`, `0`, `1` and `z` has the hyperbolic
volume `angleVolume z`. -/
theorem volume_idealSimplex {z : ℂ} (hz : 0 < z.im) :
    MeasureTheory.volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), z]) =
      ENNReal.ofReal (angleVolume z) := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨e0, e1, e2⟩ := angles hz
  have hα : 0 < ∠ (1 : ℂ) 0 z := by
    rw [e0]
    exact (arg_nonneg_iff.2 hz.le).lt_of_ne fun h =>
      hz.ne' (arg_eq_zero_iff_zero_le.1 h.symm).2.symm
  have hβ : 0 < ∠ (0 : ℂ) 1 z := by
    rw [e1, neg_pos]
    exact arg_neg_iff.2 (by simpa using hz)
  have hsum : ∠ (1 : ℂ) 0 z + ∠ (0 : ℂ) 1 z + ∠ (0 : ℂ) z 1 = π := by rw [e0, e1, e2]; ring
  have hlaw := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist (1 : ℂ) z 0
  rw [EuclideanGeometry.angle_comm 1 z 0, dist_zero_right, dist_zero_left, norm_one,
    mul_one] at hlaw
  have hβ' : 0 < Real.sin (∠ (0 : ℂ) 1 z) :=
    Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [EuclideanGeometry.angle_nonneg (0 : ℂ) z 1])
  have hγ' : 0 < Real.sin (∠ (0 : ℂ) z 1) := by
    rw [← hlaw] at hβ'
    exact pos_of_mul_pos_left hβ' (norm_nonneg z)
  have hγ : 0 < ∠ (0 : ℂ) z 1 :=
    (EuclideanGeometry.angle_nonneg _ _ _).lt_of_ne fun h => by simp [← h] at hγ'
  have hv : angleVertex (∠ (1 : ℂ) 0 z) (∠ (0 : ℂ) 1 z) (∠ (0 : ℂ) z 1) = z := by
    rw [angleVertex, ← hlaw, mul_div_cancel_left₀ _ hγ'.ne', e0, norm_mul_exp_arg_mul_I]
  have h := Checks.IdealTetrahedronVolume.volume_idealTetrahedronOfAngles hα hβ hγ hsum
  rwa [idealTetrahedronOfAngles, hv] at h

/-- Value. The regular ideal tetrahedron has the volume `3 Λ(π/3)`. -/
theorem angleVolume_regular : angleVolume (exp ((π / 3 : ℝ) * I)) = 3 * lobachevsky (π / 3) := by
  have hsin : 0 < Real.sin (π / 3) := by rw [Real.sin_pi_div_three]; positivity
  have harg : arg (exp ((π / 3 : ℝ) * I)) = π / 3 := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  have hconj : 1 - exp ((π / 3 : ℝ) * I) = conj (exp ((π / 3 : ℝ) * I)) := by
    apply Complex.ext
    · rw [sub_re, conj_re, exp_ofReal_mul_I_re, Real.cos_pi_div_three, one_re]; norm_num
    · simp
  obtain ⟨e0, e1, e2⟩ := angles (z := exp ((π / 3 : ℝ) * I)) (by rwa [exp_ofReal_mul_I_im])
  rw [hconj, arg_conj, harg, if_neg (by linarith [Real.pi_pos])] at e1 e2
  rw [harg] at e0
  rw [angleVolume, e0, e1, e2, neg_neg, show π - π / 3 + -(π / 3) = π / 3 by ring]
  ring

/-- Value. At `z = i` the angles are `π/2`, `π/4` and `π/4`. -/
theorem angleVolume_I : angleVolume I = 2 * lobachevsky (π / 4) := by
  obtain ⟨e0, -⟩ := angles (z := I) (by simp)
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi I (zero_ne_one' ℂ)
  have h' : ∠ (0 : ℂ) 1 I = ∠ (0 : ℂ) I 1 :=
    EuclideanGeometry.angle_eq_angle_of_dist_eq (by simp)
  rw [arg_I] at e0
  rw [e0, EuclideanGeometry.angle_comm I 1 0, h'] at h
  rw [angleVolume, e0, h', show ∠ (0 : ℂ) I 1 = π / 4 by linarith, lobachevsky_pi_div_two]
  ring

/-- Value. The flat tetrahedra have the volume `0`. -/
theorem angleVolume_ofReal (x : ℝ) : angleVolume x = 0 := by
  have key (a b : ℝ) : lobachevsky (InnerProductGeometry.angle (a : ℂ) b) = 0 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [lobachevsky_pi_div_two]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [lobachevsky_pi_div_two]
    rw [angle_eq_abs_arg (by exact_mod_cast ha) (by exact_mod_cast hb), ← ofReal_div]
    rcases (div_ne_zero ha hb).lt_or_gt with h | h
    · rw [arg_ofReal_of_neg h, abs_of_pos Real.pi_pos, lobachevsky_pi]
    · rw [arg_ofReal_of_nonneg h.le, abs_zero, lobachevsky_zero]
  have h1 := key 1 x
  have h2 := key (0 - 1) (x - 1)
  have h3 := key (0 - x) (1 - x)
  simp only [ofReal_sub, ofReal_zero, ofReal_one] at h1 h2 h3
  simp only [angleVolume, EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
  rw [h1, h2, h3]
  ring

/-- Property. Conjugate numbers have the same value. -/
theorem angleVolume_conj (z : ℂ) : angleVolume (conj z) = angleVolume z := by
  have h (a b c : ℂ) : ∠ (conj a) (conj b) (conj c) = ∠ a b c :=
    conjLIE.toAffineIsometryEquiv.toAffineIsometry.angle_map a b c
  have h0 := h 1 0 z
  have h1 := h 0 1 z
  have h2 := h 0 z 1
  simp only [map_zero, map_one] at h0 h1 h2
  rw [angleVolume, h0, h1, h2, angleVolume]

end Published2.IdealTetrahedron.Sanity

/-
Tests for the pairing of Gauss on chains of curves.
-/
import Canon.Published3.Knot.GaussPairing
import Canon.Published3.Knot.GaussLinkingIntegral.Sanity

/-!
# Tests for `Published3.gaussLinkingPairing`

* The pairing is bilinear, and its value on two single curves is the linking integral.
* On disjoint cycles it is an integer; it vanishes on a closed curve together with its reverse, and
  a curve may be cut into two arcs.
* Multiples of the circles of the Hopf link.
-/

namespace Published3.GaussPairingSanity

open Finsupp

/-- Value. On multiples of single curves. -/
theorem gaussLinkingPairing_single (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (m n : ℤ) :
    gaussLinkingPairing (single A m) (single B n) = m * n * gaussLinkingIntegral A B := by
  simp [gaussLinkingPairing]

/-- Property. The pairing is additive in both chains. -/
theorem gaussLinkingPairing_add (c c' d d' : (ℝ → EuclideanSpace ℝ (Fin 3)) →₀ ℤ) :
    gaussLinkingPairing (c + c') d = gaussLinkingPairing c d + gaussLinkingPairing c' d ∧
      gaussLinkingPairing c (d + d') = gaussLinkingPairing c d + gaussLinkingPairing c d' := by
  constructor
  · refine sum_add_index' (fun A => by simp) fun A m m' => ?_
    rw [← sum_add]
    exact sum_congr fun B _ => by push_cast; ring
  · rw [gaussLinkingPairing, gaussLinkingPairing, gaussLinkingPairing, ← sum_add]
    refine sum_congr fun A _ => sum_add_index' (fun B => by simp) fun B n n' => ?_
    push_cast
    ring

/-- Property. On disjoint cycles, sums of closed curves, the pairing is an integer. -/
theorem exists_int_gaussLinkingPairing (c d : (ℝ → EuclideanSpace ℝ (Fin 3)) →₀ ℤ)
    (hc : ∀ A ∈ c.support, ContDiff ℝ 1 A ∧ Function.Periodic A 1)
    (hd : ∀ B ∈ d.support, ContDiff ℝ 1 B ∧ Function.Periodic B 1)
    (hcd : ∀ A ∈ c.support, ∀ B ∈ d.support, ∀ s t, A s ≠ B t) :
    ∃ k : ℤ, gaussLinkingPairing c d = k := by
  have h : ∀ A ∈ c.support, ∀ B ∈ d.support, ∃ k : ℤ, gaussLinkingIntegral A B = k :=
    fun A hA B hB => GaussLinkingIntegralSanity.exists_int_gaussLinkingIntegral (hc A hA).1
      (hd B hB).1 (hc A hA).2 (hd B hB).2 (hcd A hA B hB)
  choose! k hk using h
  refine ⟨∑ A ∈ c.support, ∑ B ∈ d.support, c A * d B * k A B, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
  rw [← hk A hA B hB]

/-- Value. A closed curve and the same curve run backwards cancel. -/
theorem gaussLinkingPairing_reverse (A : ℝ → EuclideanSpace ℝ (Fin 3)) (hA : Function.Periodic A 1)
    (d : (ℝ → EuclideanSpace ℝ (Fin 3)) →₀ ℤ) :
    gaussLinkingPairing (single A 1 + single (fun s => A (-s)) 1) d = 0 := by
  rw [(gaussLinkingPairing_add _ _ d d).1]
  simp [gaussLinkingPairing, GaussLinkingIntegralSanity.gaussLinkingIntegral_comp_neg_left hA]

/-- Value. Twice the first circle of the Hopf link and three times the second. -/
theorem gaussLinkingPairing_hopf :
    gaussLinkingPairing
      (single (fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0]) 2)
      (single (fun t => !₂[1 + Real.cos (2 * Real.pi * t), 0, Real.sin (2 * Real.pi * t)]) 3) =
        -6 := by
  rw [gaussLinkingPairing_single, GaussLinkingIntegralSanity.gaussLinkingIntegral_hopf]
  norm_num

/-- The linking integral of a part of a curve that is run through in unit time. -/
private theorem gaussLinkingIntegral_comp_affine (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    gaussLinkingIntegral (fun s => A (a * s + b)) B =
      (∫ s in b..a + b, ∫ t in (0 : ℝ)..1, gaussLinkingDensity A B s t) / (4 * Real.pi) := by
  have hd : ∀ s, deriv (fun s => A (a * s + b)) s = a • deriv A (a * s + b) := by
    intro s
    have h := deriv_comp_mul_left a (fun s => A (s + b)) s
    rwa [deriv_comp_add_const] at h
  have h : ∀ s t, gaussLinkingDensity (fun s => A (a * s + b)) B s t =
      a * gaussLinkingDensity A B (a * s + b) t := by
    intro s t
    rw [gaussLinkingDensity, gaussLinkingDensity, hd, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  have h2 := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun s => ∫ t in (0 : ℝ)..1, gaussLinkingDensity A B s t) a b
  rw [mul_zero, zero_add, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h2
  rw [gaussLinkingIntegral, ← h2]
  simp only [h, intervalIntegral.integral_const_mul]

/-- Property. A curve may be cut into two arcs: the two halves of `A`, each run through in unit
time, together have the value of `A`. -/
theorem gaussLinkingPairing_cut (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) (hne : ∀ s t, A s ≠ B t) :
    gaussLinkingPairing
        (single (fun s => A (1 / 2 * s + 0)) 1 + single (fun s => A (1 / 2 * s + 1 / 2)) 1)
        (single B 1) = gaussLinkingPairing (single A 1) (single B 1) := by
  have hc : Continuous fun p : ℝ × ℝ => gaussLinkingDensity A B p.1 p.2 := by
    have h1 := hA.continuous
    have h2 := hB.continuous
    have h3 := hA.continuous_deriv le_rfl
    have h4 := hB.continuous_deriv le_rfl
    unfold gaussLinkingDensity
    simp only [Matrix.det_fin_three]
    refine Continuous.div ?_ (by fun_prop) fun p => ?_
    · simp
      fun_prop
    · exact pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne _ _)))
  have hF : Continuous fun s => ∫ t in (0 : ℝ)..1, gaussLinkingDensity A B s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  rw [(gaussLinkingPairing_add _ _ (single B 1) 0).1, gaussLinkingPairing_single,
    gaussLinkingPairing_single, gaussLinkingPairing_single, gaussLinkingIntegral_comp_affine,
    gaussLinkingIntegral_comp_affine, gaussLinkingIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 (1 / 2 : ℝ))
      (hF.intervalIntegrable (1 / 2 : ℝ) 1)]
  norm_num
  ring

end Published3.GaussPairingSanity

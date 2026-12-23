import Canon.Other.Proofs.Manifold.Surgery.SpincPhase
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The renormalised invariant at `r = 2` with the phase of a charge

The closed formula for the invariant at `r = 2` of a surgery presentation, normalised by its
signature, times the phase of the quadratic form of a charge: the quadratic exponents cancel and
a value of the Alexander–Conway function remains.

## Main results

* `Canon.renormalizedTwo_mul_phase_eq`
-/

noncomputable section

open Finset Complex
open scoped Real

namespace Canon

/-- Half the modified dimension at `r = 2` of the colour of a meridian of value `a`. -/
theorem modifiedDim_two_add_one_div_two {a : ℂ} (ha : ∀ j : ℤ, a ≠ 2 * j) :
    UnrolledWeightModule.modifiedDim 2 (a + 1) / 2 =
      I * exp (π * I * a / 2) / (exp (π * I * a) - 1) := by
  have hb : ∀ x : ℂ, qBracket 2 x = 2 * I * sin (π * x / 2) := fun x => by
    rw [qBracket, qPow, qPow,
      Complex.sin]
    push_cast
    rw [show ((π : ℂ) * I * x / 2) = (π * x / 2) * I by ring,
      show ((π : ℂ) * I * -x / 2) = -(π * x / 2) * I by ring]
    linear_combination (exp ((π * x / 2) * I) - exp (-(π * x / 2) * I)) * I_sq
  have hs : sin (π * a / 2) ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.1 h
    refine ha j (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) ?_)
    linear_combination 2 * hj
  have hm : UnrolledWeightModule.modifiedDim 2 (a + 1) = 1 / sin (π * a / 2) := by
    simp only [UnrolledWeightModule.modifiedDim, show (2 : ℕ) - 1 = 1 from rfl,
      Finset.prod_range_one, hb]
    push_cast
    rw [show (π : ℂ) * (a + 1 + 2 - 1) / 2 = π * a / 2 + π by ring, Complex.sin_add_pi]
    rw [mul_one, Complex.sin_pi_div_two]
    field_simp
  have he : exp (π * I * a) - 1 = exp (π * I * a / 2) * (2 * I * sin (π * a / 2)) := by
    rw [Complex.sin, show (π : ℂ) * I * a / 2 = π * a / 2 * I by ring,
      show (π : ℂ) * I * a = π * a / 2 * I + π * a / 2 * I by ring, exp_add]
    have h := exp_add (π * a / 2 * I) (-(π * a / 2) * I)
    rw [show π * a / 2 * I + -(π * a / 2) * I = (0 : ℂ) by ring, exp_zero] at h
    linear_combination (exp (π * a / 2 * I) * exp (π * a / 2 * I) -
      exp (π * a / 2 * I) * exp (-(π * a / 2) * I)) * I_sq - h
  rw [hm, he, eq_div_iff (mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by simp [I_ne_zero]) hs))]
  field_simp

/-- With `x` the value of a diagram at the colours `a + 1` by the Alexander–Conway function `f`
and `z` its normalisation, `z` times the phase of the charge `k` is a sign, monomials in the
`exp (π i aⱼ / 2)` over `exp (π i aⱼ) - 1`, and `f` at the `π i aⱼ / 2`. -/
theorem renormalizedTwo_mul_phase_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hB : B.IsSymm)
    (k : Fin m → ℤ) (a : Fin m → ℂ) (f : (Fin m → ℂ) → ℂ)
    (hf : ∀ v, f (-v) = (-1) ^ m * f v) (ha : ∀ i, ∀ j : ℤ, a i ≠ 2 * j)
    (b σp σm : ℕ) (hnull : b + σp + σm = m) (x z q : ℂ)
    (hq : q = surgeryQuadratic B (chernVectorOfCharge B k) a)
    (hx : x = -2 * I * f (fun j => π * I / 2 * (1 - (a j + 1))) *
      exp (π * I / 2 * ∑ i, ∑ j, ((a i + 1) * (a j + 1) - 1) / 2 * (B i j : ℂ)))
    (hz : z = 1 / 2 * I ^ ((σm : ℤ) - σp) *
      (∏ j, UnrolledWeightModule.modifiedDim 2 (a j + 1) / 2) * x) :
    z * exp (π * I / 2 * (1 + b + 4 * q)) =
      (-1) ^ σp * (∏ j, exp ((k j : ℂ) * (π * I * a j / 2)) / (exp (π * I * a j) - 1)) *
        f (fun j => π * I * a j / 2) := by
  set S : ℂ := ∑ i, ∑ j, ((a i + 1) * (a j + 1) - 1) / 2 * (B i j : ℂ)
  set E : ℂ := ∑ i, a i * ((k i : ℂ) - 1)
  have hsym : ∑ i, ∑ j, a j * (B i j : ℂ) = ∑ i, ∑ j, a i * (B i j : ℂ) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hB.apply i j]
  -- the quadratic terms cancel
  have hSq : S + 4 * q = E := by
    have hlin : ∀ i, a i / 2 * (chernVectorOfCharge B k i : ℂ) =
        a i / 2 * (1 - k i) + (∑ j, a i * (B i j : ℂ)) / 2 := fun i => by
      simp only [chernVectorOfCharge]
      push_cast
      rw [← mul_sum]
      ring
    have hS : S = (∑ i, ∑ j, a i * a j * (B i j : ℂ)) / 2 +
        (∑ i, ∑ j, a i * (B i j : ℂ)) / 2 + (∑ i, ∑ j, a j * (B i j : ℂ)) / 2 := by
      simp only [S, sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hQ : ∑ i, ∑ j, a i / 2 * (B i j : ℂ) * (a j / 2) =
        (∑ i, ∑ j, a i * a j * (B i j : ℂ)) / 4 := by
      simp only [sum_div]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hE : ∑ i, a i / 2 * (1 - (k i : ℂ)) = -E / 2 := by
      simp only [E, neg_div, sum_div, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hq, surgeryQuadratic, hS, hsym, hQ, sum_congr rfl fun i _ => hlin i, sum_add_distrib, hE,
      ← sum_div]
    ring
  have hexp : exp (π * I / 2 * E) * ∏ j, (I * exp (π * I * a j / 2) / (exp (π * I * a j) - 1)) =
      I ^ m * ∏ j, exp ((k j : ℂ) * (π * I * a j / 2)) / (exp (π * I * a j) - 1) := by
    rw [show π * I / 2 * E = ∑ j, π * I / 2 * (a j * ((k j : ℂ) - 1)) from mul_sum .., exp_sum,
      ← prod_mul_distrib, ← Fin.prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [mul_div_assoc', mul_div_assoc', mul_left_comm, ← exp_add]
    congr 3
    ring
  have hI : ∀ N : ℕ, exp (π * I / 2 * N) = I ^ N := fun N => by
    rw [show π * I / 2 * (N : ℂ) = N * (π / 2 * I) by ring, exp_nat_mul, exp_pi_div_two_mul_I]
  have hw : (fun j => π * I / 2 * (1 - (a j + 1))) = -fun j => π * I * a j / 2 :=
    funext fun j => by simp only [Pi.neg_apply]; ring
  have hexp' : exp (π * I / 2 * S) * exp (π * I / 2 * (1 + b + 4 * q)) =
      exp (π * I / 2 * E) * I ^ (1 + b) := by
    rw [← exp_add, ← hI, ← exp_add, ← hSq]
    congr 1
    push_cast
    ring
  have hscal : -I * I ^ ((σm : ℤ) - σp) * I ^ (1 + b) * I ^ m * (-1) ^ m = (-1) ^ σp := by
    subst hnull
    rw [zpow_sub₀ I_ne_zero, zpow_natCast, zpow_natCast, ← I_sq, show -I = I * I ^ 2 by
      rw [I_sq]; ring]
    simp only [← pow_mul]
    rw [mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero _ I_ne_zero)]
    simp only [← pow_succ', ← pow_add]
    rw [show 2 + 1 + σm + (1 + b) + (b + σp + σm) + 2 * (b + σp + σm) =
      4 * (1 + σm + b) + (2 * σp + σp) by ring, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  rw [hz, hx, hw, hf, prod_congr rfl fun j _ => modifiedDim_two_add_one_div_two (ha j)]
  set Q := ∏ j, exp ((k j : ℂ) * (π * I * a j / 2)) / (exp (π * I * a j) - 1)
  set M := ∏ j, (I * exp (π * I * a j / 2) / (exp (π * I * a j) - 1))
  set g := f (fun j => π * I * a j / 2)
  calc _ = -I * I ^ ((σm : ℤ) - σp) * (-1) ^ m * g * M *
        (exp (π * I / 2 * S) * exp (π * I / 2 * (1 + b + 4 * q))) := by ring
    _ = -I * I ^ ((σm : ℤ) - σp) * (-1) ^ m * g * I ^ (1 + b) *
        (exp (π * I / 2 * E) * M) := by rw [hexp']; ring
    _ = (-I * I ^ ((σm : ℤ) - σp) * I ^ (1 + b) * I ^ m * (-1) ^ m) * (Q * g) := by
      rw [hexp]; ring
    _ = _ := by rw [hscal]; ring

end Canon

end

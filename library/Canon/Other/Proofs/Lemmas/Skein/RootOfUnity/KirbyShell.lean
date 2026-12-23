import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourPeriodicity
import Canon.Other.Proofs.Lemmas.Skein.Slide.ShellAlgebra

/-!
# The even Kirby colour in a filled shell

Let `A ^ (2 * N) = 1` with `N = 2 M + 1`, and let a linear functional on the values of a filled
shell be killed by the colour `N - 1` and be multiplied by `-2` by `T_N` along the core. With the
even Kirby colour along the core it then sees the longitude `(1, 0)` as a trivial circle and the
curve `(1, -1)` as the meridian with one more turn of its framing.

## Main results

* `Canon.ProductToSum.Filling.apply_colour_reflect`
* `Canon.ProductToSum.Filling.evenKirbyColour_longitude`
* `Canon.ProductToSum.Filling.evenKirbyColour_turned`
-/

noncomputable section

open Polynomial

namespace Canon.ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {N : Type*} [AddCommGroup N]
  [Module R N] {A : Rˣ} {T : ℤ × ℤ → S} {f : S →ₗ[R] N} {U : N →ₗ[R] N}

/-- The value of the colour `j` of a trivial circle. -/
def circleWeight (A : Rˣ) (j : ℤ) : R :=
  (Chebyshev.S R j).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R))

/-- The Kirby colour of the `M` even colours `0, 2, …, 2 M - 2`. -/
def evenKirbyColour (A : Rˣ) (M : ℕ) : R[X] :=
  ∑ i ∈ Finset.range M, C (circleWeight A (2 * (i : ℤ))) * Chebyshev.S R (2 * (i : ℤ))

lemma circleWeight_add_one_add_sub_one (A : Rˣ) (j : ℤ) :
    circleWeight A (j + 1) + circleWeight A (j - 1) =
      (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * circleWeight A j := by
  have e := Chebyshev.S_add_two R (j - 1)
  rw [show j - 1 + 2 = j + 1 by ring, sub_add_cancel] at e
  simp [circleWeight, e]

/-- At `A ^ (2 (2 M + 1)) = 1` the value of the colour `2 M - 1 - j` of a circle is that of the
colour `j`. -/
lemma circleWeight_reflect
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {M : ℕ} (hA : A ^ (2 * (2 * M + 1)) = 1) (j : ℤ) :
    circleWeight A (2 * (M : ℤ) - 1 - j) = circleWeight A j := by
  refine sub_eq_zero.1 (hreg _ ?_)
  rw [mul_sub, circleWeight, circleWeight, mul_eval_chebyshevS, mul_eval_chebyshevS]
  have h1 : A ^ (2 * (2 * (M : ℤ) + 1)) = 1 := by
    rw [show (2 * (2 * (M : ℤ) + 1)) = ((2 * (2 * M + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      hA]
  have h2 : (-1 : Rˣ) ^ (2 * (M : ℤ) - 1 - j) = -((-1) ^ j) := by
    rw [show 2 * (M : ℤ) - 1 - j = j + 2 * ((M : ℤ) - j) + -1 by ring, zpow_add, zpow_add,
      zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
    simp
  have e1 : A ^ (2 * (2 * (M : ℤ) - 1 - j) + 2) = A ^ (-(2 * j + 2)) := by
    rw [show 2 * (2 * (M : ℤ) - 1 - j) + 2 = 2 * (2 * (M : ℤ) + 1) + -(2 * j + 2) by ring,
      zpow_add, h1, one_mul]
  have e2 : A ^ (-(2 * (2 * (M : ℤ) - 1 - j) + 2)) = A ^ (2 * j + 2) := by
    rw [zpow_neg, e1, zpow_neg, inv_inv]
  rw [h2, e1, e2, Units.val_neg]
  ring

/-- Sums over the even colours are shifted to sums over the even colours by the reflection of the
colours below `2 M`. -/
lemma sum_shift_reflect {M : ℕ} {w l : ℤ → R} (a b : ℤ → R)
    (hw : ∀ j, w (2 * (M : ℤ) - 1 - j) = w j) (hl : ∀ j, l (2 * (M : ℤ) - 1 - j) = l j)
    (hw0 : w (-1) = 0) (hl0 : l (-1) = 0) :
    ∑ i ∈ Finset.range M, w (2 * (i : ℤ)) *
        (a (2 * (i : ℤ)) * l (2 * (i : ℤ) + 1) + b (2 * (i : ℤ)) * l (2 * (i : ℤ) - 1)) =
      ∑ i ∈ Finset.range M, l (2 * (i : ℤ)) *
        (a (2 * (M : ℤ) - 2 - 2 * i) * w (2 * (i : ℤ) + 1) +
          b (2 * (M : ℤ) - 2 * i) * w (2 * (i : ℤ) - 1)) := by
  have hwM : w (2 * (M : ℤ)) = 0 := by rw [← hw, ← hw0]; congr 1; ring
  have hlM : l (2 * (M : ℤ)) = 0 := by rw [← hl, ← hl0]; congr 1; ring
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show ((M - 1 - i : ℕ) : ℤ) = (M : ℤ) - 1 - i by omega,
      show 2 * ((M : ℤ) - 1 - i) + 1 = 2 * (M : ℤ) - 1 - 2 * i by ring, hl,
      show 2 * ((M : ℤ) - 1 - i) = 2 * (M : ℤ) - 1 - (2 * i + 1) by ring, hw,
      show 2 * (M : ℤ) - 1 - (2 * (i : ℤ) + 1) = 2 * M - 2 - 2 * i by ring]
    ring
  · trans ∑ i ∈ Finset.range (M + 1), w (2 * (i : ℤ)) * (b (2 * i) * l (2 * (i : ℤ) - 1))
    · rw [Finset.sum_range_succ, hwM, zero_mul, add_zero]
    trans ∑ i ∈ Finset.range (M + 1), l (2 * (i : ℤ)) * (b (2 * M - 2 * i) * w (2 * (i : ℤ) - 1))
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show ((M + 1 - 1 - i : ℕ) : ℤ) = (M : ℤ) - i by omega,
        show 2 * ((M : ℤ) - i) - 1 = 2 * (M : ℤ) - 1 - 2 * i by ring, hl,
        show 2 * ((M : ℤ) - i) = 2 * (M : ℤ) - 1 - (2 * i - 1) by ring, hw,
        show 2 * (M : ℤ) - 1 - (2 * (i : ℤ) - 1) = 2 * M - 2 * i by ring]
      ring
    · rw [Finset.sum_range_succ, hlM, zero_mul, add_zero]

namespace Filling

variable (h : Filling A T f U)
include h

/-- The curve `(1, -1)` raises and lowers the colour with the twists of the meridian. -/
theorem mul_turned (m : ℤ) : f (aeval (T (1, 0)) (Chebyshev.S R m) * T (1, -1)) =
    -((A ^ (-(2 * m + 3)) : Rˣ) : R) • coreColour f T (m + 1) -
      ((A ^ (2 * m + 1) : Rˣ) : R) • coreColour f T (m - 1) := by
  let u : ℤ → N := fun j => -((A ^ (-(2 * j + 3)) : Rˣ) : R) • coreColour f T (j + 1) -
      ((A ^ (2 * j + 1) : Rˣ) : R) • coreColour f T (j - 1)
  have key : ∀ j : ℤ, f (aeval (T (1, 0)) (Chebyshev.S R j) * T (1, -1)) -
      f (aeval (T (1, 0)) (Chebyshev.S R (j - 2)) * T (1, -1)) = u j - u (j - 2) := fun j => by
    have e := h.threaded j (1, 0) isCoprime_one_left
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at e
    have e' := h.holds (j, 0) (1, -1)
    simp only [Holds, det, Prod.mk_add_mk, Prod.mk_sub_mk] at e'
    norm_num at e'
    rw [← map_sub, ← sub_mul, ← map_sub, ← chebyshevC_eq_sub, ← e, e', map_add, map_smul,
      map_smul, h.apply, h.apply]
    simp only [u, zpow_one, zpow_neg_one, inv_neg, ← zpow_neg, Units.val_neg]
    rw [show j + 1 - 2 = j - 1 by ring, show j - 2 + 1 = j - 1 by ring,
      show j - 1 - 2 = j - 2 - 1 by ring]
    match_scalars <;> simp only [mul_one, mul_neg, val_zpow_mul] <;> ring_nf
  show _ = u m
  induction m using int_two_step with
  | h0 =>
    have e := h.apply 1 (-1)
    rw [show ((1 : ℤ) - 2) = -1 by norm_num] at e
    simp [u, coreColour_neg_one, e, inv_neg, zpow_neg, neg_smul]
  | h1 =>
    have e := key 1
    rw [show (1 : ℤ) - 2 = -1 by norm_num] at e
    simp [Chebyshev.S_neg_one, u, coreColour_neg_two] at e ⊢
    rw [e]
  | up j hm hj =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hm] at e
    exact sub_left_injective e
  | down j hj hp =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hp] at e
    exact sub_right_injective e

section
variable (Λ : N →ₗ[R] R) {M : ℕ}

omit h in
/-- A functional that is killed by the colour `2 M` and multiplied by `-2` by `T_(2 M + 1)` has
the same value at the colours `j` and `2 M - 1 - j`. -/
theorem apply_colour_reflect (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (hS : ∀ Q, Λ (f (aeval (T (1, 0)) (Chebyshev.S R (2 * (M : ℤ)) * Q))) = 0)
    (hC : ∀ Q, Λ (f (aeval (T (1, 0)) (Chebyshev.C R (2 * (M : ℤ) + 1) * Q))) =
      -2 * Λ (f (aeval (T (1, 0)) Q))) (j : ℤ) :
    Λ (coreColour f T (2 * (M : ℤ) - 1 - j)) = Λ (coreColour f T j) := by
  have e := hC (Chebyshev.S R j)
  have e' := hS (Chebyshev.C R (j + 1))
  rw [Skein.SpaceBracket.chebyshevC_mul_S, map_add, map_add, map_add] at e
  rw [mul_comm, Skein.SpaceBracket.chebyshevC_mul_S, map_add, map_add, map_add,
    show 2 * (M : ℤ) + (j + 1) = j + (2 * M + 1) by ring,
    show 2 * (M : ℤ) - (j + 1) = 2 * M - 1 - j by ring] at e'
  rw [show j - (2 * (M : ℤ) + 1) = -(2 * M - 1 - j) - 2 by ring, Chebyshev.S_neg_sub_two,
    map_neg, map_neg, map_neg] at e
  refine sub_eq_zero.1 (h2 _ ?_)
  simp only [coreColour]
  linear_combination e' - e

variable (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
  (hA : A ^ (2 * (2 * M + 1)) = 1)
  (hl : ∀ j, Λ (coreColour f T (2 * (M : ℤ) - 1 - j)) = Λ (coreColour f T j))
include hreg hA hl

/-- Beside the even Kirby colour of the core the longitude has the value of a trivial circle. -/
theorem evenKirbyColour_longitude :
    Λ (f (aeval (T (1, 0)) (evenKirbyColour A M) * T (1, 0))) =
      (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
        Λ (f (aeval (T (1, 0)) (evenKirbyColour A M))) := by
  simp only [evenKirbyColour, map_sum, Finset.sum_mul, Finset.mul_sum, ← smul_eq_C_mul, map_smul,
    smul_mul_assoc, h.outer, ← coreColour.eq_def, h.map_coreColour, map_add, smul_eq_mul]
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_shift_reflect (w := circleWeight A)
    (l := fun j => Λ (coreColour f T j)) 1 1 (circleWeight_reflect hreg hA) hl
    (by simp [circleWeight]) (by simp [coreColour_neg_one]))).trans
      (Finset.sum_congr rfl fun i _ => ?_)
  · simp
  · rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul, circleWeight_add_one_add_sub_one]
    ring

/-- Beside the even Kirby colour of the core the curve `(1, -1)` is `-A³` times the meridian. -/
theorem evenKirbyColour_turned :
    Λ (f (aeval (T (1, 0)) (evenKirbyColour A M) * T (1, -1))) =
      -((A ^ (3 : ℤ) : Rˣ) : R) *
        Λ (f (aeval (T (1, 0)) (evenKirbyColour A M) * T (0, 1))) := by
  simp only [evenKirbyColour, map_sum, Finset.sum_mul, Finset.mul_sum, ← smul_eq_C_mul, map_smul,
    smul_mul_assoc, h.mul_turned, h.meridian, map_sub, smul_eq_mul]
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_shift_reflect (w := circleWeight A)
    (l := fun j => Λ (coreColour f T j)) (fun j => -((A ^ (-(2 * j + 3)) : Rˣ) : R))
    (fun j => -((A ^ (2 * j + 1) : Rˣ) : R)) (circleWeight_reflect hreg hA) hl
    (by simp [circleWeight]) (by simp [coreColour_neg_one]))).trans
      (Finset.sum_congr rfl fun i _ => ?_)
  · ring
  have h1 : ∀ t : ℤ, A ^ (2 * (2 * (M : ℤ) + 1) + t) = A ^ t := fun t => by
    rw [zpow_add, show (2 * (2 * (M : ℤ) + 1)) = ((2 * (2 * M + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, hA, one_mul]
  have ea : A ^ (-(2 * (2 * (M : ℤ) - 2 - 2 * i) + 3)) = A ^ (4 * (i : ℤ) + 3) := by
    rw [← h1]; congr 1; ring
  have eb : A ^ (2 * (2 * (M : ℤ) - 2 * i) + 1) = A ^ (-(4 * (i : ℤ) + 1)) := by
    rw [← h1 (-(4 * (i : ℤ) + 1))]; congr 1; ring
  rw [ea, eb]
  refine sub_eq_zero.1 (hreg _ ?_)
  have hsign : ((-1 : Rˣ) ^ (2 * (i : ℤ))) = 1 := by
    rw [zpow_mul, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow]
  have w0 := mul_eval_chebyshevS A (2 * (i : ℤ))
  have w1 := mul_eval_chebyshevS A (2 * (i : ℤ) + 1)
  have w2 := mul_eval_chebyshevS A (2 * (i : ℤ) - 1)
  simp only [zpow_add_one, zpow_sub_one, hsign, inv_neg, inv_one, one_mul, Units.val_neg,
    Units.val_one] at w0 w1 w2
  simp only [circleWeight] at *
  rw [show 2 * (2 * (i : ℤ) + 1) + 2 = 4 * i + 4 by ring] at w1
  rw [show 2 * (2 * (i : ℤ) - 1) + 2 = 4 * i by ring] at w2
  rw [show 2 * (2 * (i : ℤ)) + 2 = 4 * i + 2 by ring] at w0 ⊢
  have key : ((A ^ (4 * (i : ℤ) + 3) : Rˣ) : R) *
        (((A ^ (4 * (i : ℤ) + 4) : Rˣ) : R) - ((A ^ (-(4 * (i : ℤ) + 4)) : Rˣ) : R)) +
      ((A ^ (-(4 * (i : ℤ) + 1)) : Rˣ) : R) *
        (((A ^ (4 * (i : ℤ)) : Rˣ) : R) - ((A ^ (-(4 * (i : ℤ))) : Rˣ) : R)) -
      ((A ^ (3 : ℤ) : Rˣ) : R) *
        (((A ^ (4 * (i : ℤ) + 2) : Rˣ) : R) + ((A ^ (-(4 * (i : ℤ) + 2)) : Rˣ) : R)) *
        (((A ^ (4 * (i : ℤ) + 2) : Rˣ) : R) - ((A ^ (-(4 * (i : ℤ) + 2)) : Rˣ) : R)) = 0 := by
    simp only [mul_add, add_mul, mul_sub, val_zpow_mul]
    ring_nf
  linear_combination Λ (coreColour f T (2 * (i : ℤ))) *
    (-((A ^ (4 * (i : ℤ) + 3) : Rˣ) : R) * w1 - ((A ^ (-(4 * (i : ℤ) + 1)) : Rˣ) : R) * w2 -
      ((A ^ (3 : ℤ) : Rˣ) : R) *
        (((A ^ (4 * (i : ℤ) + 2) : Rˣ) : R) + ((A ^ (-(4 * (i : ℤ) + 2)) : Rˣ) : R)) * w0 + key)

end

end Filling

end Canon.ProductToSum

end

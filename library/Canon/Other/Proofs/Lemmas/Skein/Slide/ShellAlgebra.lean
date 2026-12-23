import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Recursion
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The skein of a shell pushed into a solid torus

Let `T` be a threaded family satisfying the product-to-sum formula, as in the skein algebra of a
thickened torus, and `f` a linear map that reduces the meridian `(0, 1)` to the value of a trivial
circle and the curve `(1, 1)` to a framed core, when they stand on the left, while the core on the
right acts through `U`. This is what filling the inner side of the shell does. Then the values at
all `T (a, b)` are combinations of those of two colours of the core, the twist and the meridian
act on colours by scalars, and at a `4r`-th root of unity the colour `r - 1` kills everything.

## Main results

* `Canon.ProductToSum.Filling.apply`
* `Canon.ProductToSum.Filling.twist`
* `Canon.ProductToSum.Filling.meridian`
* `Canon.ProductToSum.Filling.colour_eq_zero`
* `Canon.ProductToSum.Filling.colour_eq_vacuum`
-/

noncomputable section

open Polynomial

namespace Canon.ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {N : Type*} [AddCommGroup N]
  [Module R N] {A : Rˣ} {T : ℤ × ℤ → S} {f : S →ₗ[R] N} {U : N →ₗ[R] N}

/-- The hypotheses of filling the inner side of a shell. -/
structure Filling (A : Rˣ) (T : ℤ × ℤ → S) (f : S →ₗ[R] N) (U : N →ₗ[R] N) : Prop where
  threaded : IsThreaded R T
  holds : ∀ v w, Holds A T v w
  disc : ∀ y, f (T (0, 1) * y) = (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) • f y
  framed : ∀ y, f (T (1, 1) * y) = -((A ^ (3 : ℤ) : Rˣ) : R) • f (T (1, 0) * y)
  outer : ∀ y, f (y * T (1, 0)) = U (f y)

/-- The value of the colour `a` of the core. -/
def coreColour (f : S →ₗ[R] N) (T : ℤ × ℤ → S) (a : ℤ) : N :=
  f (aeval (T (1, 0)) (Chebyshev.S R a))

lemma coreColour_neg_one (f : S →ₗ[R] N) (T : ℤ × ℤ → S) : coreColour f T (-1) = 0 := by
  simp [coreColour]

lemma coreColour_neg_two (f : S →ₗ[R] N) (T : ℤ × ℤ → S) :
    coreColour f T (-2) = -coreColour f T 0 := by
  simp [coreColour, Chebyshev.S_neg_two]

lemma chebyshevC_eq_sub (n : ℤ) :
    Chebyshev.C R n = Chebyshev.S R n - Chebyshev.S R (n - 2) := by
  linear_combination Chebyshev.C_eq_S_sub_X_mul_S R n + Chebyshev.S_eq R n

lemma neg_zpow_zpow (A : Rˣ) (k j : ℤ) : (-A ^ k) ^ j = (-1 : Rˣ) ^ j * A ^ (k * j) := by
  rw [← neg_one_mul (A ^ k), mul_zpow, ← zpow_mul]

lemma val_zpow_mul (A : Rˣ) (i j : ℤ) :
    ((A ^ i : Rˣ) : R) * ((A ^ j : Rˣ) : R) = ((A ^ (i + j) : Rˣ) : R) := by
  rw [zpow_add, Units.val_mul]

/-- The value of the colour `j` of a trivial circle. -/
theorem mul_eval_chebyshevS (A : Rˣ) (j : ℤ) :
    (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
      (Chebyshev.S R j).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) =
    (((-1 : Rˣ) ^ j : Rˣ) : R) *
      (((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (-(2 * j + 2)) : Rˣ) : R)) := by
  induction j using int_two_step with
  | h0 => simp
  | h1 =>
    simp only [Chebyshev.S_one, eval_X, zpow_one, Units.val_neg, Units.val_one]
    linear_combination (norm := ring_nf) -(val_zpow_mul A 2 2) + val_zpow_mul A (-2) (-2)
  | up j hm hj =>
    have e := Chebyshev.S_add_two R (j - 1)
    rw [show j - 1 + 2 = j + 1 by ring, sub_add_cancel] at e
    rw [show 2 * (j + 1) + 2 = 2 * j + 4 by ring, show 2 * (j - 1) + 2 = 2 * j by ring] at *
    rw [e, eval_sub, eval_mul, eval_X, mul_sub, mul_left_comm, hj, hm]
    simp only [zpow_sub_one, zpow_add_one, inv_neg, inv_one, Units.val_mul, Units.val_neg,
      Units.val_one]
    linear_combination (norm := ring_nf) -(((-1 : Rˣ) ^ j : Rˣ) : R) *
      (val_zpow_mul A 2 (2 * j + 2) - val_zpow_mul A 2 (-(2 * j + 2)) +
        val_zpow_mul A (-2) (2 * j + 2) - val_zpow_mul A (-2) (-(2 * j + 2)))
  | down j hj hp =>
    have e := Chebyshev.S_add_two R (j - 1)
    rw [show j - 1 + 2 = j + 1 by ring, sub_add_cancel] at e
    have e' : Chebyshev.S R (j - 1) = X * Chebyshev.S R j - Chebyshev.S R (j + 1) := by
      linear_combination e
    rw [show 2 * (j + 1) + 2 = 2 * j + 4 by ring, show 2 * (j - 1) + 2 = 2 * j by ring] at *
    rw [e', eval_sub, eval_mul, eval_X, mul_sub, mul_left_comm, hj, hp]
    simp only [zpow_sub_one, zpow_add_one, inv_neg, inv_one, Units.val_mul, Units.val_neg,
      Units.val_one]
    linear_combination (norm := ring_nf) -(((-1 : Rˣ) ^ j : Rˣ) : R) *
      (val_zpow_mul A 2 (2 * j + 2) - val_zpow_mul A 2 (-(2 * j + 2)) +
        val_zpow_mul A (-2) (2 * j + 2) - val_zpow_mul A (-2) (-(2 * j + 2)))

/-- The weight of the power `k` in the value of a colour beside the curve `v`. -/
def colourTerm (A : Rˣ) (v : ℤ × ℤ) (k : ℤ) : R :=
  (((-1 : Rˣ) ^ (v.1 + v.2 + k) * A ^ (v.1 * v.2) : Rˣ) : R) *
    ((((A ^ (2 * v.1 + 2 * (v.2 + 1)) : Rˣ) : R) - ((A ^ (2 * v.1 - 2 * (v.2 + 1)) : Rˣ) : R)) *
        ((A ^ (2 * k * (v.2 + 1)) : Rˣ) : R) +
      (((A ^ (-2 * v.1 - 2 * (v.2 - 1)) : Rˣ) : R) -
          ((A ^ (-2 * v.1 + 2 * (v.2 - 1)) : Rˣ) : R)) *
        ((A ^ (2 * k * (v.2 - 1)) : Rˣ) : R))

/-- At a `4(n + 1)`-th root of unity the weights of the powers `n, n - 2, …, -n` add up to zero. -/
theorem sum_colourTerm_eq_zero (v : ℤ × ℤ) {n : ℕ} (hA : A ^ (4 * (n + 1)) = 1) :
    ∑ i ∈ Finset.range (n + 1), colourTerm A v ((n : ℤ) - 2 * i) = 0 := by
  obtain ⟨a, b⟩ := v
  have hgeom : ∀ γ : ℤ, ((((A ^ (2 * γ) : Rˣ) : R) - ((A ^ (-(2 * γ)) : Rˣ) : R)) *
      ∑ i ∈ Finset.range (n + 1), ((A ^ (2 * ((n : ℤ) - 2 * i) * γ) : Rˣ) : R)) = 0 := fun γ => by
    rw [Finset.mul_sum]
    have ht := Finset.sum_range_sub' (fun i : ℕ =>
      ((A ^ (2 * ((n : ℤ) + 1 - 2 * i) * γ) : Rˣ) : R)) (n + 1)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (ht.trans (sub_eq_zero.2 ?_))
    · rw [sub_mul, val_zpow_mul, val_zpow_mul]
      congr 3 <;> push_cast <;> ring
    · have h1 : A ^ ((4 * (n + 1) : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hA
      congr 1
      calc A ^ (2 * ((n : ℤ) + 1 - 2 * (0 : ℕ)) * γ)
          = A ^ (2 * ((n : ℤ) + 1 - 2 * ((n + 1 : ℕ) : ℤ)) * γ) *
              (A ^ ((4 * (n + 1) : ℕ) : ℤ)) ^ γ := by
            rw [← zpow_mul, ← zpow_add]; congr 1; push_cast; ring
        _ = _ := by rw [h1, one_zpow, mul_one]
  let α : ℤ := b + 1
  let β : ℤ := b - 1
  let c₁ : R := ((A ^ (2 * a + 2 * α) : Rˣ) : R) - ((A ^ (2 * a - 2 * α) : Rˣ) : R)
  let c₂ : R := ((A ^ (-2 * a - 2 * β) : Rˣ) : R) - ((A ^ (-2 * a + 2 * β) : Rˣ) : R)
  let F : ℤ → R := colourTerm A (a, b)
  have hfac : ∀ i ∈ Finset.range (n + 1), F ((n : ℤ) - 2 * i) =
      (((-1 : Rˣ) ^ (a + b + n) * A ^ (a * b) : Rˣ) : R) *
        (c₁ * ((A ^ (2 * ((n : ℤ) - 2 * i) * α) : Rˣ) : R) +
          c₂ * ((A ^ (2 * ((n : ℤ) - 2 * i) * β) : Rˣ) : R)) := fun i _ => by
    simp only [F, colourTerm, c₁, c₂, α, β]
    rw [show a + b + ((n : ℤ) - 2 * i) = a + b + n + 2 * -(i : ℤ) by ring, zpow_add _ _ (2 * _),
      zpow_mul _ 2, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, mul_one]
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have g1 : c₁ = ((A ^ (2 * a) : Rˣ) : R) *
      (((A ^ (2 * α) : Rˣ) : R) - ((A ^ (-(2 * α)) : Rˣ) : R)) := by
    rw [mul_sub, val_zpow_mul, val_zpow_mul, ← sub_eq_add_neg]
  have g2 : c₂ = -((A ^ (-2 * a) : Rˣ) : R) *
      (((A ^ (2 * β) : Rˣ) : R) - ((A ^ (-(2 * β)) : Rˣ) : R)) := by
    rw [neg_mul, mul_sub, val_zpow_mul, val_zpow_mul, neg_sub, ← sub_eq_add_neg]
  rw [g1, g2, mul_assoc, mul_assoc, hgeom, hgeom, mul_zero, mul_zero, add_zero, mul_zero]

/-- At a `2r`-th root of unity with `r = 2m + 3` the weights of the odd powers below `r - 1` add
up to the weight of the power zero. -/
theorem sum_colourTerm_eq_single (v : ℤ × ℤ) {m : ℕ} (hA : A ^ (2 * (2 * m + 3)) = 1) :
    ∑ i ∈ Finset.range (2 * m + 2), colourTerm A v ((2 * m + 1 : ℕ) - 2 * (i : ℤ)) =
      colourTerm A v 0 := by
  set F := colourTerm A v
  have hper : ∀ k, F (k + (2 * m + 3 : ℕ)) = -F k := fun k => by
    have h1 : ((-1 : Rˣ) ^ ((2 * m + 3 : ℕ) : ℤ)) = -1 := by
      rw [zpow_natCast]; exact Odd.neg_one_pow ⟨m + 1, by ring⟩
    have h2 : ∀ g : ℤ, A ^ (2 * (k + (2 * m + 3 : ℕ)) * g) = A ^ (2 * k * g) := fun g => by
      rw [show 2 * (k + (2 * m + 3 : ℕ)) * g = ((2 * (2 * m + 3) : ℕ) : ℤ) * g + 2 * k * g by
        push_cast; ring, zpow_add, zpow_mul A ((2 * (2 * m + 3) : ℕ) : ℤ), zpow_natCast, hA,
        one_zpow, one_mul]
    simp only [F, colourTerm, ← add_assoc, h2]
    rw [zpow_add (-1 : Rˣ) _ ((2 * m + 3 : ℕ) : ℤ), h1]
    simp
  have hfull := sum_colourTerm_eq_zero v (A := A) (n := 2 * m + 2)
    (by rw [show 4 * (2 * m + 2 + 1) = 2 * (2 * m + 3) * 2 by ring, pow_mul, hA, one_pow])
  rw [show 2 * m + 2 + 1 = (m + 1) + (1 + (m + 1)) by ring, Finset.sum_range_add _ (m + 1),
    Finset.sum_range_add _ 1 (m + 1), Finset.sum_range_one] at hfull
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by ring, Finset.sum_range_add _ (m + 1)]
  have e1 : ∀ i : ℕ, F ((2 * m + 1 : ℕ) - 2 * (i : ℤ)) =
      -F ((2 * m + 2 : ℕ) - 2 * ((m + 1 + (1 + i) : ℕ) : ℤ)) := fun i => by
    rw [← hper]; congr 1; push_cast; ring
  have e2 : ∀ i : ℕ, F ((2 * m + 1 : ℕ) - 2 * ((m + 1 + i : ℕ) : ℤ)) =
      -F ((2 * m + 2 : ℕ) - 2 * (i : ℤ)) := fun i => by
    rw [eq_comm, neg_eq_iff_eq_neg, ← hper]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  rw [show ((2 * m + 2 : ℕ) : ℤ) - 2 * ((m + 1 + 0 : ℕ) : ℤ) = 0 by push_cast; ring] at hfull
  linear_combination -hfull

namespace Filling

variable (h : Filling A T f U)
include h

/-- The outer core raises and lowers the colour. -/
lemma map_coreColour (a : ℤ) :
    U (coreColour f T a) = coreColour f T (a + 1) + coreColour f T (a - 1) := by
  have e := Chebyshev.S_add_two R (a - 1)
  rw [show a - 1 + 2 = a + 1 by ring, sub_add_cancel] at e
  have hm : Chebyshev.S R a * X = Chebyshev.S R (a + 1) + Chebyshev.S R (a - 1) := by
    linear_combination -e
  rw [coreColour, coreColour, coreColour, ← map_add, ← map_add, ← hm, map_mul, aeval_X, h.outer]

/-- The value at `T (a, 1)`. -/
lemma apply_one (a : ℤ) : f (T (a, 1)) =
    -((A ^ (a + 2) : Rˣ) : R) • coreColour f T a +
      ((A ^ (a - 2) : Rˣ) : R) • coreColour f T (a - 2) := by
  have key : ∀ s : ℤ, U (f (T (s, 1))) =
      ((A ^ (-1 : ℤ) : Rˣ) : R) • f (T (s + 1, 1)) +
        ((A ^ (1 : ℤ) : Rˣ) : R) • f (T (s - 1, 1)) := fun s => by
    have e := h.holds (s, 1) (1, 0)
    simp only [Holds, det, Prod.mk_add_mk, Prod.mk_sub_mk] at e
    rw [← h.outer, e, map_add, map_smul, map_smul]
    ring_nf
  have step : ∀ s : ℤ, U (-((A ^ (s + 2) : Rˣ) : R) • coreColour f T s +
      ((A ^ (s - 2) : Rˣ) : R) • coreColour f T (s - 2)) =
      ((A ^ (-1 : ℤ) : Rˣ) : R) • (-((A ^ (s + 1 + 2) : Rˣ) : R) • coreColour f T (s + 1) +
          ((A ^ (s + 1 - 2) : Rˣ) : R) • coreColour f T (s + 1 - 2)) +
        ((A ^ (1 : ℤ) : Rˣ) : R) • (-((A ^ (s - 1 + 2) : Rˣ) : R) • coreColour f T (s - 1) +
          ((A ^ (s - 1 - 2) : Rˣ) : R) • coreColour f T (s - 1 - 2)) := fun s => by
    rw [map_add, map_smul, map_smul, h.map_coreColour, h.map_coreColour,
      show s + 1 - 2 = s - 1 by ring, show s - 2 + 1 = s - 1 by ring,
      show s - 2 - 1 = s - 1 - 2 by ring]
    simp only [smul_add, smul_neg, neg_smul, smul_smul, val_zpow_mul]
    ring_nf
    abel
  induction a using int_two_step with
  | h0 =>
    have e := h.disc 1
    rw [mul_one] at e
    rw [e, zero_add, show (0 : ℤ) - 2 = -2 by ring, coreColour_neg_two, coreColour,
      show aeval (T (1, 0)) (Chebyshev.S R (0 : ℤ)) = (1 : S) by simp]
    module
  | h1 =>
    have e := h.framed 1
    rw [mul_one, mul_one] at e
    rw [e, show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num,
      coreColour_neg_one, smul_zero, add_zero, coreColour,
      show aeval (T (1, 0)) (Chebyshev.S R (1 : ℤ)) = T (1, 0) by simp]
  | up s hm hs =>
    have e := key s
    rw [hs, step, hm] at e
    exact ((A ^ (-1 : ℤ)).isUnit.smul_left_cancel.1 (add_right_cancel e)).symm
  | down s hs hp =>
    have e := key s
    rw [hs, step, hp] at e
    exact ((A ^ (1 : ℤ)).isUnit.smul_left_cancel.1 (add_left_cancel e)).symm

/-- The value at `T (a, b)`. -/
theorem apply (a b : ℤ) : f (T (a, b)) =
    (((-A ^ (a + 2)) ^ b : Rˣ) : R) • coreColour f T a -
      (((-A ^ (a - 2)) ^ b : Rˣ) : R) • coreColour f T (a - 2) := by
  have key : ∀ s : ℤ, (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) • f (T (a, s)) =
      ((A ^ (-a) : Rˣ) : R) • f (T (a, s + 1)) + ((A ^ a : Rˣ) : R) • f (T (a, s - 1)) := fun s =>
          by
    have e := h.holds (0, 1) (a, s)
    simp only [Holds, det, Prod.mk_add_mk, Prod.mk_sub_mk] at e
    rw [← h.disc, e, map_add, map_smul, map_smul, ← apply_neg h.threaded (0 - a, 1 - s)]
    simp only [Prod.neg_mk]
    ring_nf
  let g : ℤ → N := fun s => (((-A ^ (a + 2)) ^ s : Rˣ) : R) • coreColour f T a -
      (((-A ^ (a - 2)) ^ s : Rˣ) : R) • coreColour f T (a - 2)
  have root : ∀ k : ℤ, k = 2 ∨ k = -2 →
      -((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R) =
        ((A ^ (-a) : Rˣ) : R) * (-((A ^ (a + k) : Rˣ) : R)) +
          ((A ^ a : Rˣ) : R) * (-((A ^ (-(a + k)) : Rˣ) : R)) := fun k hk => by
    rw [mul_neg, mul_neg, val_zpow_mul, val_zpow_mul, show -a + (a + k) = k by ring,
      show a + -(a + k) = -k by ring]
    rcases hk with rfl | rfl
    · ring
    · rw [neg_neg]; ring
  have step : ∀ s : ℤ, (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) • g s =
      ((A ^ (-a) : Rˣ) : R) • g (s + 1) + ((A ^ a : Rˣ) : R) • g (s - 1) := fun s => by
    simp only [g, zpow_add_one, zpow_sub_one, inv_neg, ← zpow_neg, Units.val_mul, Units.val_neg]
    match_scalars
    · linear_combination (((-A ^ (a + 2)) ^ s : Rˣ) : R) * root 2 (.inl rfl)
    · have := root (-2) (.inr rfl)
      rw [← sub_eq_add_neg] at this
      linear_combination -(((-A ^ (a - 2)) ^ s : Rˣ) : R) * this
  show f (T (a, b)) = g b
  induction b using int_two_step with
  | h0 =>
    have e := h.threaded a (1, 0) isCoprime_one_left
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at e
    simp [g, e, chebyshevC_eq_sub, coreColour]
  | h1 =>
    rw [h.apply_one]
    simp [g]
  | up s hm hs =>
    have e := key s
    rw [hs, step, hm] at e
    exact ((A ^ (-a)).isUnit.smul_left_cancel.1 (add_right_cancel e)).symm
  | down s hs hp =>
    have e := key s
    rw [hs, step, hp] at e
    exact ((A ^ a).isUnit.smul_left_cancel.1 (add_left_cancel e)).symm

/-- A full turn of the core multiplies the colour `m` by `(-1)^m A^(m² + 2m)`. -/
theorem twist (m : ℤ) : f (aeval (T (1, 1)) (Chebyshev.S R m)) =
    ((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m) : Rˣ) : R) • coreColour f T m := by
  let u : ℤ → N := fun j => ((((-1 : Rˣ) ^ j) * A ^ (j * j + 2 * j) : Rˣ) : R) • coreColour f T j
  have key : ∀ j : ℤ, f (aeval (T (1, 1)) (Chebyshev.S R j)) -
      f (aeval (T (1, 1)) (Chebyshev.S R (j - 2))) = u j - u (j - 2) := fun j => by
    have e := h.threaded j (1, 1) isCoprime_one_left
    simp only [Prod.smul_mk, smul_eq_mul, mul_one] at e
    have hs : (-1 : Rˣ) ^ (j - 2) = (-1) ^ j := by
      rw [zpow_sub, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by norm_num, inv_one, mul_one]
    rw [← map_sub, ← map_sub, ← chebyshevC_eq_sub, ← e, h.apply, neg_zpow_zpow,
      neg_zpow_zpow]
    simp only [u, hs]
    rw [show (j - 2) * j = (j - 2) * (j - 2) + 2 * (j - 2) by ring,
      show (j + 2) * j = j * j + 2 * j by ring]
  show _ = u m
  induction m using int_two_step with
  | h0 => simp [u, coreColour]
  | h1 =>
    have e := h.framed 1
    simp only [mul_one] at e
    simp [u, coreColour, e]
  | up j hm hj =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hm] at e
    exact sub_left_injective e
  | down j hj hp =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hp] at e
    exact sub_right_injective e

/-- A meridian round the core multiplies the colour `m` by `-(A^(2m+2) + A^(-2m-2))`. -/
theorem meridian (m : ℤ) : f (aeval (T (1, 0)) (Chebyshev.S R m) * T (0, 1)) =
    (-((A ^ (2 * m + 2) : Rˣ) : R) - ((A ^ (-(2 * m + 2)) : Rˣ) : R)) • coreColour f T m := by
  let u : ℤ → N := fun j =>
    (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (-(2 * j + 2)) : Rˣ) : R)) • coreColour f T j
  have key : ∀ j : ℤ, f (aeval (T (1, 0)) (Chebyshev.S R j) * T (0, 1)) -
      f (aeval (T (1, 0)) (Chebyshev.S R (j - 2)) * T (0, 1)) = u j - u (j - 2) := fun j => by
    have e := h.threaded j (1, 0) isCoprime_one_left
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at e
    have e' := h.holds (j, 0) (0, 1)
    simp only [Holds, det, Prod.mk_add_mk, Prod.mk_sub_mk] at e'
    norm_num at e'
    rw [← map_sub, ← sub_mul, ← map_sub, ← chebyshevC_eq_sub, ← e, e', map_add, map_smul,
      map_smul, h.apply, h.apply]
    simp only [u, zpow_one, zpow_neg_one, inv_neg, ← zpow_neg, Units.val_neg]
    match_scalars <;> simp only [mul_one, mul_neg, val_zpow_mul] <;> ring_nf
  show _ = u m
  induction m using int_two_step with
  | h0 =>
    have e := h.disc 1
    simp only [mul_one] at e
    simp [u, coreColour, e]
  | h1 =>
    have e := key 1
    simp [u, coreColour_neg_one] at e ⊢
    exact e
  | up j hm hj =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hm] at e
    exact sub_left_injective e
  | down j hj hp =>
    have e := key (j + 1)
    rw [show j + 1 - 2 = j - 1 by ring, hp] at e
    exact sub_right_injective e

/-- Where the core of colour `a` has the value of a round circle of that colour, the value of a
colour beside any curve is a sum of weights. -/
theorem mul_apply_colour (G : N →ₗ[R] R)
    (hG : ∀ a : ℤ, G (coreColour f T a) =
      (Chebyshev.S R a).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)))
    (v : ℤ × ℤ) (n : ℕ) :
    (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
        G (f (aeval (T (1, 0)) (Chebyshev.S R n) * T v)) =
      ∑ i ∈ Finset.range (n + 1), colourTerm A v ((n : ℤ) - 2 * i) := by
  obtain ⟨a, b⟩ := v
  set D := ((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)
  have hsig : ∀ j : ℤ, (-1 : Rˣ) ^ (j - 2) = (-1) ^ j := fun j => by
    rw [zpow_sub, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by norm_num, inv_one, mul_one]
  have hcirc : ∀ j : ℤ, D * G (coreColour f T j) = (((-1 : Rˣ) ^ j : Rˣ) : R) *
      (((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (-(2 * j + 2)) : Rˣ) : R)) := fun j => by
    rw [hG]; exact mul_eval_chebyshevS A j
  have hcell : ∀ t j : ℤ, D * (((A ^ t : Rˣ) : R) * G (f (T (j, b)))) =
      (((-1 : Rˣ) ^ (j + b) : Rˣ) : R) *
        (((A ^ (t + (j + 2) * b + (2 * j + 2)) : Rˣ) : R) -
          ((A ^ (t + (j + 2) * b - (2 * j + 2)) : Rˣ) : R) -
          ((A ^ (t + (j - 2) * b + (2 * j - 2)) : Rˣ) : R) +
          ((A ^ (t + (j - 2) * b - (2 * j - 2)) : Rˣ) : R)) := fun t j => by
    rw [h.apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show ∀ u x v y : R, D * (((A ^ t : Rˣ) : R) * (u * x - v * y)) =
          ((A ^ t : Rˣ) : R) * (u * (D * x) - v * (D * y)) from fun u x v y => by ring,
      hcirc, hcirc, hsig, show 2 * (j - 2) + 2 = 2 * j - 2 by ring, neg_zpow_zpow, neg_zpow_zpow,
      zpow_add (-1 : Rˣ)]
    simp only [sub_eq_add_neg _ (2 * j + 2), sub_eq_add_neg _ (2 * j - 2)]
    simp only [← val_zpow_mul, Units.val_mul]
    ring
  -- the two geometric series
  let α : ℤ := b + 1
  let β : ℤ := b - 1
  let c₁ : R := ((A ^ (2 * a + 2 * α) : Rˣ) : R) - ((A ^ (2 * a - 2 * α) : Rˣ) : R)
  let c₂ : R := ((A ^ (-2 * a - 2 * β) : Rˣ) : R) - ((A ^ (-2 * a + 2 * β) : Rˣ) : R)
  let F : ℤ → R := colourTerm A (a, b)
  have hF : ∀ k : ℤ, F k = (((-1 : Rˣ) ^ (a + b + k) : Rˣ) : R) *
      (((A ^ (a * b + 2 * k * α + (2 * a + 2 * α)) : Rˣ) : R) -
        ((A ^ (a * b + 2 * k * α + (2 * a - 2 * α)) : Rˣ) : R) +
        (((A ^ (a * b + 2 * k * β + (-2 * a - 2 * β)) : Rˣ) : R) -
          ((A ^ (a * b + 2 * k * β + (-2 * a + 2 * β)) : Rˣ) : R))) := fun k => by
    simp only [← val_zpow_mul, F, colourTerm, α, β, Units.val_mul]
    ring
  have hpair : ∀ k : ℤ, D * G (f (aeval (T (1, 0)) (Chebyshev.C R k) * T (a, b))) =
      F k + F (-k) := fun k => by
    have e := h.threaded k (1, 0) isCoprime_one_left
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at e
    have e' := h.holds (k, 0) (a, b)
    simp only [Holds, det, Prod.mk_add_mk, Prod.mk_sub_mk] at e'
    rw [← e, e', map_add, map_smul, map_smul, ← apply_neg h.threaded (k - a, 0 - b), Prod.neg_mk,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add,
      show -(0 - b) = b by ring, zero_add, hcell, hcell, hF, hF]
    simp only [α, β]
    rw [show a + b + k = k + a + b by ring]
    ring_nf
  have hsum : ∀ n : ℕ, D * G (f (aeval (T (1, 0)) (Chebyshev.S R n) * T (a, b))) =
      ∑ i ∈ Finset.range (n + 1), F ((n : ℤ) - 2 * i) := fun n => by
    induction n using Nat.twoStepInduction with
    | zero =>
      have e₀ := hcell 0 a
      rw [zpow_zero, Units.val_one, one_mul] at e₀
      simp only [Nat.cast_zero, Chebyshev.S_zero, map_one, one_mul, zero_add, Finset.range_one,
        Finset.sum_singleton, e₀, hF]
      simp only [α, β]
      ring_nf
    | one =>
      have e := hpair 1
      rw [Chebyshev.C_one] at e
      simpa [Finset.sum_range_succ] using e
    | more n hn _ =>
      have e : Chebyshev.S R ((n + 2 : ℕ) : ℤ) = Chebyshev.C R ((n + 2 : ℕ) : ℤ) +
          Chebyshev.S R n := by
        rw [chebyshevC_eq_sub]; push_cast; ring_nf
      rw [e, map_add, add_mul, map_add, map_add, mul_add, hpair, hn,
        Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ' _ (n + 1)]
      have hshift : ∀ i : ℕ, F (((n + 2 : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ)) = F ((n : ℤ) - 2 * i) :=
        fun i => by congr 1; push_cast; ring
      simp only [hshift]
      rw [show ((n + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by simp,
        show (n : ℤ) - 2 * (((n + 1 : ℕ)) : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring]
      ring
  exact hsum n

/-- Where the core of colour `a` has the value of a round circle of that colour and `A` has order
dividing `4r`, the colour `r - 1` beside any curve has no value. -/
theorem colour_eq_zero (G : N →ₗ[R] R)
    (hG : ∀ a : ℤ, G (coreColour f T a) =
      (Chebyshev.S R a).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)))
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (v : ℤ × ℤ) :
    G (f (aeval (T (1, 0)) (Chebyshev.S R ((r : ℤ) - 1)) * T v)) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  refine hreg _ ?_
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, h.mul_apply_colour G hG,
    sum_colourTerm_eq_zero v hA]

/-- Where the core of colour `a` has the value of a round circle of that colour and `A` has order
dividing `2r` with `r` odd, the colour `r - 2` beside any curve has the value of the colour
zero. -/
theorem colour_eq_vacuum (G : N →ₗ[R] R)
    (hG : ∀ a : ℤ, G (coreColour f T a) =
      (Chebyshev.S R a).eval (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)))
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {m : ℕ} (hA : A ^ (2 * (2 * m + 3)) = 1) (v : ℤ × ℤ) :
    G (f (aeval (T (1, 0)) (Chebyshev.S R (2 * m + 1 : ℕ)) * T v)) = G (f (T v)) := by
  have h0 := h.mul_apply_colour G hG v 0
  simp only [Nat.cast_zero, Chebyshev.S_zero, map_one, one_mul, zero_add, Finset.sum_range_one,
    mul_zero, sub_zero] at h0
  refine sub_eq_zero.1 (hreg _ ?_)
  rw [mul_sub, h.mul_apply_colour G hG, h0, sum_colourTerm_eq_single v hA, sub_self]

end Filling

end Canon.ProductToSum

end

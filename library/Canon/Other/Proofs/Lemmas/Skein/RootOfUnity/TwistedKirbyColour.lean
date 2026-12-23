import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Mathlib.Algebra.Field.GeomSum

/-!
# The Kirby colour with one turn of its framing

At a primitive `4r`-th root of unity the Kirby colour of level `2r`, each colour multiplied by its
twist, takes at the value of a loop round `m ≤ r - 2` strands a fixed nonzero multiple of the
inverse twist of `m`. The multiple is a quadratic Gauss sum, whose product with the sum of the
inverse parameter is `2r`. So a curve coloured so acts as a power of the twist polynomial.

## Main results

* `Canon.Skein.exists_sum_circleWeight_twist`: the twisted Kirby colour at the values of loops.
* `Canon.Skein.exists_twistedKirbyColour`: the same as a statement on polynomials, for the two
  senses of the turn.
-/

noncomputable section

open Polynomial Finset Function

namespace Canon.Skein

open Encircling (loopEigen)
open Slide (twistValue)
open ProductToSum (circleWeight)

variable {K : Type*} [Field K] {a : K} {r : ℕ}

/-- A sum over one period does not change under a shift. -/
private theorem sum_periodic_shift {f : ℤ → K} {N : ℕ} (hf : Periodic f N) (s : ℤ) :
    ∑ i ∈ range N, f (i + s) = ∑ i ∈ range N, f i := by
  have step : ∀ t : ℤ, ∑ i ∈ range N, f (i + (t + 1)) = ∑ i ∈ range N, f (i + t) := fun t => by
    have h₁ := sum_range_succ (fun i : ℕ => f (i + t)) N
    have h₂ := sum_range_succ' (fun i : ℕ => f (i + t)) N
    rw [h₁, add_comm ((N : ℤ)) t, hf t] at h₂
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_left_inj] at h₂
    exact (sum_congr rfl fun i _ => congrArg f (by ring)).trans h₂.symm
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]
  | pred k ih => rw [← step, sub_add_cancel, ih]

/-- The quadratic character of the integers with period `2r`. -/
private theorem periodic_zpow_sq (ha : a ≠ 0) (h4 : a ^ (4 * r) = 1) :
    Periodic (fun k : ℤ => a ^ (k ^ 2)) (2 * r : ℕ) := fun k => by
  show a ^ (_ : ℤ) = a ^ (_ : ℤ)
  rw [show (k + ((2 * r : ℕ) : ℤ)) ^ 2 = k ^ 2 + ((4 * r : ℕ) : ℤ) * (k + r) by push_cast; ring,
    zpow_add₀ ha, zpow_mul, zpow_natCast, h4, one_zpow, mul_one]

/-- The Gauss sum of `a` and that of `a⁻¹` have the product `2r`. -/
private theorem gaussSum_mul_gaussSum_inv (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) :
    (∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2)) * ∑ k ∈ range (2 * r), (a ^ ((k : ℤ) ^ 2))⁻¹ =
      ((2 * r : ℕ) : K) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have hg := periodic_zpow_sq h0 ha.pow_eq_one
  calc (∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2)) * ∑ k ∈ range (2 * r), (a ^ ((k : ℤ) ^ 2))⁻¹
      = ∑ y ∈ range (2 * r), ∑ x ∈ range (2 * r), a ^ ((x : ℤ) ^ 2) * (a ^ (2 * x)) ^ y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_periodic_shift hg y, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [← zpow_natCast a (2 * x), ← zpow_natCast _ y, ← zpow_mul, ← zpow_neg, ← zpow_add₀ h0,
          ← zpow_add₀ h0]
        push_cast
        ring_nf
    _ = ∑ x ∈ range (2 * r), a ^ ((x : ℤ) ^ 2) * ∑ y ∈ range (2 * r), (a ^ (2 * x)) ^ y := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    _ = ((2 * r : ℕ) : K) := by
        rw [sum_eq_single 0]
        · simp
        · intro x hx hx0
          rw [geom_sum_eq, ← pow_mul, show 2 * x * (2 * r) = 4 * r * x by ring, pow_mul,
            ha.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]
          refine fun h => ?_
          have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h)
          have := mem_range.1 hx
          omega
        · exact fun h => absurd (mem_range.2 (by omega)) h

/-- The summand of the twisted Kirby colour at the colour `n - 1`, without denominators. -/
private def term (a : K) (n k : ℤ) : K :=
  (-1) ^ k * a ^ (k ^ 2) * (a ^ (2 * k) - a ^ (-(2 * k))) *
    (a ^ (2 * (k * n)) - a ^ (-(2 * (k * n))))

/-- The sum of the summands over the colours is a multiple of the Gauss sum. -/
private theorem sum_term (ha : IsPrimitiveRoot a (4 * r)) (hr : 2 ≤ r) (n : ℤ) :
    ∑ i ∈ range (r - 1), term a n ((i : ℤ) + 1) =
      (∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2)) * (-1) ^ (n + 1) *
        a ^ (-((r : ℤ) ^ 2 + n ^ 2 + 1)) * (a ^ (-(2 * n)) - a ^ (2 * n)) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have h4 : a ^ ((4 * r : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ha.pow_eq_one]
  have h2 : a ^ (2 * (r : ℤ)) = -1 := by
    rw [show (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    refine (sq_eq_one_iff.1 ?_).resolve_left fun h => ?_
    · rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, ha.pow_eq_one]
    · have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h)
      omega
  have h2' : ∀ k : ℤ, a ^ (2 * r * k) = (-1) ^ k := fun k => by rw [zpow_mul, h2]
  have hshift : ∀ k l : ℤ, a ^ (k + ((4 * r : ℕ) : ℤ) * l) = a ^ k := fun k l => by
    rw [zpow_add₀ h0, zpow_mul, h4, one_zpow, mul_one]
  have hper : Periodic (term a n) ((2 * r : ℕ) : ℤ) := fun k => by
    simp only [term]
    rw [show (-1 : K) ^ (k + ((2 * r : ℕ) : ℤ)) = (-1) ^ k by
      push_cast; rw [zpow_add₀ (by simp), zpow_mul]; norm_num,
      show (k + ((2 * r : ℕ) : ℤ)) ^ 2 = k ^ 2 + ((4 * r : ℕ) : ℤ) * (k + r) by push_cast; ring,
      show 2 * (k + ((2 * r : ℕ) : ℤ)) = 2 * k + ((4 * r : ℕ) : ℤ) * 1 by push_cast; ring,
      show 2 * ((k + ((2 * r : ℕ) : ℤ)) * n) = 2 * (k * n) + ((4 * r : ℕ) : ℤ) * n by
        push_cast; ring]
    simp only [neg_add, ← mul_neg, hshift]
  have hneg : ∀ k, term a n (-k) = term a n k := fun k => by
    simp only [term, mul_neg, neg_mul, neg_neg, neg_sq, zpow_neg (-1 : K), ← inv_zpow, inv_neg,
      inv_one]
    ring
  have hz : term a n 0 = 0 := by simp [term]
  have hzr : term a n (r : ℤ) = 0 := by
    simp [term, zpow_neg, h2]
  have hdouble : ∑ k ∈ range (2 * r), term a n k =
      2 * ∑ i ∈ range (r - 1), term a n ((i : ℤ) + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    rw [show 2 * (j + 1) = (j + 1) + (j + 1)
        by ring, sum_range_add, sum_range_succ', sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero, hz, add_zero]
    push_cast at hzr
    rw [hzr, add_zero, two_mul, ← sum_range_reflect (fun i : ℕ => term a n ((j : ℤ) + 1 + (i + 1)))]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have hi := mem_range.1 hi
    rw [← hneg ((i : ℤ) + 1), ← hper (-((i : ℤ) + 1))]
    refine congrArg _ ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsq : ∀ s : ℤ, ∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2 + 2 * k * s) =
      a ^ (-(s ^ 2)) * ∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2) := fun s => by
    rw [← sum_periodic_shift (periodic_zpow_sq h0 ha.pow_eq_one) s, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← zpow_add₀ h0]; congr 1; ring
  have hexp : ∀ k : ℤ, term a n k =
      a ^ (k ^ 2 + 2 * k * (r + n + 1)) + a ^ (k ^ 2 + 2 * k * (r - n - 1)) -
        a ^ (k ^ 2 + 2 * k * (r + n - 1)) - a ^ (k ^ 2 + 2 * k * (r - n + 1)) := fun k => by
    rw [term, ← h2']
    simp only [sub_mul, mul_sub, ← zpow_add₀ h0]
    ring_nf
  have hsum : ∑ k ∈ range (2 * r), term a n k =
      2 * (∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2)) *
        (a ^ (-((r + n + 1) ^ 2)) - a ^ (-((r + n - 1) ^ 2))) := by
    simp only [hexp, sum_sub_distrib, sum_add_distrib, hsq]
    rw [show -(((r : ℤ) - n - 1) ^ 2) =
        -(((r : ℤ) + n + 1) ^ 2) + ((4 * r : ℕ) : ℤ) * (n + 1) by push_cast; ring,
      show -(((r : ℤ) - n + 1) ^ 2) =
        -(((r : ℤ) + n - 1) ^ 2) + ((4 * r : ℕ) : ℤ) * (n - 1) by push_cast; ring, hshift, hshift]
    ring
  have htwo : (2 : K) ≠ 0 := fun h => by
    refine absurd ?_ (show a ^ (2 * (r : ℤ)) ≠ 1 from fun h' => ?_)
    · rw [h2]; linear_combination -h
    · have := ((ha.zpow_eq_one_iff_dvd _).1 h')
      have := Int.le_of_dvd (by omega) this
      push_cast at this
      omega
  refine mul_left_cancel₀ htwo ?_
  rw [← hdouble, hsum, show -(((r : ℤ) + n + 1) ^ 2) =
      -((r : ℤ) ^ 2 + n ^ 2 + 1) + -(2 * n) + 2 * r * -(n + 1) by ring,
    show -(((r : ℤ) + n - 1) ^ 2) =
      -((r : ℤ) ^ 2 + n ^ 2 + 1) + 2 * n + 2 * r * (-(n + 1) + 2) by ring]
  have e : (-1 : K) ^ (-(n + 1)) = (-1) ^ (n + 1) := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  simp only [zpow_add₀ h0, h2']
  rw [zpow_add₀ (by simp : (-1 : K) ≠ 0), e]
  norm_num
  ring

variable {A : Kˣ}

/-- The value of a trivial circle of a colour is that at the loop round no strand. -/
theorem circleWeight_eq_eval_loopEigen (A : Kˣ) (i : ℕ) :
    circleWeight A (i : ℤ) = (Chebyshev.S K (i : ℤ)).eval (loopEigen A 0) := by
  rw [circleWeight, loopEigen_eq]
  simp [zpow_neg, sub_eq_add_neg, add_comm]

/-- The twisted Kirby colour of level `2r` at the values of loops is a fixed nonzero multiple of
the inverse twists. -/
theorem exists_sum_circleWeight_twist (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ m < r - 1, ∑ i ∈ range (r - 1),
      circleWeight A (i : ℤ) * twistValue A i * (Chebyshev.S K (i : ℤ)).eval (loopEigen A m) =
        κ * (twistValue A m)⁻¹ := by
  have ha : IsPrimitiveRoot (A : K) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
  set a : K := (A : K) with ha'
  have h0 : a ≠ 0 := A.ne_zero
  have hu : ∀ l : ℕ, 0 < l → l < r → a ^ (2 * l) - (a ^ (2 * l))⁻¹ ≠ 0 := fun l hl hlr h => by
    rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ h0), ← pow_add] at h
    have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h)
    omega
  have hd : a ^ 2 - (a ^ 2)⁻¹ ≠ 0 := hu 1 one_pos (by omega)
  set G := ∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2)
  refine ⟨G * a ^ (-((r : ℤ) ^ 2 + 3)) / (a ^ 2 - (a ^ 2)⁻¹), ?_, fun m hm => ?_⟩
  · refine div_ne_zero (mul_ne_zero (fun hG => ?_) (zpow_ne_zero _ h0)) hd
    have h := gaussSum_mul_gaussSum_inv ha (by omega)
    rw [show ∑ k ∈ range (2 * r), a ^ ((k : ℤ) ^ 2) = 0 from hG, zero_mul] at h
    push_cast at h
    rcases mul_eq_zero.1 h.symm with h | h
    · have h' : a ^ (2 * r) = 1 := by
        rcases sq_eq_one_iff.1 (show (a ^ (2 * r)) ^ 2 = 1 by
          rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, ha.pow_eq_one]) with e | e
        · exact e
        · rw [e]; linear_combination -h
      have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h')
      omega
    · exact hrr h
  have hn := hu (m + 1) (by omega) (by omega)
  refine mul_right_cancel₀ (mul_ne_zero hd hn) ?_
  calc (∑ i ∈ range (r - 1), circleWeight A (i : ℤ) * twistValue A i *
        (Chebyshev.S K (i : ℤ)).eval (loopEigen A m)) *
        ((a ^ 2 - (a ^ 2)⁻¹) * (a ^ (2 * (m + 1)) - (a ^ (2 * (m + 1)))⁻¹))
      = ∑ i ∈ range (r - 1), -a⁻¹ * term a (m + 1) ((i : ℤ) + 1) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have h₁ := chebyshevS_eval_neg_add_inv_mul (u := a ^ 2) (pow_ne_zero _ h0) i
        have h₂ := chebyshevS_eval_neg_add_inv_mul (u := a ^ (2 * m + 2)) (pow_ne_zero _ h0) i
        rw [circleWeight_eq_eval_loopEigen, loopEigen_eq, loopEigen_eq, ← ha',
          show 2 * 0 + 2 = 2 from rfl, show 2 * (m + 1) = 2 * m + 2 by ring]
        calc _ = twistValue A i *
              (((Chebyshev.S K (i : ℤ)).eval (-(a ^ 2 + (a ^ 2)⁻¹)) * (a ^ 2 - (a ^ 2)⁻¹)) *
              ((Chebyshev.S K (i : ℤ)).eval (-(a ^ (2 * m + 2) + (a ^ (2 * m + 2))⁻¹)) *
                (a ^ (2 * m + 2) - (a ^ (2 * m + 2))⁻¹))) := by ring
          _ = _ := by
            have hsq : a ^ (i ^ 2 + 2 * i) = a ^ ((i + 1) ^ 2) * a⁻¹ := by
              rw [show (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 by ring, pow_succ _ (i ^ 2 + 2 * i),
                mul_inv_cancel_right₀ h0]
            have hpow : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := fun k => by push_cast; rfl
            have ht : term a (m + 1) ((i : ℤ) + 1) = (-1) ^ (i + 1) * a ^ ((i + 1) ^ 2) *
                ((a ^ 2) ^ (i + 1) - (a ^ 2)⁻¹ ^ (i + 1)) *
                ((a ^ (2 * m + 2)) ^ (i + 1) - (a ^ (2 * m + 2))⁻¹ ^ (i + 1)) := by
              simp only [term, ← hpow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_ofNat (R := ℤ),
                zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
              ring_nf
            rw [h₁, h₂, twistValue, ← ha', hsq, ht]
            have hm1 : ((-1 : K) ^ i) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
            linear_combination ((-1 : K) ^ i * a ^ ((i + 1) ^ 2) * a⁻¹ *
              ((a ^ 2) ^ (i + 1) - (a ^ 2)⁻¹ ^ (i + 1)) *
              ((a ^ (2 * m + 2)) ^ (i + 1) - (a ^ (2 * m + 2))⁻¹ ^ (i + 1))) * hm1
    _ = -a⁻¹ * (G * (-1) ^ ((m : ℤ) + 1 + 1) * a ^ (-((r : ℤ) ^ 2 + ((m : ℤ) + 1) ^ 2 + 1)) *
          (a ^ (-(2 * ((m : ℤ) + 1))) - a ^ (2 * ((m : ℤ) + 1)))) := by
        rw [← mul_sum, sum_term ha hr]
    _ = _ := by
        have e1 : (-1 : K) ^ ((m : ℤ) + 1 + 1) = (-1) ^ m := by
          rw [add_assoc, zpow_add₀ (by simp : (-1 : K) ≠ 0), zpow_natCast]
          norm_num
        have e2 : a ^ (-((r : ℤ) ^ 2 + ((m : ℤ) + 1) ^ 2 + 1)) =
            a ^ (-((r : ℤ) ^ 2 + 3)) * (a ^ (m ^ 2 + 2 * m))⁻¹ * a := by
          rw [← zpow_natCast a (m ^ 2 + 2 * m), ← zpow_neg, ← zpow_add₀ h0, ← zpow_add_one₀ h0]
          push_cast
          ring_nf
        rw [e1, e2, twistValue, ← ha', show (2 * ((m : ℤ) + 1)) = ((2 * (m + 1) : ℕ) : ℤ) by
          push_cast; rfl, zpow_neg a ((2 * (m + 1) : ℕ) : ℤ), zpow_natCast, mul_inv,
          show ((-1 : K) ^ m)⁻¹ = (-1) ^ m by rw [← inv_pow, inv_neg, inv_one]]
        generalize a ^ 2 - (a ^ 2)⁻¹ = d at hd ⊢
        field_simp
        ring

/-- At a primitive `4r`-th root of unity the Kirby colour with a turn of either sense takes at
the values of loops the values of a power of the twist polynomial, up to a nonzero factor. -/
theorem exists_twistedKirbyColour (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) :
    ∃ κ κ' : K, κ ≠ 0 ∧ κ' ≠ 0 ∧ ∀ m < r - 1,
      (∑ i ∈ range (r - 1),
          C (circleWeight A (i : ℤ) * twistValue A i) * Chebyshev.S K (i : ℤ)).eval
            (loopEigen A m) =
          (C κ * twistPolynomial A r ^ (4 * r - 1)).eval (loopEigen A m) ∧
      (∑ i ∈ range (r - 1),
          C (circleWeight A (i : ℤ) * (twistValue A i)⁻¹) * Chebyshev.S K (i : ℤ)).eval
            (loopEigen A m) =
          (C κ' * twistPolynomial A r).eval (loopEigen A m) := by
  obtain ⟨κ, hκ, h⟩ := exists_sum_circleWeight_twist hA hr hrr
  obtain ⟨κ', hκ', h'⟩ := exists_sum_circleWeight_twist (A := A⁻¹) hA.inv hr hrr
  have hw : ∀ i : ℤ, circleWeight A⁻¹ i = circleWeight A i := fun i => by
    simp only [circleWeight, inv_zpow, ← zpow_neg, neg_neg, sub_eq_add_neg, add_comm]
  have ht : ∀ i : ℕ, twistValue A⁻¹ i = (twistValue A i)⁻¹ := fun i => by
    simp [twistValue, ← inv_pow, inv_neg, inv_one, mul_comm]
  have hl : ∀ i : ℕ, loopEigen A⁻¹ i = loopEigen A i := fun i => by
    simp [loopEigen_eq, add_comm]
  refine ⟨κ, κ', hκ, hκ', fun m hm => ⟨?_, ?_⟩⟩
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_twistPolynomial hA hm]
    rw [h m hm]
    refine congrArg (κ * ·) (inv_eq_of_mul_eq_one_right ?_)
    rw [← pow_succ', show 4 * r - 1 + 1 = 4 * r by omega, twistValue, mul_pow, ← pow_mul,
      ← pow_mul, mul_comm (m ^ 2 + 2 * m), pow_mul (A : K), ← Units.val_pow_eq_pow_val,
      hA.pow_eq_one, Units.val_one, one_pow, mul_one, Even.neg_one_pow ⟨2 * r * m, by ring⟩]
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_twistPolynomial hA hm]
    have := h' m hm
    simp only [hw, ht, hl, inv_inv] at this
    exact this

end Canon.Skein

end

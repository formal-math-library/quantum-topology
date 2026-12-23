import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.Skein.Slide.Coloured
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The twist of a curve as a polynomial in the curve

At a primitive `4r`-th root of unity the values of a loop round `j ≤ r - 2` strands are the roots
of `S_(r-1)`. The polynomial with the twist of the colour `j` at the `j`-th of them, evaluated at
an element `x` killed by `S_(r-1)`, conjugates every `y` that satisfies with `x` the relations of a
punctured torus to their third curve: this is the Dehn twist along `x`.

## Main results

* `Canon.Skein.twistPolynomial`: the polynomial;
* `Canon.Skein.aeval_twistPolynomial_pow`: its value has finite order;
* `Canon.Skein.aeval_twistPolynomial_mul`: it carries the second curve to the third.
-/

noncomputable section

open Polynomial Finset

namespace Canon.Skein

open Encircling (loopEigen)
open Slide (twistValue)

variable {K : Type*} [Field K]

/-- The Chebyshev polynomial `S n` at `-(u + u⁻¹)`, with its denominator cleared. -/
theorem chebyshevS_eval_neg_add_inv_mul {u : K} (hu : u ≠ 0) (n : ℕ) :
    (Chebyshev.S K (n : ℤ)).eval (-(u + u⁻¹)) * (u - u⁻¹) =
      (-1) ^ n * (u ^ (n + 1) - u⁻¹ ^ (n + 1)) := by
  have h : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl, Chebyshev.S_add_two, eval_sub,
      eval_mul, eval_X, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, sub_mul,
      mul_assoc, ih1, ih0]
    linear_combination (-(-1 : K) ^ n * u⁻¹ ^ (n + 1) + (-1) ^ n * u ^ (n + 1)) * h

variable {A : Kˣ} {r : ℕ}

/-- The powers of a primitive `4r`-th root of unity that are one. -/
private theorem pow_eq_pow_iff (hA : IsPrimitiveRoot A (4 * r)) {m n : ℕ} :
    (A : K) ^ m = (A : K) ^ n ↔ m % (4 * r) = n % (4 * r) := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_inj_mod,
    ← hA.eq_orderOf]

/-- The value of a loop round `j` strands, in terms of a power of the parameter. -/
theorem loopEigen_eq (A : Kˣ) (j : ℕ) :
    loopEigen A j = -((A : K) ^ (2 * j + 2) + ((A : K) ^ (2 * j + 2))⁻¹) := by
  rw [loopEigen, Units.val_inv_eq_inv_val, inv_pow]
  ring

/-- The loops round at most `r - 2` strands have distinct values. -/
theorem injOn_loopEigen (hA : IsPrimitiveRoot A (4 * r)) :
    Set.InjOn (loopEigen A) (range (r - 1) : Finset ℕ) := by
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  rw [loopEigen_eq, loopEigen_eq, neg_inj] at h
  have hi0 : (A : K) ^ (2 * i + 2) ≠ 0 := pow_ne_zero _ A.ne_zero
  have hj0 : (A : K) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ A.ne_zero
  rcases mul_eq_zero.1 (show ((A : K) ^ (2 * i + 2) - (A : K) ^ (2 * j + 2)) *
      ((A : K) ^ (2 * i + 2) * (A : K) ^ (2 * j + 2) - 1) = 0 by
    field_simp at h
    linear_combination h) with h1 | h1
  · have := (pow_eq_pow_iff hA).1 (sub_eq_zero.1 h1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [sub_eq_zero, ← pow_add, ← pow_zero (A : K), pow_eq_pow_iff hA,
      Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h1
    omega

/-- The values of the loops round at most `r - 2` strands are roots of `S_(r-1)`. -/
theorem chebyshevS_eval_loopEigen (hA : IsPrimitiveRoot A (4 * r)) {j : ℕ} (hj : j < r - 1) :
    (Chebyshev.S K ((r : ℤ) - 1)).eval (loopEigen A j) = 0 := by
  have h := chebyshevS_eval_neg_add_inv_mul (pow_ne_zero (2 * j + 2) A.ne_zero) (r - 1)
  rw [← loopEigen_eq, Nat.cast_sub (by omega), Nat.cast_one, Nat.sub_add_cancel (by omega)] at h
  have h1 : ((A : K) ^ (2 * j + 2)) ^ r = (((A : K) ^ (2 * j + 2))⁻¹) ^ r := by
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_mul, ← pow_add, show (2 * j + 2) * r + (2 * j + 2) * r = 4 * r * (j + 1) by ring, pow_mul,
      ← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one, one_pow]
  rw [h1, sub_self, mul_zero] at h
  refine (mul_eq_zero.1 h).resolve_right fun h2 => ?_
  rw [sub_eq_zero, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ A.ne_zero), ← pow_add,
    ← pow_zero (A : K), pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
  omega

/-- A polynomial that vanishes at the values of the loops vanishes on what `S_(r-1)` kills. -/
theorem aeval_eq_zero_of_eval_loopEigen (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r) {Q : K[X]}
    (hQ : ∀ j < r - 1, Q.eval (loopEigen A j) = 0) {B : Type*} [Ring B] [Algebra K B] {x : B}
    (hx : aeval x (Chebyshev.S K ((r : ℤ) - 1)) = 0) : aeval x Q = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hQ
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at hx
  obtain ⟨hmon, hdeg⟩ := chebyshevS_monic_and_natDegree K n
  suffices Q %ₘ Chebyshev.S K (n : ℤ) = 0 by
    rw [← modByMonic_add_div Q (Chebyshev.S K (n : ℤ)), this, zero_add, map_mul, hx, zero_mul]
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := range n) (v := loopEigen A) ?_ ?_
    fun j hj => ?_
  · simpa using injOn_loopEigen hA
  · refine (degree_modByMonic_lt Q hmon).trans_eq ?_
    rw [card_range, degree_eq_natDegree hmon.ne_zero, hdeg]
  · rw [mem_range] at hj
    have h0 : (Chebyshev.S K (n : ℤ)).eval (loopEigen A j) = 0 := by
      simpa using chebyshevS_eval_loopEigen hA (j := j) (by simpa using hj)
    rw [modByMonic_eq_sub_mul_div Q, eval_sub, eval_mul, hQ j hj, h0, zero_mul, sub_zero]

/-- The twist of the colour `j` at the value of a loop round `j` strands, as a polynomial in the
loop. -/
def twistPolynomial (A : Kˣ) (r : ℕ) : K[X] :=
  Lagrange.interpolate (range (r - 1)) (loopEigen A) fun j => twistValue A j

/-- The twist polynomial takes the twists as values. -/
theorem eval_twistPolynomial (hA : IsPrimitiveRoot A (4 * r)) {j : ℕ} (hj : j < r - 1) :
    (twistPolynomial A r).eval (loopEigen A j) = twistValue A j :=
  Lagrange.eval_interpolate_at_node _ (injOn_loopEigen hA) (mem_range.2 hj)

variable {B : Type*} [Ring B] [Algebra K B] {x : B}

/-- The value of the twist polynomial on an element killed by `S_(r-1)` has order dividing
`4r`. -/
theorem aeval_twistPolynomial_pow (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r)
    (hx : aeval x (Chebyshev.S K ((r : ℤ) - 1)) = 0) :
    aeval x (twistPolynomial A r) ^ (4 * r) = 1 := by
  refine sub_eq_zero.1 ?_
  rw [← map_pow, ← map_one (aeval (R := K) x), ← map_sub]
  refine aeval_eq_zero_of_eval_loopEigen hA hr (fun j hj => ?_) hx
  have h1 : (A : K) ^ (4 * r) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  rw [eval_sub, eval_pow, eval_one, eval_twistPolynomial hA hj, twistValue, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm (j ^ 2 + 2 * j), pow_mul (A : K), h1, one_pow, mul_one,
    Even.neg_one_pow ⟨2 * r * j, by ring⟩, sub_self]

/-- The value at colour zero of the twist is one. -/
theorem eval_twistPolynomial_zero (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) :
    (twistPolynomial A r).eval (loopEigen A 0) = 1 := by
  rw [eval_twistPolynomial hA (by omega)]
  simp [twistValue]

/-- The twist of the next colour. -/
private theorem twistValue_succ (A : Kˣ) (j : ℕ) :
    twistValue A (j + 1) = -(A : K) ^ (2 * j + 3) * twistValue A j := by
  rw [twistValue, twistValue, show (j + 1) ^ 2 + 2 * (j + 1) = (2 * j + 3) + (j ^ 2 + 2 * j) by
    ring, pow_add, pow_succ]
  ring

/-- Only neighbouring values solve the relation of the punctured torus, and there the coefficient
of the third curve is the quotient of the twists. -/
private theorem twist_coefficient (hA : IsPrimitiveRoot A (4 * r)) {i j : ℕ} (hi : i < r - 1)
    (hj : j < r - 1) {c : K}
    (hc : (A : K) * loopEigen A i - (↑A⁻¹ : K) * loopEigen A j =
      ((A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) * c)
    (h : ((A : K) * loopEigen A j - (↑A⁻¹ : K) * loopEigen A i) * c =
      (A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) :
    twistValue A j * c = twistValue A i := by
  have ha : (A : K) ≠ 0 := A.ne_zero
  simp only [loopEigen_eq, Units.val_inv_eq_inv_val] at hc h
  have hd : (A : K) ^ 2 - (A : K)⁻¹ ^ 2 ≠ 0 := fun h0 => by
    have h4 : (A : K) ^ 4 = (A : K) ^ 0 := by
      field_simp at h0
      linear_combination h0
    rw [pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h4
    omega
  set u := (A : K) ^ (2 * i + 2) with hu
  set w := (A : K) ^ (2 * j + 2) with hw
  have hu0 : u ≠ 0 := pow_ne_zero _ ha
  have hw0 : w ≠ 0 := pow_ne_zero _ ha
  have hq : (w - u * (A : K) ^ 2) * (w * (u * (A : K) ^ 2) - 1) * (u - w * (A : K) ^ 2) *
      (u * w - (A : K) ^ 2) / (w * u * (A : K) ^ 2) ^ 2 = 0 := by
    have e : ((A : K) * -(w + w⁻¹) - (A : K)⁻¹ * -(u + u⁻¹)) *
        ((A : K) * -(u + u⁻¹) - (A : K)⁻¹ * -(w + w⁻¹)) -
          ((A : K) ^ 2 - (A : K)⁻¹ ^ 2) ^ 2 = 0 := by
      linear_combination ((A : K) * -(w + w⁻¹) - (A : K)⁻¹ * -(u + u⁻¹)) * hc +
        ((A : K) ^ 2 - (A : K)⁻¹ ^ 2) * h
    rw [← e]
    field_simp
    ring
  simp only [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff', or_assoc, hu0, hw0, ha,
    false_and, or_false] at hq
  rcases hq with hp | hp | hp | hp
  · obtain rfl : j = i + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(u * (A : K))⁻¹ := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [twistValue_succ, hc', show (A : K) ^ (2 * i + 3) = u * A by rw [hu, ← pow_succ]]
    field_simp
  · rw [hu, hw, ← pow_add, ← pow_add, ← pow_zero (A : K), pow_eq_pow_iff hA,
      Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hp
    omega
  · obtain rfl : i = j + 1 := by
      rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
      omega
    have hc' : c = -(w * (A : K)) := by
      refine mul_left_cancel₀ hd (hc.symm.trans ?_)
      rw [hp]
      field_simp
      ring
    rw [twistValue_succ, hc', show (A : K) ^ (2 * j + 3) = w * A by rw [hw, ← pow_succ]]
    ring
  · rw [hu, hw, ← pow_add, pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hp
    omega

/-- If `y`, `z` satisfy with `x` the relations of the curves of a punctured torus and `S_(r-1)`
kills `x`, the twist polynomial of `x` carries `y` to `z`. -/
theorem aeval_twistPolynomial_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hx : aeval x (Chebyshev.S K ((r : ℤ) - 1)) = 0) {y z : B}
    (h₁ : (A : K) • (x * y) - (↑A⁻¹ : K) • (y * x) = ((A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) • z)
    (h₃ : (A : K) • (z * x) - (↑A⁻¹ : K) • (x * z) = ((A : K) ^ 2 - (↑A⁻¹ : K) ^ 2) • y) :
    aeval x (twistPolynomial A r) * y = z * aeval x (twistPolynomial A r) := by
  set s := range (r - 1)
  set T := aeval x (twistPolynomial A r)
  let π : ℕ → B := fun j => aeval x (Lagrange.basis s (loopEigen A) j)
  have hinj := injOn_loopEigen hA
  have hsum : ∑ j ∈ s, π j = 1 := by
    rw [← map_sum, Lagrange.sum_basis hinj (nonempty_range_iff.2 (by omega)), map_one]
  have hbasis : ∀ {i j : ℕ}, i ∈ s → j ∈ s →
      (Lagrange.basis s (loopEigen A) i).eval (loopEigen A j) = if i = j then 1 else 0 :=
    fun {i j} hi hj => by
      split_ifs with h
      · subst h; exact Lagrange.eval_basis_self hinj hi
      · exact Lagrange.eval_basis_of_ne h hj
  have hP : ∀ (Q : K[X]) {i : ℕ}, i ∈ s →
      aeval x Q * π i = Q.eval (loopEigen A i) • π i ∧
        π i * aeval x Q = Q.eval (loopEigen A i) • π i := fun Q i hi => by
    have h : aeval x (Q * Lagrange.basis s (loopEigen A) i -
        C (Q.eval (loopEigen A i)) * Lagrange.basis s (loopEigen A) i) = 0 := by
      refine aeval_eq_zero_of_eval_loopEigen hA (by omega) (fun j hj => ?_) hx
      simp only [eval_sub, eval_mul, eval_C, hbasis hi (mem_range.2 hj)]
      split_ifs with h <;> simp [h]
    rw [map_sub, sub_eq_zero, map_mul, map_mul, aeval_C, ← Algebra.smul_def] at h
    exact ⟨h, by rw [show π i * aeval x Q = aeval x Q * π i from
      by rw [← map_mul, ← map_mul, mul_comm], h]⟩
  have hX : ∀ {i : ℕ}, i ∈ s →
      x * π i = loopEigen A i • π i ∧ π i * x = loopEigen A i • π i := fun hi => by
    simpa using hP X hi
  have hT : ∀ {i : ℕ}, i ∈ s → T * π i = twistValue A i • π i ∧
      π i * T = twistValue A i • π i := fun {i} hi => by
    simpa [T, eval_twistPolynomial hA (mem_range.1 hi)] using hP (twistPolynomial A r) hi
  suffices key : ∀ i ∈ s, ∀ j ∈ s, π i * (T * y) * π j = π i * (z * T) * π j by
    calc T * y = (∑ i ∈ s, π i) * (T * y) * ∑ j ∈ s, π j := by rw [hsum, one_mul, mul_one]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (T * y) * π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = ∑ i ∈ s, ∑ j ∈ s, π i * (z * T) * π j :=
        sum_congr rfl fun i hi => sum_congr rfl (key i hi)
      _ = (∑ i ∈ s, π i) * (z * T) * ∑ j ∈ s, π j := by rw [Finset.sum_mul, Finset.sum_mul_sum]
      _ = z * T := by rw [hsum, one_mul, mul_one]
  intro i hi j hj
  have hb : ∀ v, π i * (x * v) * π j = loopEigen A i • (π i * v * π j) ∧
      π i * (v * x) * π j = loopEigen A j • (π i * v * π j) := fun v => by
    constructor
    · rw [← mul_assoc, (hX hi).2, smul_mul_assoc, smul_mul_assoc]
    · rw [mul_assoc, mul_assoc v, (hX hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  have e₁ := congrArg (fun v => π i * v * π j) h₁
  have e₃ := congrArg (fun v => π i * v * π j) h₃
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, (hb y).1, (hb y).2, (hb z).1,
    (hb z).2, smul_smul, ← sub_smul] at e₁ e₃
  have hl : π i * (T * y) * π j = twistValue A i • (π i * y * π j) := by
    rw [← mul_assoc, (hT hi).2, smul_mul_assoc, smul_mul_assoc]
  have hr' : π i * (z * T) * π j = twistValue A j • (π i * z * π j) := by
    rw [mul_assoc, mul_assoc z, (hT hj).1, mul_smul_comm, mul_smul_comm, ← mul_assoc]
  rw [hl, hr']
  set d := (A : K) ^ 2 - (↑A⁻¹ : K) ^ 2
  have hd : d ≠ 0 := fun h0 => by
    have h4 : (A : K) ^ 4 = (A : K) ^ 0 := by
      simp only [d, Units.val_inv_eq_inv_val] at h0
      field_simp at h0
      linear_combination h0
    rw [pow_eq_pow_iff hA, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h4
    omega
  set c := d⁻¹ * ((A : K) * loopEigen A i - (↑A⁻¹ : K) * loopEigen A j)
  have hz : π i * z * π j = c • (π i * y * π j) := by
    rw [← smul_smul, e₁, inv_smul_smul₀ hd]
  rw [hz, smul_smul] at e₃ ⊢
  rcases eq_or_ne (π i * y * π j) 0 with h0 | h0
  · simp [h0]
  · congr 1
    refine (twist_coefficient hA (mem_range.1 hi) (mem_range.1 hj)
      (mul_inv_cancel_left₀ hd _).symm ?_).symm
    exact smul_left_injective K h0 e₃

/-- The elements that one element carries from one map of algebras to another form a
subalgebra, so contain what generators among them generate. -/
theorem mul_map_eq_map_mul_of_mem_adjoin {C : Type*} [Semiring C] [Algebra K C] {T : B}
    (f f' : C →ₐ[K] B) {S : Set C} (hS : ∀ y ∈ S, T * f y = f' y * T) {y : C}
    (hy : y ∈ Algebra.adjoin K S) : T * f y = f' y * T := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hS y hy
  | algebraMap a => rw [f.commutes, f'.commutes, Algebra.commutes]
  | add a b _ _ ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

end Canon.Skein

end

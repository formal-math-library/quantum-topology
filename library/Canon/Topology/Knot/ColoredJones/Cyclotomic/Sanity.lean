import Canon.Topology.Knot.ColoredJones.Cyclotomic
import Canon.Topology.Knot.ColoredJones.Partition
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

namespace ColoredJones.Cyclotomic.Sanity

/-- `[m choose k]_q = 0` for `k > m`, for the Gaussian binomial defined by the `q`-Pascal rule. -/
lemma qBinomialNat_eq_zero_of_lt (u : ℂˣ) : ∀ m k : ℕ, m < k → qBinomialNat u m k = (0 : ℂ)
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k + 1, h => by
    rw [qBinomialNat, qBinomialNat_eq_zero_of_lt u m k (by omega),
      qBinomialNat_eq_zero_of_lt u m (k + 1) (by omega), mul_zero, add_zero]

/-- The square of `s = exp(π√-1/N)` is `exp(2π√-1/N)`, a primitive `N`-th root of unity for
`N ≥ 1`. -/
lemma isPrimitiveRoot_halfRoot_sq (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot ((ColoredJones.halfRoot N : ℂ) ^ 2) N := by
  convert Complex.isPrimitiveRoot_exp N hN using 1
  rw [show (ColoredJones.halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `[n choose n]_q = 1`. -/
lemma qBinomialNat_self (u : ℂˣ) : ∀ n : ℕ, qBinomialNat u n n = (1 : ℂ)
  | 0 => rfl
  | n + 1 => by
    rw [qBinomialNat, qBinomialNat_self u n, qBinomialNat_eq_zero_of_lt u n (n + 1) (by omega),
      mul_zero, add_zero]

/-- The balanced integer `[k] = ∑_{j<k} v^{k-1-2j}` for `k ≥ 0`. -/
lemma balancedInt_natCast (v : ℂˣ) (k : ℕ) :
    balancedInt v (k : ℤ) = ∑ j ∈ Finset.range k, (v : ℂ) ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) := by
  rw [balancedInt]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Int.sign_natCast_of_ne_zero hk.ne', Int.natAbs_natCast, Int.cast_one, one_mul]
    exact Finset.sum_congr rfl fun j _ => Units.val_zpow_eq_zpow_val _ _

/-- `[n+d+1] = v^{-d} [n+1] + v^{n+1} [d]`. -/
lemma balancedInt_add (v : ℂˣ) (n d : ℕ) :
    balancedInt v ((n + d + 1 : ℕ) : ℤ) =
      (v : ℂ) ^ (-(d : ℤ)) * balancedInt v ((n + 1 : ℕ) : ℤ) +
        (v : ℂ) ^ ((n : ℤ) + 1) * balancedInt v ((d : ℕ) : ℤ) := by
  have hv : (v : ℂ) ≠ 0 := v.ne_zero
  rw [balancedInt_natCast, balancedInt_natCast, balancedInt_natCast,
    show n + d + 1 = d + (n + 1) by omega, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zpow_add₀ hv]
    congr 1
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← zpow_add₀ hv]
    congr 1
    push_cast
    ring

/-- `[n+d]! = [n]! [d]! [n+d choose n]`, with the balanced binomial
`[n+d choose n] = v^{-nd} [n+d choose n]_{v²}`. -/
lemma balancedFactorial_add (v : ℂˣ) : ∀ n d : ℕ,
    balancedFactorial v (n + d) = balancedFactorial v n * balancedFactorial v d *
      ((v : ℂ) ^ (-((n : ℤ) * d)) * qBinomialNat (v ^ 2) (n + d) n)
  | 0, d => by
    rw [zero_add, qBinomialNat]
    simp [balancedFactorial]
  | n + 1, 0 => by
    rw [add_zero, qBinomialNat_self]
    simp [balancedFactorial]
  | n + 1, d + 1 => by
    have hv : (v : ℂ) ≠ 0 := v.ne_zero
    have h1 := balancedFactorial_add v n (d + 1)
    have h2 := balancedFactorial_add v (n + 1) d
    have hF : ∀ k : ℕ, balancedFactorial v (k + 1) =
        balancedFactorial v k * balancedInt v ((k + 1 : ℕ) : ℤ) := fun k => by
      rw [balancedFactorial, Finset.prod_range_succ, ← balancedFactorial, Nat.cast_succ]
    have hsplit := balancedInt_add v n (d + 1)
    rw [show n + 1 + (d + 1) = (n + (d + 1)) + 1 by omega, hF (n + (d + 1)), hsplit,
      show qBinomialNat (v ^ 2) (n + (d + 1) + 1) (n + 1) = qBinomialNat (v ^ 2) (n + (d + 1)) n +
        (((v ^ 2) ^ (n + 1) : ℂˣ) : ℂ) * qBinomialNat (v ^ 2) (n + (d + 1)) (n + 1) from rfl,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hF n, hF d]
    rw [show n + (d + 1) = n + 1 + d by omega] at h1 ⊢
    have e1 : (v : ℂ) ^ (-(((n + 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ))) =
        (v : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) * (v : ℂ) ^ (-((n : ℤ) * ((d + 1 : ℕ) : ℤ))) := by
      rw [← zpow_add₀ hv]
      congr 1
      push_cast
      ring
    have e2 : (v : ℂ) ^ (-(((n + 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ))) * ((v : ℂ) ^ 2) ^ (n + 1) =
        (v : ℂ) ^ ((n : ℤ) + 1) * (v : ℂ) ^ (-(((n + 1 : ℕ) : ℤ) * (d : ℤ))) := by
      rw [← pow_mul, ← zpow_natCast (v : ℂ) (2 * (n + 1)), ← zpow_add₀ hv, ← zpow_add₀ hv]
      congr 1
      push_cast
      ring
    rw [hF d] at h1
    rw [hF n] at h2
    linear_combination ((v : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) * balancedInt v ((n + 1 : ℕ) : ℤ)) * h1 +
      ((v : ℂ) ^ ((n : ℤ) + 1) * balancedInt v ((d + 1 : ℕ) : ℤ)) * h2 -
      (balancedFactorial v n * balancedInt v ((n + 1 : ℕ) : ℤ) * balancedFactorial v d *
        balancedInt v ((d + 1 : ℕ) : ℤ) * qBinomialNat (v ^ 2) (n + 1 + d) n) * e1 -
      (balancedFactorial v n * balancedInt v ((n + 1 : ℕ) : ℤ) * balancedFactorial v d *
        balancedInt v ((d + 1 : ℕ) : ℤ) * qBinomialNat (v ^ 2) (n + 1 + d) (n + 1)) * e2

/-- `[m] (v - v⁻¹) = v^m - v^{-m}` for the balanced integer `[m]`, `m ≥ 0`, at a unit `v` of `ℂ`. -/
lemma balancedInt_mul_sub_inv (v : ℂˣ) (m : ℕ) :
    balancedInt v (m : ℤ) * ((v : ℂ) - (v : ℂ)⁻¹) = (v : ℂ) ^ m - ((v : ℂ)⁻¹) ^ m := by
  have hv : (v : ℂ) ≠ 0 := v.ne_zero
  rw [balancedInt]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Int.sign_natCast_of_ne_zero hm.ne', Int.natAbs_natCast, Int.cast_one, one_mul, Finset.sum_mul]
  have hf : ∀ k ∈ Finset.range m,
      ((v ^ ((m : ℤ) - 1 - 2 * k) : ℂˣ) : ℂ) * ((v : ℂ) - (v : ℂ)⁻¹) =
        (v : ℂ) ^ ((m : ℤ) - 2 * (k : ℕ)) - (v : ℂ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    rw [Units.val_zpow_eq_zpow_val, mul_sub, ← zpow_add_one₀ hv, ← zpow_sub_one₀ hv]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hf,
    Finset.sum_range_sub' (fun k : ℕ => (v : ℂ) ^ ((m : ℤ) - 2 * (k : ℤ))) m]
  simp only [Nat.cast_zero, mul_zero, sub_zero, zpow_natCast]
  rw [show (m : ℤ) - 2 * m = -(m : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]

/-- `(v - v⁻¹)^n [i+n]! = [i]! ∏_{t<n} (v^{i+1+t} - v^{-(i+1+t)})`. -/
lemma sub_inv_pow_mul_balancedFactorial (v : ℂˣ) (i : ℕ) : ∀ n : ℕ,
    ((v : ℂ) - (v : ℂ)⁻¹) ^ n * balancedFactorial v (i + n) = balancedFactorial v i *
      ∏ t ∈ Finset.range n, ((v : ℂ) ^ (i + 1 + t) - ((v : ℂ)⁻¹) ^ (i + 1 + t))
  | 0 => by rw [pow_zero, one_mul, add_zero, Finset.prod_range_zero, mul_one]
  | n + 1 => by
    have ih := sub_inv_pow_mul_balancedFactorial v i n
    have hF : balancedFactorial v (i + (n + 1)) =
        balancedFactorial v (i + n) * balancedInt v ((i + 1 + n : ℕ) : ℤ) := by
      rw [← add_assoc, balancedFactorial, Finset.prod_range_succ, ← balancedFactorial,
        show ((i + n : ℕ) : ℤ) + 1 = ((i + 1 + n : ℕ) : ℤ) by push_cast; ring]
    have hk := balancedInt_mul_sub_inv v (i + 1 + n)
    rw [Finset.prod_range_succ, hF, ← hk]
    linear_combination (balancedInt v ((i + 1 + n : ℕ) : ℤ) * ((v : ℂ) - (v : ℂ)⁻¹)) * ih

/-- `∏_{t<n} (v^{i+1+t} - v^{-(i+1+t)}) v^{n(i+1) + n(n-1)/2} = ∏_{t<n} (X q^t - 1)` with
`X = v^{2(i+1)}` and `q = v²`. -/
lemma prod_sub_inv_mul_pow (v : ℂˣ) (i : ℕ) : ∀ n : ℕ,
    (∏ t ∈ Finset.range n, ((v : ℂ) ^ (i + 1 + t) - ((v : ℂ)⁻¹) ^ (i + 1 + t))) *
        (v : ℂ) ^ (n * (i + 1) + n.choose 2) =
      ∏ t ∈ Finset.range n, ((v : ℂ) ^ (2 * (i + 1)) * ((v : ℂ) ^ 2) ^ t - 1)
  | 0 => by simp
  | n + 1 => by
    have hv : (v : ℂ) ≠ 0 := v.ne_zero
    have ih := prod_sub_inv_mul_pow v i n
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have e : ((v : ℂ) ^ (i + 1 + n) - ((v : ℂ)⁻¹) ^ (i + 1 + n)) * (v : ℂ) ^ (i + 1 + n) =
        (v : ℂ) ^ (2 * (i + 1)) * ((v : ℂ) ^ 2) ^ n - 1 := by
      have h1 : ((v : ℂ)⁻¹) ^ (i + 1 + n) * (v : ℂ) ^ (i + 1 + n) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hv, one_pow]
      rw [sub_mul, h1]
      ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih, ← e, hc,
      show (n + 1) * (i + 1) + (n.choose 2 + n) = (n * (i + 1) + n.choose 2) + (i + 1 + n) by ring,
      pow_add]
    ring

/-- The terminating `q`-Chu–Vandermonde sum
`∑_{n≤m} [m choose n]_q q^{n(n+1)/2 - nm} ∏_{t<n} (X q^t - 1) = X^m`, by induction on `m` with the
`q`-Pascal rule. -/
lemma sum_qBinomialNat_mul_prod (u : ℂˣ) : ∀ (m : ℕ) (X : ℂ),
    ∑ n ∈ Finset.range (m + 1), qBinomialNat u m n * (u : ℂ) ^ ((n + 1).choose 2) *
        ((u : ℂ)⁻¹) ^ (n * m) * ∏ t ∈ Finset.range n, (X * (u : ℂ) ^ t - 1) = X ^ m
  | 0, X => by simp [qBinomialNat]
  | m + 1, X => by
    have hu : (u : ℂ) ≠ 0 := u.ne_zero
    have ih1 := sum_qBinomialNat_mul_prod u m X
    have ih2 := sum_qBinomialNat_mul_prod u m ((u : ℂ) * X)
    set a : ℕ → ℂ := fun n => qBinomialNat u m n * (u : ℂ) ^ ((n + 1).choose 2) *
      ((u : ℂ)⁻¹) ^ (n * m) * ∏ t ∈ Finset.range n, (X * (u : ℂ) ^ t - 1) with ha
    set b : ℕ → ℂ := fun n => qBinomialNat u m n * (u : ℂ) ^ ((n + 1).choose 2) *
      ((u : ℂ)⁻¹) ^ (n * m) * ∏ t ∈ Finset.range n, ((u : ℂ) * X * (u : ℂ) ^ t - 1) with hb
    have hstep : ∀ n : ℕ, qBinomialNat u (m + 1) (n + 1) * (u : ℂ) ^ ((n + 1 + 1).choose 2) *
        ((u : ℂ)⁻¹) ^ ((n + 1) * (m + 1)) * ∏ t ∈ Finset.range (n + 1), (X * (u : ℂ) ^ t - 1) =
          ((u : ℂ)⁻¹) ^ m * (X - 1) * b n + a (n + 1) := by
      intro n
      have hc : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      have hP : ∏ t ∈ Finset.range (n + 1), (X * (u : ℂ) ^ t - 1) =
          (X - 1) * ∏ t ∈ Finset.range n, ((u : ℂ) * X * (u : ℂ) ^ t - 1) := by
        rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [pow_succ]
        ring
      have hinv : ∀ k : ℕ, (u : ℂ) ^ k * ((u : ℂ)⁻¹) ^ k = 1 := fun k => by
        rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
      have e1 : (u : ℂ) ^ ((n + 1).choose 2 + (n + 1)) * ((u : ℂ)⁻¹) ^ ((n + 1) * (m + 1)) =
          ((u : ℂ)⁻¹) ^ m * ((u : ℂ) ^ ((n + 1).choose 2) * ((u : ℂ)⁻¹) ^ (n * m)) := by
        rw [show (n + 1) * (m + 1) = (n + 1) + (m + n * m) by ring, pow_add, pow_add, pow_add]
        linear_combination ((u : ℂ) ^ ((n + 1).choose 2) * ((u : ℂ)⁻¹) ^ m *
          ((u : ℂ)⁻¹) ^ (n * m)) * hinv (n + 1)
      have e2 : (u : ℂ) ^ (n + 1) * ((u : ℂ)⁻¹) ^ ((n + 1) * (m + 1)) =
          ((u : ℂ)⁻¹) ^ ((n + 1) * m) := by
        rw [show (n + 1) * (m + 1) = (n + 1) + (n + 1) * m by ring, pow_add ((u : ℂ)⁻¹)]
        linear_combination (((u : ℂ)⁻¹) ^ ((n + 1) * m)) * hinv (n + 1)
      rw [show qBinomialNat u (m + 1) (n + 1) = qBinomialNat u m n +
        ((u ^ (n + 1) : ℂˣ) : ℂ) * qBinomialNat u m (n + 1) from rfl, Units.val_pow_eq_pow_val]
      simp only [ha, hb]
      rw [hP, hc]
      linear_combination (qBinomialNat u m n * ((X - 1) *
          ∏ t ∈ Finset.range n, ((u : ℂ) * X * (u : ℂ) ^ t - 1))) * e1 +
        (qBinomialNat u m (n + 1) * (u : ℂ) ^ ((n + 1).choose 2 + (n + 1)) * ((X - 1) *
          ∏ t ∈ Finset.range n, ((u : ℂ) * X * (u : ℂ) ^ t - 1))) * e2
    have ha0 : a 0 = 1 := by simp [ha, qBinomialNat]
    have hlast : a (m + 1) = 0 := by
      simp only [ha]
      rw [qBinomialNat_eq_zero_of_lt u m (m + 1) (Nat.lt_succ_self m), zero_mul, zero_mul, zero_mul]
    have hsum : ∑ n ∈ Finset.range (m + 1), a (n + 1) + a 0 = X ^ m := by
      rw [← Finset.sum_range_succ' a (m + 1), Finset.sum_range_succ, hlast, add_zero, ih1]
    have h0 : qBinomialNat u (m + 1) 0 * (u : ℂ) ^ ((0 + 1).choose 2) *
        ((u : ℂ)⁻¹) ^ (0 * (m + 1)) * ∏ t ∈ Finset.range 0, (X * (u : ℂ) ^ t - 1) = a 0 := by
      rw [ha0]
      simp [qBinomialNat]
    have hinv : ((u : ℂ)⁻¹) ^ m * (u : ℂ) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hu, one_pow]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun n _ => hstep n, Finset.sum_add_distrib,
      ← Finset.mul_sum, ih2, h0, add_assoc, hsum, mul_pow]
    linear_combination ((X - 1) * X ^ m) * hinv

/-- `[m] ≠ 0` at `s = exp(π√-1/N)` for `0 < m < N`: otherwise `s^{2m} = 1`, and `N` would divide
`m`. -/
lemma balancedInt_halfRoot_ne_zero (N m : ℕ) (h0 : 0 < m) (hm : m < N) :
    balancedInt (ColoredJones.halfRoot N) (m : ℤ) ≠ (0 : ℂ) := by
  intro h
  have hs : ((ColoredJones.halfRoot N : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have key := balancedInt_mul_sub_inv (ColoredJones.halfRoot N) m
  rw [h, zero_mul] at key
  have h2 : (ColoredJones.halfRoot N : ℂ) ^ m = ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ m :=
    sub_eq_zero.1 key.symm
  have h1 : ((ColoredJones.halfRoot N : ℂ) ^ 2) ^ m = 1 := by
    calc ((ColoredJones.halfRoot N : ℂ) ^ 2) ^ m
        = (ColoredJones.halfRoot N : ℂ) ^ m * (ColoredJones.halfRoot N : ℂ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul, sq]
      _ = (ColoredJones.halfRoot N : ℂ) ^ m * ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ m := by
          rw [← h2]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  have hdvd := ((isPrimitiveRoot_halfRoot_sq N (by omega)).pow_eq_one_iff_dvd m).1 h1
  exact absurd (Nat.le_of_dvd h0 hdvd) (by omega)

/-- `[k]! ≠ 0` at `s = exp(π√-1/N)` for `k < N`. -/
lemma balancedFactorial_halfRoot_ne_zero (N k : ℕ) (hk : k < N) :
    balancedFactorial (ColoredJones.halfRoot N) k ≠ (0 : ℂ) := by
  rw [balancedFactorial, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have h := balancedInt_halfRoot_ne_zero N (j + 1) (by omega) (by omega)
  rwa [Nat.cast_succ] at h

/-- `2 [n+1 choose 2] = n (n + 1)`. -/
lemma two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    ring

/-- The partial-trace sum of the diagonal coefficients of `R_J`, without the common power of `s`:
for `i + m + 1 = N`, `∑_{n≤m} (s - s⁻¹)^n [i+n]! [m]! / ([n]! [i]! [m-n]!) s^{n(i-m+2) + n(n-1)/2} =
s^{2m(i+1)}`. -/
lemma sum_diag_coeff (N i m : ℕ) (h : i + m + 1 = N) :
    ∑ n ∈ Finset.range (m + 1),
      (((ColoredJones.halfRoot N : ℂ) - (ColoredJones.halfRoot N : ℂ)⁻¹) ^ n *
        balancedFactorial (ColoredJones.halfRoot N) (i + n) *
        balancedFactorial (ColoredJones.halfRoot N) m /
        (balancedFactorial (ColoredJones.halfRoot N) n *
          balancedFactorial (ColoredJones.halfRoot N) i *
          balancedFactorial (ColoredJones.halfRoot N) (m - n))) *
        ((ColoredJones.halfRoot N : ℂ) ^ (n * (i + 2) + n.choose 2) *
          ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * m)) =
      (ColoredJones.halfRoot N : ℂ) ^ (2 * m * (i + 1)) := by
  have hs : ((ColoredJones.halfRoot N : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hval : ((ColoredJones.halfRoot N ^ 2 : ℂˣ) : ℂ) = (ColoredJones.halfRoot N : ℂ) ^ 2 :=
    Units.val_pow_eq_pow_val _ _
  have key := sum_qBinomialNat_mul_prod (ColoredJones.halfRoot N ^ 2) m
    ((ColoredJones.halfRoot N : ℂ) ^ (2 * (i + 1)))
  rw [hval] at key
  rw [show (ColoredJones.halfRoot N : ℂ) ^ (2 * m * (i + 1)) =
    ((ColoredJones.halfRoot N : ℂ) ^ (2 * (i + 1))) ^ m by rw [← pow_mul]; congr 1; ring, ← key]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hFn := balancedFactorial_halfRoot_ne_zero N n (by omega)
  have hFi := balancedFactorial_halfRoot_ne_zero N i (by omega)
  have hFd := balancedFactorial_halfRoot_ne_zero N d (by omega)
  have h3 := balancedFactorial_add (ColoredJones.halfRoot N) n d
  have h4 := sub_inv_pow_mul_balancedFactorial (ColoredJones.halfRoot N) i n
  have h5 := prod_sub_inv_mul_pow (ColoredJones.halfRoot N) i n
  have e : (ColoredJones.halfRoot N : ℂ) ^ (-((n : ℤ) * d)) *
      ((ColoredJones.halfRoot N : ℂ) ^ (n * (i + 2) + n.choose 2) *
        ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * (n + d))) =
      ((ColoredJones.halfRoot N : ℂ) ^ 2) ^ ((n + 1).choose 2) *
        (((ColoredJones.halfRoot N : ℂ) ^ 2)⁻¹) ^ (n * (n + d)) *
        (ColoredJones.halfRoot N : ℂ) ^ (n * (i + 1) + n.choose 2) := by
    have h2c : ((2 * (n + 1).choose 2 : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) := by
      rw [two_mul_choose_two]
    have a1 : (ColoredJones.halfRoot N : ℂ) ^ (n * (i + 2) + n.choose 2) =
        (ColoredJones.halfRoot N : ℂ) ^ (((n * (i + 2) + n.choose 2 : ℕ) : ℤ)) :=
      (zpow_natCast _ _).symm
    have a2 : ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * (n + d)) =
        (ColoredJones.halfRoot N : ℂ) ^ (-((n * (n + d) : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have b1 : ((ColoredJones.halfRoot N : ℂ) ^ 2) ^ ((n + 1).choose 2) =
        (ColoredJones.halfRoot N : ℂ) ^ (((2 * (n + 1).choose 2 : ℕ) : ℤ)) := by
      rw [zpow_natCast, pow_mul]
    have b2 : (((ColoredJones.halfRoot N : ℂ) ^ 2)⁻¹) ^ (n * (n + d)) =
        (ColoredJones.halfRoot N : ℂ) ^ (-((2 * (n * (n + d)) : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    have b3 : (ColoredJones.halfRoot N : ℂ) ^ (n * (i + 1) + n.choose 2) =
        (ColoredJones.halfRoot N : ℂ) ^ (((n * (i + 1) + n.choose 2 : ℕ) : ℤ)) :=
      (zpow_natCast _ _).symm
    rw [a1, a2, b1, b2, b3, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 1
    push_cast at h2c ⊢
    linear_combination (-1 : ℤ) * h2c
  have hL : ((ColoredJones.halfRoot N : ℂ) - (ColoredJones.halfRoot N : ℂ)⁻¹) ^ n *
      balancedFactorial (ColoredJones.halfRoot N) (i + n) *
      balancedFactorial (ColoredJones.halfRoot N) (n + d) /
      (balancedFactorial (ColoredJones.halfRoot N) n *
        balancedFactorial (ColoredJones.halfRoot N) i *
        balancedFactorial (ColoredJones.halfRoot N) d) =
      (∏ t ∈ Finset.range n, ((ColoredJones.halfRoot N : ℂ) ^ (i + 1 + t) -
        ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (i + 1 + t))) *
      ((ColoredJones.halfRoot N : ℂ) ^ (-((n : ℤ) * d)) *
        qBinomialNat (ColoredJones.halfRoot N ^ 2) (n + d) n) := by
    rw [h4, h3, div_eq_iff (mul_ne_zero (mul_ne_zero hFn hFi) hFd)]
    ring
  rw [hL, ← h5]
  linear_combination ((∏ t ∈ Finset.range n, ((ColoredJones.halfRoot N : ℂ) ^ (i + 1 + t) -
      ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (i + 1 + t))) *
    qBinomialNat (ColoredJones.halfRoot N ^ 2) (n + d) n) * e

/-- `s^{a+b} = s^a s^b` for the complex powers `sPow N` of `s = exp(π√-1/N)`. -/
lemma sPow_add (N : ℕ) (a b : ℂ) : AkutsuDeguchiOhtsuki.sPow N (a + b) =
    AkutsuDeguchiOhtsuki.sPow N a * AkutsuDeguchiOhtsuki.sPow N b := by
  rw [AkutsuDeguchiOhtsuki.sPow, AkutsuDeguchiOhtsuki.sPow, AkutsuDeguchiOhtsuki.sPow,
    ← Complex.exp_add]
  congr 1
  ring

/-- The integer powers of `s = halfRoot N` are the values of `sPow N` at integers. -/
lemma halfRoot_zpow (N : ℕ) (k : ℤ) :
    (ColoredJones.halfRoot N : ℂ) ^ k = AkutsuDeguchiOhtsuki.sPow N (k : ℂ) := by
  rw [show (ColoredJones.halfRoot N : ℂ) = Complex.exp (1 * Real.pi * Complex.I / N) from rfl,
    ← Complex.exp_int_mul, AkutsuDeguchiOhtsuki.sPow]
  congr 1
  ring

/-- The summand `(R_J)^{ij}_{kj} s^{2j-N+1}` of the partial trace of `R_J (id ⊗ μ_J)` over the
second factor, `μ_J = diag(s^{2j-N+1})`, with natural numbers `i, k, j` for the indices. -/
noncomputable def jonesTraceTerm (N i k j : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (min (N - 1 - i) j + 1),
    (if j = i + n then 1 else 0) * (if k = j - n then 1 else 0) *
      (((ColoredJones.halfRoot N : ℂ) - (ColoredJones.halfRoot N : ℂ)⁻¹) ^ n *
        balancedFactorial (ColoredJones.halfRoot N) (i + n) *
        balancedFactorial (ColoredJones.halfRoot N) (N - 1 + n - j) /
        (balancedFactorial (ColoredJones.halfRoot N) n *
          balancedFactorial (ColoredJones.halfRoot N) i *
          balancedFactorial (ColoredJones.halfRoot N) (N - 1 - j))) *
      AkutsuDeguchiOhtsuki.sPow N
        (2 * ((i : ℂ) - ((N : ℂ) - 1) / 2) * ((j : ℂ) - ((N : ℂ) - 1) / 2) -
          n * ((i : ℂ) - j) - n * (n + 1) / 2)) *
    (ColoredJones.halfRoot N : ℂ) ^ (2 * (j : ℤ) - (N : ℤ) + 1)

/-- Off the diagonal, `k ≠ i`, the entry `(R_J)^{ij}_{kj}` vanishes. -/
lemma jonesTraceTerm_of_ne (N i k j : ℕ) (hik : k ≠ i) : jonesTraceTerm N i k j = 0 := by
  rw [jonesTraceTerm, Finset.sum_eq_zero, zero_mul]
  intro n _
  by_cases hj : j = i + n
  · rw [if_neg (by omega : ¬k = j - n), mul_zero, zero_mul, zero_mul]
  · rw [if_neg hj, zero_mul, zero_mul, zero_mul]

/-- Below the diagonal, `j < i`, the entry `(R_J)^{ij}_{ij}` vanishes. -/
lemma jonesTraceTerm_of_lt (N i j : ℕ) (hj : j < i) : jonesTraceTerm N i i j = 0 := by
  rw [jonesTraceTerm, Finset.sum_eq_zero, zero_mul]
  intro n _
  rw [if_neg (by omega : ¬j = i + n), zero_mul, zero_mul, zero_mul]

/-- The diagonal entry `(R_J)^{ij}_{ij} s^{2j-N+1}` at `j = i + n`, `n ≤ m = N - 1 - i`: the single
term `n` of its sum, with the power of `s` split as
`s^{(i-m)²/2 + (i-m)} s^{n(i-m+2) + n(n-1)/2}`. -/
lemma jonesTraceTerm_diag (N i m n : ℕ) (h : i + m + 1 = N) (hn : n ≤ m) :
    jonesTraceTerm N i i (i + n) =
      AkutsuDeguchiOhtsuki.sPow N (((i : ℂ) - m) ^ 2 / 2 + ((i : ℂ) - m)) *
        ((((ColoredJones.halfRoot N : ℂ) - (ColoredJones.halfRoot N : ℂ)⁻¹) ^ n *
          balancedFactorial (ColoredJones.halfRoot N) (i + n) *
          balancedFactorial (ColoredJones.halfRoot N) m /
          (balancedFactorial (ColoredJones.halfRoot N) n *
            balancedFactorial (ColoredJones.halfRoot N) i *
            balancedFactorial (ColoredJones.halfRoot N) (m - n))) *
          ((ColoredJones.halfRoot N : ℂ) ^ (n * (i + 2) + n.choose 2) *
            ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * m))) := by
  have hN : (N : ℂ) = (i : ℂ) + m + 1 := by
    rw [← h]
    push_cast
    ring
  have hph : AkutsuDeguchiOhtsuki.sPow N
        (2 * ((i : ℂ) - ((N : ℂ) - 1) / 2) * (((i + n : ℕ) : ℂ) - ((N : ℂ) - 1) / 2) -
          n * ((i : ℂ) - ((i + n : ℕ) : ℂ)) - n * (n + 1) / 2) *
      (ColoredJones.halfRoot N : ℂ) ^ (2 * ((i + n : ℕ) : ℤ) - (N : ℤ) + 1) =
      AkutsuDeguchiOhtsuki.sPow N (((i : ℂ) - m) ^ 2 / 2 + ((i : ℂ) - m)) *
        ((ColoredJones.halfRoot N : ℂ) ^ (n * (i + 2) + n.choose 2) *
          ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * m)) := by
    rw [← zpow_natCast (ColoredJones.halfRoot N : ℂ) (n * (i + 2) + n.choose 2),
      show ((ColoredJones.halfRoot N : ℂ)⁻¹) ^ (n * m) =
        (ColoredJones.halfRoot N : ℂ) ^ (-((n * m : ℕ) : ℤ)) by
          rw [zpow_neg, zpow_natCast, inv_pow],
      halfRoot_zpow, halfRoot_zpow, halfRoot_zpow, ← sPow_add, ← sPow_add, ← sPow_add]
    congr 1
    push_cast [Nat.cast_choose_two]
    rw [hN]
    ring
  rw [jonesTraceTerm, Finset.sum_eq_single n]
  · rw [if_pos rfl, if_pos (by omega : i = i + n - n), one_mul, one_mul,
      show N - 1 + n - (i + n) = m by omega, show N - 1 - (i + n) = m - n by omega]
    linear_combination (((ColoredJones.halfRoot N : ℂ) - (ColoredJones.halfRoot N : ℂ)⁻¹) ^ n *
      balancedFactorial (ColoredJones.halfRoot N) (i + n) *
      balancedFactorial (ColoredJones.halfRoot N) m /
      (balancedFactorial (ColoredJones.halfRoot N) n *
        balancedFactorial (ColoredJones.halfRoot N) i *
        balancedFactorial (ColoredJones.halfRoot N) (m - n))) * hph
  · intro b _ hb
    rw [if_neg (by omega : ¬i + n = i + b), zero_mul, zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.2 (by omega)) hnot

/-- The partial trace on the diagonal, as a sum over natural numbers:
`∑_{j<N} (R_J)^{ij}_{ij} s^{2j-N+1} = s^{(N²-1)/2}` for `i < N`. -/
lemma sum_jonesTraceTerm (N i m : ℕ) (h : i + m + 1 = N) :
    ∑ j ∈ Finset.range N, jonesTraceTerm N i i j =
      AkutsuDeguchiOhtsuki.sPow N (((N : ℂ) ^ 2 - 1) / 2) := by
  have hN : (N : ℂ) = (i : ℂ) + m + 1 := by
    rw [← h]
    push_cast
    ring
  rw [show Finset.range N = Finset.range (i + (m + 1)) by rw [← h, add_assoc],
    Finset.sum_range_add, Finset.sum_eq_zero fun j hj =>
      jonesTraceTerm_of_lt N i j (Finset.mem_range.1 hj), zero_add,
    Finset.sum_congr rfl fun n hn =>
      jonesTraceTerm_diag N i m n h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)),
    ← Finset.mul_sum, sum_diag_coeff N i m h,
    ← zpow_natCast (ColoredJones.halfRoot N : ℂ) (2 * m * (i + 1)), halfRoot_zpow, ← sPow_add]
  congr 1
  push_cast
  rw [hN]
  ring

/-- The enhancement (Markov) property of the Jones Ř-matrix at every level `N`: with
`μ_J = diag(s^{2j-N+1})`, the partial trace of `R_J (id ⊗ μ_J)` over the second factor is the
identity times the twist `s^{(N²-1)/2}` of the `N`-dimensional representation,
`∑_j (R_J)^{ij}_{kj} s^{2j-N+1} = δ_{ik} s^{(N²-1)/2}`, which tests `ColoredJones.jonesRMatrix` (its
quantum factorials, which are all `1` for `N ≤ 3`, the powers of `s - s⁻¹` and the exponent of `s`)
at every `N`. -/
theorem jonesRMatrix_partialTrace (N : ℕ) (i k : Fin N) :
    ∑ j : Fin N, ColoredJones.jonesRMatrix N (i, j) (k, j) *
        (ColoredJones.halfRoot N : ℂ) ^ (2 * ((j : ℕ) : ℤ) - (N : ℤ) + 1) =
      if i = k then AkutsuDeguchiOhtsuki.sPow N (((N : ℂ) ^ 2 - 1) / 2) else 0 := by
  have hterm : ∀ j : Fin N, ColoredJones.jonesRMatrix N (i, j) (k, j) *
      (ColoredJones.halfRoot N : ℂ) ^ (2 * ((j : ℕ) : ℤ) - (N : ℤ) + 1) =
        jonesTraceTerm N i k j := fun j => rfl
  rw [Finset.sum_congr rfl fun j _ => hterm j,
    Fin.sum_univ_eq_sum_range (fun j => jonesTraceTerm N i k j) N]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    exact sum_jonesTraceTerm N i (N - 1 - i) (by have := i.isLt; omega)
  · rw [if_neg hik]
    exact Finset.sum_eq_zero fun j _ =>
      jonesTraceTerm_of_ne N i k j fun h => hik (Fin.ext h.symm)

end ColoredJones.Cyclotomic.Sanity

noncomputable section

open Finset TensorProduct Polynomial

namespace ColoredJones.Cyclotomic.Sanity

open ColoredJones QuantumSl2

/-- `s = exp(π√-1/2) = i` at `N = 2`. -/
theorem halfRoot_two : (halfRoot 2 : ℂ) = Complex.I := by
  rw [show (halfRoot 2 : ℂ) = Complex.exp (1 * Real.pi * Complex.I / (2 : ℕ)) from rfl]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- At `N = 2` (`s = i`), `μ_J = diag(s^{-1}, s) = diag(-i, i)`. Catches the exponent
`2i - N - 1` or `2i` (no centring), `s` replaced by `q = s²`, and the order of the diagonal.
Catalogue: qt-def-enhancement-matrix-j-for-the-jones-matrix. -/
theorem jonesEnhancementMatrix_two :
    jonesEnhancementMatrix 2 = Matrix.diagonal ![-Complex.I, Complex.I] := by
  unfold jonesEnhancementMatrix
  congr 1
  funext i
  fin_cases i <;> simp [halfRoot_two, Complex.inv_I]

/-- The sum of exponents `∑_{i<M} (2i - N + 1)`. -/
theorem sum_exponent (M N : ℕ) :
    ∑ i ∈ range M, (2 * (i : ℤ) - N + 1) = (M : ℤ) * (M - 1) - M * N + M := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Products of integer powers of a unit. -/
theorem prod_units_zpow {ι : Type*} (s : Finset ι) (u : ℂˣ) (e : ι → ℤ) :
    ∏ i ∈ s, u ^ e i = u ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add]

/-- Characterisation: `det μ_J = 1` for every `N` (the exponents `2i - N + 1` are symmetric about
`0`). Catches the exponent `2i - N - 1`, `2i`, or `2i + N - 1` (uncentred weights).
Catalogue: qt-def-enhancement-matrix-j-for-the-jones-matrix. -/
theorem det_jonesEnhancementMatrix (N : ℕ) : (jonesEnhancementMatrix N).det = 1 := by
  rw [jonesEnhancementMatrix, Matrix.det_diagonal, ← Units.coe_prod, prod_units_zpow,
    Fin.sum_univ_eq_sum_range (fun i => 2 * (i : ℤ) - N + 1) N, sum_exponent]
  rw [show (N : ℤ) * (N - 1) - N * N + N = 0 by ring, zpow_zero, Units.val_one]

/-- At `N = 2` the scalars of `S_J` are `α = s^{(N²-1)/2} = s^{3/2} = exp(3π√-1/4)` and
`β = 1`. Catches the printed `s^{N²-1}` (which is `i³ = -i` at `N = 2`), `s^{-(N²-1)/2}`,
`s^{(N²+1)/2}`, `q^{(N²-1)/2}` and swapped `α, β`.
Catalogue: qt-con-enhanced-yang-baxter-operator-sj-built-from-the-jones-matrix. -/
theorem jonesYangBaxterQuadruple_two_scalars :
    ((jonesYangBaxterQuadruple 2).2.2.1 : ℂ) = Complex.exp (3 * Real.pi * Complex.I / 4) ∧
      (jonesYangBaxterQuadruple 2).2.2.2 = 1 := by
  refine ⟨?_, rfl⟩
  show Complex.exp ((((2 : ℕ) : ℂ) ^ 2 - 1) / 2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = _
  congr 1
  push_cast
  ring

/-- At `N = 2` the enhancement of `S_J` sends `e_1` to `s e_1 = i e_1` (and is not the
identity or `μ_J⁻¹`). Catches `μ = id`, `μ = μ_J⁻¹`, and the transposed index convention.
Catalogue: qt-con-enhanced-yang-baxter-operator-sj-built-from-the-jones-matrix. -/
theorem jonesYangBaxterQuadruple_two_mu :
    (jonesYangBaxterQuadruple 2).2.1 (Pi.single 1 1) = Complex.I • Pi.single 1 1 := by
  simp only [jonesYangBaxterQuadruple, jonesEnhancementMatrix_two, Matrix.toLin'_apply]
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

/-- At `N = 2` the Ř-matrix of `S_J` sends `e_0 ⊗ e_0` to `s^{1/2} e_0 ⊗ e_0`
(`(R_J)^{00}_{00} = s^{2((N-1)/2)²}`), as MM's formula gives. Catches `R = R_J⁻¹` (eigenvalue
`s^{-1/2}`), the identity, Kashaev's `R_K` or the transformed `R̃_J` in place of `R_J`.
Catalogue: qt-con-enhanced-yang-baxter-operator-sj-built-from-the-jones-matrix. -/
theorem jonesYangBaxterQuadruple_two_R :
    (jonesYangBaxterQuadruple 2).1 ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) •
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
  have f0 : balancedFactorial (halfRoot 2) 0 = (1 : ℂ) := by simp [balancedFactorial]
  have f1 : balancedFactorial (halfRoot 2) 1 = (1 : ℂ) := by
    simp [balancedFactorial, balancedInt]
  have h00 : jonesRMatrix 2 (0, 0) (0, 0) = AkutsuDeguchiOhtsuki.sPow 2 (1 / 2) := by
    simp [jonesRMatrix, f0, f1]
    norm_num
  have h01 : jonesRMatrix 2 (0, 1) (0, 0) = 0 := by simp [jonesRMatrix, sum_range_succ]
  have h10 : jonesRMatrix 2 (1, 0) (0, 0) = 0 := by simp [jonesRMatrix, sum_range_succ]
  have h11 : jonesRMatrix 2 (1, 1) (0, 0) = 0 := by simp [jonesRMatrix, sum_range_succ]
  have hb : (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) =
      ((Pi.basisFun ℂ (Fin 2)).tensorProduct (Pi.basisFun ℂ (Fin 2))) (0, 0) := by simp
  rw [hb, jonesYangBaxterQuadruple]
  simp only
  rw [Matrix.toLin_self, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, zero_smul, add_zero]

/-- Characterisation: the trace condition of an enhanced Yang–Baxter operator, entrywise, for the
entries of `S_J` at every `N`: `∑_j (R_J)^{ij}_{kj} (μ_J)^j_j = δ_{ik} α β`, with `α`, `β` the two
units of `jonesYangBaxterQuadruple N` (so `α β = s^{(N²-1)/2}`). Catches the printed scalar
`s^{N²-1}` (as we formalise it, the identity then fails in Lean for every `N ≥ 2`) and the inverse scalar.
Catalogue: qt-con-enhanced-yang-baxter-operator-sj-built-from-the-jones-matrix. -/
theorem jonesYangBaxterQuadruple_trace (N : ℕ) (i k : Fin N) :
    ∑ j : Fin N, jonesRMatrix N (i, j) (k, j) * jonesEnhancementMatrix N j j =
      if i = k then
        (((jonesYangBaxterQuadruple N).2.2.1 * (jonesYangBaxterQuadruple N).2.2.2 : ℂˣ) : ℂ)
      else 0 := by
  have hμ : ∀ j : Fin N, jonesEnhancementMatrix N j j =
      (halfRoot N : ℂ) ^ (2 * ((j : ℕ) : ℤ) - (N : ℤ) + 1) := fun j => by
    simp only [jonesEnhancementMatrix, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]
  have ha : (((jonesYangBaxterQuadruple N).2.2.1 * (jonesYangBaxterQuadruple N).2.2.2 : ℂˣ) : ℂ) =
      AkutsuDeguchiOhtsuki.sPow N (((N : ℂ) ^ 2 - 1) / 2) := by
    rw [show (jonesYangBaxterQuadruple N).2.2.2 = 1 from rfl, mul_one]
    rfl
  rw [ha]
  simp only [hμ]
  exact jonesRMatrix_partialTrace N i k

variable {K : Type*} [Field K] (v : Kˣ)

/-- `R(1, 1) = {2}/({1}! [2]) = 1`, so `P''(1) = V(1)` (when `{1}, {2} ≠ 0`). Catches
`[2n]` read as `{2n}` (which gives `{1}`), and `{2n-1}!` read as `{2n}!`.
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
theorem cyclotomicColorCoeff_one_one (h1 : balancedNum v 1 ≠ 0) (h2 : balancedNum v 2 ≠ 0) :
    cyclotomicColorCoeff K v 1 1 = 1 := by
  norm_num [cyclotomicColorCoeff, balancedFallingProd]
  field_simp

/-- `R(2, 1) = -{2}[4; 1]/({3}! [4]) = -1/({1}{3})` (when `{1}, …, {4} ≠ 0`). Catches the
ordinary binomial `(2n choose n-k)` in place of GL's `[2n; n-k]` (which gives `-4/({3}{4})`),
and the sign `(-1)^{n-k}` dropped.
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
theorem cyclotomicColorCoeff_two_one (h1 : balancedNum v 1 ≠ 0) (h2 : balancedNum v 2 ≠ 0)
    (h3 : balancedNum v 3 ≠ 0) (h4 : balancedNum v 4 ≠ 0) :
    cyclotomicColorCoeff K v 2 1 = -1 / (balancedNum v 1 * balancedNum v 3) := by
  norm_num [cyclotomicColorCoeff, balancedFallingProd, prod_range_succ]
  field_simp

/-- `R(2, 2) = 1/({2}{3})`. -/
theorem cyclotomicColorCoeff_two_two (h1 : balancedNum v 1 ≠ 0) (h2 : balancedNum v 2 ≠ 0)
    (h3 : balancedNum v 3 ≠ 0) (h4 : balancedNum v 4 ≠ 0) :
    cyclotomicColorCoeff K v 2 2 = 1 / (balancedNum v 2 * balancedNum v 3) := by
  norm_num [cyclotomicColorCoeff, balancedFallingProd, prod_range_succ]
  field_simp

/-- `(v + v⁻¹){1} = {2}`. -/
theorem add_inv_mul_balancedNum_one :
    (((v ^ (2 * ((1 : ℕ) : ℤ) - 1) : Kˣ) : K) + ((v ^ (1 - 2 * ((1 : ℕ) : ℤ)) : Kˣ) : K)) *
      balancedNum v 1 = balancedNum v 2 := by
  have hx : (v : K) ≠ 0 := v.ne_zero
  simp only [balancedNum, Units.val_zpow_eq_zpow_val]
  norm_num
  field_simp
  ring

/-- Characterisation (the expansion `P''(n) = ∑_{k=1}^{n} R(n, k) V(k)` at `n = 2`):
`(V(2) - v - v⁻¹)/({3}{2}) = R(2, 1) V(1) + R(2, 2) V(2)`, `V(1) = 1`, `V(2) = [V₁]`. Catches
`P''` with `+ v^{2i-1} + v^{1-2i}`, with the normalisation `{2n-1}_{2n-1}`, `V(k)` read as
`repClass k` (dimension `k + 1`), and the binomial and sign errors of `R`.
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
theorem cyclotomicColor_two (h1 : balancedNum v 1 ≠ 0) (h2 : balancedNum v 2 ≠ 0)
    (h3 : balancedNum v 3 ≠ 0) (h4 : balancedNum v 4 ≠ 0) :
    cyclotomicColor K v 2 =
      C (cyclotomicColorCoeff K v 2 1) * repClass K (1 - 1) +
        C (cyclotomicColorCoeff K v 2 2) * repClass K (2 - 1) := by
  have key : ∀ a b c d : K, c = -(a * b) → d = b →
      (repClass K 1 - C a) * C b = C c * repClass K (1 - 1) + C d * repClass K (2 - 1) := by
    rintro a b c d rfl rfl
    simp only [repClass, Nat.sub_self, Nat.add_one_sub_one, Nat.cast_zero, Nat.cast_one,
      Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one, map_neg, map_mul]
    ring
  rw [cyclotomicColor, if_neg (by norm_num), show Ico 1 2 = {1} by decide, prod_singleton]
  have e3 : balancedFallingProd v ((2 * 2 - 1 : ℕ) : ℤ) (2 * 2 - 2) =
      balancedNum v 3 * balancedNum v 2 := by
    norm_num [balancedFallingProd, prod_range_succ]
  have hα : ((v ^ (2 * ((1 : ℕ) : ℤ) - 1) : Kˣ) : K) + ((v ^ (1 - 2 * ((1 : ℕ) : ℤ)) : Kˣ) : K) =
      balancedNum v 2 / balancedNum v 1 := by
    rw [eq_div_iff h1]
    exact add_inv_mul_balancedNum_one v
  refine key _ _ _ _ ?_ ?_
  · rw [e3, cyclotomicColorCoeff_two_one v h1 h2 h3 h4, hα]
    field_simp
  · rw [e3, cyclotomicColorCoeff_two_two v h1 h2 h3 h4]
    ring

/-- Agreement: GL's colour `P''(n + 1)` is Habiro's `P''_n`,
`cyclotomicColor K v (n + 1) = habiroPDoublePrime v n` (notion qt-def-the-elements-p-n-2), for every
`n` and every unit `v`.
Catalogue: qt-con-expansion-coefficients-r-n-k-of-p-n-in-the-basis-v-k. -/
theorem cyclotomicColor_succ_eq_habiroPDoublePrime (n : ℕ) :
    cyclotomicColor K v (n + 1) = habiroPDoublePrime v n := by
  rw [cyclotomicColor, if_neg n.succ_ne_zero, habiroPDoublePrime, habiroP, mul_comm]
  have h1 : ((2 * (n + 1) - 1 : ℕ) : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  have h2 : 2 * (n + 1) - 2 = 2 * n := by omega
  rw [h1, h2]
  congr 1
  rw [← Finset.prod_Ico_add' _ 0 n 1]
  simp only [Nat.Ico_zero_eq_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [repClass, Nat.cast_one, Polynomial.Chebyshev.S_one, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val]
  have ha : (v : K) ^ (2 * ((i + 1 : ℕ) : ℤ) - 1) = (v : K) ^ (2 * i + 1) := by
    rw [← zpow_natCast]; congr 1; push_cast; ring
  have hb : (v : K) ^ (1 - 2 * ((i + 1 : ℕ) : ℤ)) = (v : K)⁻¹ ^ (2 * i + 1) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1
  rw [ha, hb]

/-- `(A; q)_2 = (1 - A)(1 - A q)`. Catches the product `∏_{i=1}^{n} (1 - A q^i)` and an
exponent `q^{i+1}`. Catalogue: qt-def-proper-q-hypergeometric-function. -/
theorem qPochhammerInt_two (A : K) (q : Kˣ) :
    qPochhammerInt A q 2 = (1 - A) * (1 - A * q) := by
  simp [qPochhammerInt, prod_range_succ]

/-- Agreement: on `n : ℕ` the symbol `qPochhammerInt` is the library's `qPochhammerSymbol`
(notion qt-not-q-pochhammer-symbol), `(A; q)_n = ∏_{j<n} (1 - A q^j)`.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
theorem qPochhammerInt_natCast (A : K) (q : Kˣ) (n : ℕ) :
    qPochhammerInt A q n = qPochhammerSymbol A (q : K) n := by
  have h : qPochhammerInt A q n = ∏ j ∈ range n, (1 - A * (q : K) ^ j) := by simp [qPochhammerInt]
  rw [h]
  clear h
  induction n with
  | zero => simp [qPochhammerSymbol]
  | succ n ih =>
    rw [prod_range_succ, ih]
    simp [qPochhammerSymbol, List.range_succ, mul_comm A]

/-- Characterisation: the recursion `(A; q)_{n+1} = (A; q)_n (1 - A q^n)` across negative indices,
at `n = -2`: `(A; q)_{-1} = (A; q)_{-2} (1 - A q^{-2})` when `1 - A q^{-2} ≠ 0`. Catches the
extension `(A; q)_n = 1` for `n < 0`, and `1/∏_{i=0}^{-n-1} (1 - A q^{-i})` (an index off by one).
Catalogue: qt-def-proper-q-hypergeometric-function. -/
theorem qPochhammerInt_neg_recursion (A : K) (q : Kˣ) (h : 1 - A * (q : K)⁻¹ ^ 2 ≠ 0) :
    qPochhammerInt A q (-1) = qPochhammerInt A q (-2) * (1 - A * (q : K)⁻¹ ^ 2) := by
  have e1 : qPochhammerInt A q (-1) = (1 - A * (q : K)⁻¹ ^ 1)⁻¹ := by simp [qPochhammerInt]
  have e2 : qPochhammerInt A q (-2) =
      ((1 - A * (q : K)⁻¹ ^ 1) * (1 - A * (q : K)⁻¹ ^ 2))⁻¹ := by
    simp [qPochhammerInt, prod_range_succ]
  rw [e1, e2, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The term `(A; q)_n / (q; q)_n · q^{n²}` in the one variable `n`. -/
def exampleTerm (A : K) (q : Kˣ) : ProperQHypergeometricTerm K Empty where
  m := 1
  l := 1
  A := fun _ => A
  a := fun _ => 1
  b := fun _ e => e.elim
  c := fun _ => 0
  B := fun _ => (q : K)
  u := fun _ => 1
  v := fun _ e => e.elim
  w := fun _ => 0
  form := QuadraticMap.proj none none
  ξ := fun e => e.elim

/-- The data `(A; q)_n / (q; q)_n · q^{n²}` evaluates at `n = 2` to
`(1 - A)(1 - Aq) / ((1 - q)(1 - q²)) · q⁴`. Catches numerator and denominator swapped, the
quadratic exponent negated or read as linear, and `q` replaced by `q⁻¹`.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
theorem exampleTerm_toFun_two (A : K) (q : Kˣ) :
    (exampleTerm A q).toFun q (fun _ => 2) =
      (1 - A) * (1 - A * q) / ((1 - q) * (1 - q * q)) * (q : K) ^ 4 := by
  have hm : ∀ f : Fin (exampleTerm A q).m → K, ∏ s, f s = f ⟨0, Nat.one_pos⟩ :=
    fun f => Fin.prod_univ_one f
  have hl : ∀ f : Fin (exampleTerm A q).l → K, ∏ t, f t = f ⟨0, Nat.one_pos⟩ :=
    fun f => Fin.prod_univ_one f
  rw [ProperQHypergeometricTerm.toFun, hm, hl]
  simp [exampleTerm, qPochhammerInt, prod_range_succ]

/-- At `q = 1`, `(A; 1)_n = (1 - A)^n` for every `n ∈ ℤ`. -/
theorem qPochhammerInt_one (A : ℚ) (n : ℤ) : qPochhammerInt A 1 n = (1 - A) ^ n := by
  unfold qPochhammerInt
  split_ifs with h
  · simp only [Units.val_one, one_pow, mul_one, prod_const, card_range]
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · simp only [Units.val_one, inv_one, one_pow, mul_one, prod_const, card_range]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_neg]

/-- `g(1) g(3) = g(2)²` whenever `g(1), g(2), g(3) ≠ 0`. -/
def GeomAtOneTwoThree (g : ℤ → ℚ) : Prop := g 1 * g 2 * g 3 ≠ 0 → g 1 * g 3 = g 2 ^ 2

/-- An integer power `n ↦ z^{αn + β}` with affine exponent satisfies `GeomAtOneTwoThree`. -/
theorem geom_zpow (z : ℚ) (α β : ℤ) : GeomAtOneTwoThree fun n => z ^ (α * n + β) := by
  intro h
  by_cases hz : z = 0
  · subst hz
    have e1 : α * 1 + β = 0 := by
      by_contra h'; apply h; beta_reduce; rw [zero_zpow _ h']; ring
    have e3 : α * 3 + β = 0 := by
      by_contra h'; apply h; beta_reduce; rw [zero_zpow _ h']; ring
    have hα : α = 0 := by omega
    have hβ : β = 0 := by omega
    subst hα hβ
    simp
  · rw [← zpow_add₀ hz, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

/-- `GeomAtOneTwoThree` is closed under pointwise products. -/
theorem geom_mul (f g : ℤ → ℚ) (hf : GeomAtOneTwoThree f) (hg : GeomAtOneTwoThree g) :
    GeomAtOneTwoThree fun n => f n * g n := by
  intro h
  have hf' : f 1 * f 2 * f 3 ≠ 0 := fun h0 => h (by linear_combination (g 1 * g 2 * g 3) * h0)
  have hg' : g 1 * g 2 * g 3 ≠ 0 := fun h0 => h (by linear_combination (f 1 * f 2 * f 3) * h0)
  calc f 1 * g 1 * (f 3 * g 3) = (f 1 * f 3) * (g 1 * g 3) := by ring
    _ = (f 2 * g 2) ^ 2 := by rw [hf hf', hg hg']; ring

/-- `GeomAtOneTwoThree` is closed under pointwise inverses. -/
theorem geom_inv (f : ℤ → ℚ) (hf : GeomAtOneTwoThree f) :
    GeomAtOneTwoThree fun n => (f n)⁻¹ := by
  intro h
  have hf' : f 1 * f 2 * f 3 ≠ 0 := fun h0 => h (by rw [← mul_inv, ← mul_inv, h0, inv_zero])
  simp only
  rw [← mul_inv, hf hf', inv_pow]

/-- `GeomAtOneTwoThree` is closed under finite pointwise products. -/
theorem geom_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℚ)
    (hf : ∀ i, GeomAtOneTwoThree (f i)) : GeomAtOneTwoThree fun n => ∏ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact geom_mul _ _ (hf a) ih

/-- Non-instance: over `ℚ` at `q = 1` the identity `n ↦ n` on `ℤ` is not proper q-hypergeometric
(at `q = 1` every proper term is a product of integer powers with affine exponents, so it
satisfies `F(1)F(3) = F(2)²` where nonzero; `1 · 3 ≠ 2²`). Catches a vacuous predicate and a
reading of the definition under which the identically zero formula represents every function.
Catalogue: qt-def-proper-q-hypergeometric-function. -/
theorem not_isProperQHypergeometric_id :
    ¬ IsProperQHypergeometric (1 : ℚˣ) (fun x : Option Empty → ℤ => (x none : ℚ)) := by
  rintro ⟨D, hD⟩
  have hform : (fun n : ℤ => D.toFun 1 fun _ => n) = fun n =>
      (∏ s, (1 - D.A s) ^ (D.a s * n + D.c s)) * (∏ t, (1 - D.B t) ^ (D.u t * n + D.w t))⁻¹ := by
    funext n
    simp [ProperQHypergeometricTerm.toFun, qPochhammerInt_one, div_eq_mul_inv]
  have key : GeomAtOneTwoThree fun n : ℤ => D.toFun 1 fun _ => n := by
    rw [hform]
    exact geom_mul _ _ (geom_prod _ _ fun s => geom_zpow _ _ _)
      (geom_inv _ (geom_prod _ _ fun t => geom_zpow _ _ _))
  have e : ∀ n : ℤ, D.toFun 1 (fun _ => n) = n := fun n => by
    simpa using congrFun hD (fun _ => n)
  have := key (by simp only [e]; norm_num)
  simp only [e] at this
  norm_num at this

end ColoredJones.Cyclotomic.Sanity

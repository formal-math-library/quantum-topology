import Canon.Lemmas.MelvinMorton.WeightShift
import Canon.Lemmas.TwistKnots.TwistVector
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.BandSum

/-!
# The sum for two bands at a root of unity

At a primitive root of unity of order `N + 1` the entries of the matrix of a crossing satisfy a
relation between neighbouring sums of the two states, `rootEntry_relation`.  So a function of the
two states that satisfies such a relation is determined by its values on one side, and a crossing of
a horizontal band acts on these values by the triangular matrix of a full twist or by its inverse, a
crossing of a vertical band by the adjoint matrix or its inverse.  Hence the sum for two bands is
the pairing of two vectors, one for each band.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.rootEntry`: the entry of a crossing at a root of unity.
* `KashaevVolumeConjecture.DoubleTwist.BandRelation`: the relation between neighbouring sums.
* `KashaevVolumeConjecture.DoubleTwist.crossingStep`: a crossing as an operator on functions.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.twoBandSum_unitRoot`: the sum for two bands as a pairing.
-/

noncomputable section

open Finset MelvinMorton KashaevVolumeConjecture.TwistKnots

namespace KashaevVolumeConjecture.DoubleTwist

section Entries

variable {K : Type*} [Field K] {N : ℕ} {q : K}

/-- The sign and the power `(-1)ᵉ q ^ (e (e + 1) / 2)`. -/
def twistSign (q : K) (e : ℕ) : K := (-1) ^ e * q ^ (e + 1).choose 2

/-- The recursion of the twist sign. -/
theorem twistSign_succ (q : K) (e : ℕ) : twistSign q (e + 1) = -q ^ (e + 1) * twistSign q e := by
  rw [twistSign, twistSign, Nat.choose_succ_succ' (e + 1), Nat.choose_one_right, pow_add q (e + 1)]
  ring

/-- The twist signs of `q⁻¹` and of `q` are inverse to each other. -/
theorem twistSign_inv_mul (hq : q ≠ 0) (e : ℕ) : twistSign q⁻¹ e * twistSign q e = 1 := by
  rw [twistSign, twistSign, mul_mul_mul_comm, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hq]
  simp

/-- The square of the twist sign is a power of `q`. -/
theorem twistSign_sq (q : K) (e : ℕ) : twistSign q e ^ 2 = q ^ (e * (e + 1)) := by
  rw [twistSign, mul_pow, ← pow_mul, ← pow_mul, mul_comm e 2, pow_mul, neg_one_sq, one_pow, one_mul,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (e + 1),
    Nat.div_mul_cancel (Nat.even_mul_succ_self e).two_dvd]

/-- Reflection of the `q`-symbol at a root of unity. -/
theorem twistSign_mul_qSymbol (hq : IsPrimitiveRoot q (N + 1)) {i : ℕ} (hi : i ≤ N) :
    twistSign q i * qSymbol q N = qSymbol q i * qSymbol q (N - i) :=
  (div_eq_one_iff_eq (mul_ne_zero (qSymbol_ne_zero hq (by omega))
    (qSymbol_ne_zero hq (by omega)))).1 (twistEntry_last hq hi)

/-- The twist sign is symmetric at a root of unity. -/
theorem twistSign_reflect (hq : IsPrimitiveRoot q (N + 1)) {i : ℕ} (hi : i ≤ N) :
    twistSign q (N - i) = twistSign q i := by
  refine mul_right_cancel₀ (qSymbol_ne_zero hq N.lt_succ_self) ?_
  rw [twistSign_mul_qSymbol hq hi, twistSign_mul_qSymbol hq (Nat.sub_le _ _), Nat.sub_sub_self hi,
    mul_comm]

/-- The Gaussian binomial coefficient as a quotient of `q`-symbols, without division. -/
theorem gaussBinom_mul_qSymbol (q : K) (i k : ℕ) :
    gaussBinom q (i + k) k * (qSymbol q i * qSymbol q k) = qSymbol q (i + k) := by
  have h1 := gaussBinom_mul_gammaProd q i 0 k
  have h2 : qSymbol q (k + i) = qSymbol q k * gammaProd q i k := by
    rw [qSymbol, prod_range_add]
    rfl
  have h3 : gammaProd q i 0 = qSymbol q i := by simp [gammaProd, qSymbol]
  rw [zero_add, zero_add, gaussBinom_self, one_mul, h3] at h1
  rw [add_comm i k] at h1 ⊢
  linear_combination qSymbol q k * h1 - h2

/-- The entries of the matrix of a full twist are signed Gaussian binomial coefficients. -/
theorem twistEntry_eq (hq : IsPrimitiveRoot q (N + 1)) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) :
    twistEntry q j i = twistSign q i * gaussBinom q j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [twistEntry, Nat.add_sub_cancel, ← gaussBinom_mul_qSymbol, twistSign]
  have h1 := qSymbol_ne_zero hq (show i < N + 1 by omega)
  have h2 := qSymbol_ne_zero hq (show d < N + 1 by omega)
  field_simp

/-- Reflection of the Gaussian binomial coefficients at a root of unity. -/
theorem gaussBinom_reflect (hq : IsPrimitiveRoot q (N + 1)) {c e : ℕ} (hc : c ≤ N) (he : e ≤ N) :
    gaussBinom q (N - c) (N - e) * twistSign q e = twistSign q c * gaussBinom q e c := by
  obtain h | h := lt_or_ge e c
  · rw [gaussBinom_eq_zero_of_lt q h, gaussBinom_eq_zero_of_lt q (by omega), mul_zero, zero_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  have h1 := gaussBinom_mul_qSymbol q d c
  have h2 := gaussBinom_mul_qSymbol q d (N - (d + c))
  rw [show d + (N - (d + c)) = N - c by omega] at h2
  have h3 := twistSign_mul_qSymbol hq hc
  have h4 := twistSign_mul_qSymbol hq he
  refine mul_right_cancel₀ (mul_ne_zero (qSymbol_ne_zero hq N.lt_succ_self)
    (qSymbol_ne_zero hq (show d < N + 1 by omega))) ?_
  linear_combination gaussBinom q (N - c) (N - (d + c)) * qSymbol q d * h4 +
    qSymbol q (d + c) * h2 - gaussBinom q (d + c) c * qSymbol q d * h3 - qSymbol q (N - c) * h1

/-- The entry of a crossing at a root of unity. -/
def rootEntry (q : K) (x y x' : ℕ) : K :=
  if y ≤ x' then twistSign q (x + y) * q⁻¹ ^ (y * x') * (qSymbol q x' * qSymbol q⁻¹ x') /
    (qSymbol q y * qSymbol q⁻¹ y * qSymbol q (x' - y)) else 0

/-- The relation between the entries for neighbouring ends. -/
theorem rootEntry_relation (hq : IsPrimitiveRoot q (N + 1)) {x y x' y' : ℕ}
    (h : x + y = x' + y' + 1) (hN : x' + y' < N) :
    q ^ x' * (rootEntry q x y (x' + 1) - rootEntry q x y x') =
      (if x = 0 then 0 else q ^ (x - 1) * rootEntry q (x - 1) y x') -
        if y = 0 then 0 else q ^ x * rootEntry q x (y - 1) x' := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  obtain hy | rfl | hy := lt_trichotomy y (x' + 1)
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show y ≤ x' by omega)
    have h1 := qSymbol_ne_zero hq (show y < N + 1 by omega)
    have h2 := qSymbol_ne_zero hq.inv (show y < N + 1 by omega)
    have h3 := qSymbol_ne_zero hq (show d + 1 < N + 1 by omega)
    set T := twistSign q (x + y) * q⁻¹ ^ (y * (y + d)) * (qSymbol q (y + d) * qSymbol q⁻¹ (y + d)) /
      (qSymbol q y * qSymbol q⁻¹ y * qSymbol q (d + 1)) with hT
    have e1 : rootEntry q (x + 1) y (y + d + 1) = -q ^ (x + y + 1) * q⁻¹ ^ y *
        ((1 - q ^ (y + d + 1)) * (1 - q⁻¹ ^ (y + d + 1))) * T := by
      rw [rootEntry, if_pos (by omega), show y + d + 1 - y = d + 1 by omega, add_right_comm x 1,
        twistSign_succ, qSymbol_succ q (y + d), qSymbol_succ q⁻¹ (y + d), hT]
      ring
    have e2 : rootEntry q (x + 1) y (y + d) = -q ^ (x + y + 1) * (1 - q ^ (d + 1)) * T := by
      rw [rootEntry, if_pos (by omega), Nat.add_sub_cancel_left, add_right_comm x 1, twistSign_succ,
        hT, qSymbol_succ q d]
      rw [qSymbol_succ] at h3
      have h4 := left_ne_zero_of_mul h3
      have h5 := right_ne_zero_of_mul h3
      field_simp
    have e3 : rootEntry q x y (y + d) = (1 - q ^ (d + 1)) * T := by
      rw [rootEntry, if_pos (by omega), Nat.add_sub_cancel_left, hT, qSymbol_succ q d]
      rw [qSymbol_succ] at h3
      have h4 := left_ne_zero_of_mul h3
      have h5 := right_ne_zero_of_mul h3
      field_simp
    have e4 : (if y = 0 then 0 else q ^ (x + 1) * rootEntry q (x + 1) (y - 1) (y + d)) =
        q ^ (x + 1) * (q ^ (y + d) * ((1 - q ^ y) * (1 - q⁻¹ ^ y)) * T) := by
      cases y with
      | zero => simp
      | succ y =>
        rw [if_neg (by omega), Nat.add_sub_cancel, rootEntry, if_pos (by omega),
          show y + 1 + d - y = d + 1 by omega, hT, show x + 1 + y = x + (y + 1) by ring,
          qSymbol_succ q y, qSymbol_succ q⁻¹ y]
        rw [qSymbol_succ] at h1 h2
        have h4 := left_ne_zero_of_mul h1
        have h5 := right_ne_zero_of_mul h1
        have h6 := left_ne_zero_of_mul h2
        have h7 := right_ne_zero_of_mul h2
        rw [add_one_mul y, pow_add q⁻¹ (y * (y + 1 + d)), inv_pow q (y + 1 + d)]
        generalize qSymbol q⁻¹ y = a at h6 ⊢
        generalize 1 - q⁻¹ ^ (y + 1) = b at h7 ⊢
        generalize qSymbol q⁻¹ (y + 1 + d) = c
        field_simp
    rw [Nat.succ_eq_add_one, e1, e2, e4, if_neg (by omega), Nat.add_sub_cancel, e3]
    simp only [inv_pow]
    field_simp
    ring
  · have h1 := qSymbol_ne_zero hq (show x' < N + 1 by omega)
    have h2 := qSymbol_ne_zero hq.inv (show x' < N + 1 by omega)
    have h3 := qSymbol_ne_zero hq (show x' + 1 < N + 1 by omega)
    have h4 := qSymbol_ne_zero hq.inv (show x' + 1 < N + 1 by omega)
    have h5 : ∀ x, rootEntry q x (x' + 1) x' = 0 := fun x => if_neg (by omega)
    have h6 : qSymbol q 0 = 1 := prod_range_zero _
    rw [h5, h5, mul_zero, ite_self, if_neg (by omega), Nat.add_sub_cancel, rootEntry, rootEntry,
      if_pos le_rfl, if_pos le_rfl, Nat.sub_self, Nat.sub_self, h6, ← add_assoc, twistSign_succ]
    generalize qSymbol q⁻¹ x' = a at h2 ⊢
    generalize qSymbol q⁻¹ (x' + 1) = b at h4 ⊢
    simp only [inv_pow]
    field_simp
    ring
  · have h5 : ∀ x y x', x' < y → rootEntry q x y x' = 0 := fun _ _ _ h => if_neg (by omega)
    rw [h5 _ _ _ hy, h5 _ _ _ (by omega), h5 _ _ _ (by omega), h5 _ _ _ (by omega)]
    simp

/-- The `q`-symbol of `q⁻¹` is continued by a product of factors at the other end. -/
theorem qSymbol_inv_mul_prod (hq : IsPrimitiveRoot q (N + 1)) {y d : ℕ} (h : y + d ≤ N) :
    qSymbol q⁻¹ y * ∏ i ∈ range d, (1 - q ^ (N - (y + d) + i + 1)) = qSymbol q⁻¹ (y + d) := by
  rw [qSymbol, qSymbol, prod_range_add, ← prod_range_reflect (fun i => 1 - q⁻¹ ^ (y + i + 1))]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [inv_pow, eq_comm, ← eq_inv_of_mul_eq_one_left (a := q ^ (N - (y + d) + i + 1))]
  rw [← pow_add, ← hq.pow_eq_one]
  congr 1
  omega

/-- At a root of unity the entry of the matrix of a crossing is the one from the recursion. -/
theorem crossingEntry_eq {q : Kˣ} (hq : IsPrimitiveRoot (q : K) (N + 1)) {x y x' : ℕ}
    (h : x' ≤ N) : crossingEntry N q x y x' = rootEntry (q : K) x y x' := by
  obtain hy | hy := lt_or_ge x' y
  · rw [crossingEntry, rootEntry, if_neg (by omega), gaussBinom_eq_zero_of_lt _ hy, mul_zero,
      zero_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hy
  have h1 : ((q ^ (((x + y).choose 2 : ℤ) + y * (N - (d + y : ℕ) + 1) - N * (x + y)) : Kˣ) : K) =
      (q : K) ^ (x + y + 1).choose 2 * (q : K)⁻¹ ^ (y * (d + y)) := by
    have h2 : q ^ (N + 1) = 1 := Units.ext (by simpa using hq.pow_eq_one)
    have h3 : ((x + y).choose 2 : ℤ) + y * (N - (d + y : ℕ) + 1) - N * (x + y) =
        ((x + y + 1).choose 2 : ℕ) - (y * (d + y) : ℕ) - (N + 1 : ℕ) * x := by
      rw [Nat.choose_succ_succ' (x + y), Nat.choose_one_right]
      push_cast
      ring
    rw [h3, zpow_sub, zpow_sub, zpow_mul]
    simp only [zpow_natCast, h2, one_pow, inv_one, mul_one, Units.val_mul, Units.val_pow_eq_pow_val,
      ← inv_pow, Units.val_inv_eq_inv_val]
  have h2 := qSymbol_inv_mul_prod hq (show y + d ≤ N by omega)
  rw [crossingEntry, h1, rootEntry, if_pos hy, Nat.add_sub_cancel, ← gaussBinom_mul_qSymbol,
    add_comm d y, ← h2, twistSign]
  have h3 := qSymbol_ne_zero hq (show y < N + 1 by omega)
  have h4 := qSymbol_ne_zero hq (show d < N + 1 by omega)
  have h5 := qSymbol_ne_zero hq.inv (show y < N + 1 by omega)
  generalize qSymbol (q : K)⁻¹ y = a at h5 ⊢
  field_simp

end Entries

section Steps

variable {K : Type*} [Field K] {N : ℕ} {q a : K} {g : ℕ → K} {β : ℕ → ℕ → K}

/-- The relation between the values of a function of the two ends for neighbouring sums. -/
def BandRelation (N : ℕ) (q : K) (g : ℕ → K) (β : ℕ → ℕ → K) : Prop :=
  ∀ x y, x + y < N → q ^ x * (β (x + 1) y - β x (y + 1)) = g (x + y) * β x y

/-- A crossing as an operator on the functions of the two ends. -/
def crossingStep (q : K) (t : Bool) (β : ℕ → ℕ → K) (x' y' : ℕ) : K :=
  ∑ p ∈ antidiagonal (x' + y'), β p.1 p.2 *
    if t then rootEntry q p.1 p.2 x' else rootEntry q⁻¹ p.2 p.1 y'

/-- A negative crossing is a positive one for `q⁻¹` with the two colours exchanged. -/
theorem crossingStep_false (q : K) (β : ℕ → ℕ → K) (x' y' : ℕ) :
    crossingStep q false β x' y' = crossingStep q⁻¹ true (fun y x => β x y) y' x' := by
  rw [crossingStep, crossingStep, ← Nat.sum_antidiagonal_swap, add_comm]
  rfl

/-- The relation of a band for `q⁻¹` with the two colours exchanged. -/
theorem BandRelation.swap (hq : q ≠ 0) (h : BandRelation N q g β) :
    BandRelation N q⁻¹ (fun d => -(q⁻¹ ^ d * g d)) fun y x => β x y := by
  intro y x hN
  change q⁻¹ ^ y * (β x (y + 1) - β (x + 1) y) = -(q⁻¹ ^ (y + x) * g (y + x)) * β x y
  have h1 := h x y (by omega)
  have h2 : q⁻¹ ^ x * q ^ x = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
  rw [add_comm y x, neg_mul, mul_assoc, ← h1, pow_add]
  linear_combination q⁻¹ ^ y * (β x (y + 1) - β (x + 1) y) * (-h2)

/-- A positive crossing keeps the relation of a band. -/
theorem BandRelation.crossingStep_true (hq : IsPrimitiveRoot q (N + 1))
    (h : BandRelation N q g β) : BandRelation N q g (crossingStep q true β) := by
  intro x' y' hN
  have h1 : ∀ p ∈ antidiagonal (x' + y' + 1),
      q ^ x' * (β p.1 p.2 * rootEntry q p.1 p.2 (x' + 1) - β p.1 p.2 * rootEntry q p.1 p.2 x') =
        β p.1 p.2 * (if p.1 = 0 then 0 else q ^ (p.1 - 1) * rootEntry q (p.1 - 1) p.2 x') -
          β p.1 p.2 * if p.2 = 0 then 0 else q ^ p.1 * rootEntry q p.1 (p.2 - 1) x' := by
    intro p hp
    linear_combination β p.1 p.2 * rootEntry_relation hq (mem_antidiagonal.1 hp) hN
  simp only [crossingStep, if_true]
  rw [show x' + 1 + y' = x' + y' + 1 by ring, ← add_assoc, ← sum_sub_distrib, mul_sum,
    sum_congr rfl h1, sum_sub_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ',
    mul_sum]
  simp only [if_true, mul_zero, zero_add, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have h2 := h p.1 p.2 (by omega)
  rw [hp] at h2
  linear_combination rootEntry q p.1 p.2 x' * h2

/-- A crossing keeps the relation of a band. -/
theorem BandRelation.crossingStep (hq : IsPrimitiveRoot q (N + 1)) (h : BandRelation N q g β)
    (t : Bool) : BandRelation N q g (crossingStep q t β) := by
  cases t
  · have hq0 : q ≠ 0 := hq.ne_zero N.succ_ne_zero
    have h1 := ((h.swap hq0).crossingStep_true hq.inv).swap (inv_ne_zero hq0)
    simp only [← crossingStep_false, inv_inv, mul_neg, neg_neg, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq0, one_pow, one_mul] at h1
    exact h1
  · exact h.crossingStep_true hq

/-- The values on one side in terms of the values on the other side. -/
theorem BandRelation.eq_sum_add (h : BandRelation N q (fun d => a * q ^ d) β) (hq : q ≠ 0) {x y : ℕ}
    (hx : x + y ≤ N) :
    β x y = ∑ i ∈ range (x + 1), gaussBinom q x i * (a * q ^ y) ^ (x - i) * β 0 (y + i) := by
  induction x generalizing N β with
  | zero => simp [gaussBinom]
  | succ x ih =>
    have h0 : ∀ x y, x + y < N → β (x + 1) y = β x (y + 1) + a * q ^ y * β x y := fun x y hxy =>
      mul_left_cancel₀ (pow_ne_zero x hq) (by linear_combination h x y hxy)
    have h1 : BandRelation (N - 1) q (fun d => a * q ^ d) fun x y => β (x + 1) y :=
      fun x y hxy => by
        change q ^ x * (β (x + 2) y - β (x + 1) (y + 1)) = a * q ^ (x + y) * β (x + 1) y
        rw [h0 (x + 1) y (by omega)]
        ring
    have h2 := ih h1 (show x + y ≤ N - 1 by omega)
    have h3 : ∀ i ∈ range (x + 1), gaussBinom q x i * (a * q ^ y) ^ (x - i) * β (0 + 1) (y + i) =
        gaussBinom q x i * (a * q ^ y) ^ (x - i) * β 0 (y + (i + 1)) +
          q ^ i * gaussBinom q x i * (a * q ^ y) ^ (x + 1 - i) * β 0 (y + i) := by
      intro i hi
      rw [mem_range] at hi
      rw [h0 0 (y + i) (by omega), show x + 1 - i = x - i + 1 by omega, add_assoc y i 1]
      ring
    have h4 : ∀ i ∈ range (x + 1), gaussBinom q (x + 1) (i + 1) * (a * q ^ y) ^ (x + 1 - (i + 1)) *
        β 0 (y + (i + 1)) = gaussBinom q x i * (a * q ^ y) ^ (x - i) * β 0 (y + (i + 1)) +
          q ^ (i + 1) * gaussBinom q x (i + 1) * (a * q ^ y) ^ (x + 1 - (i + 1)) *
            β 0 (y + (i + 1)) := by
      intro i _
      rw [gaussBinom, Nat.add_sub_add_right]
      ring
    rw [h2, sum_congr rfl h3, sum_add_distrib, sum_range_succ' _ (x + 1), sum_congr rfl h4,
      sum_add_distrib, add_assoc, add_right_inj, sum_range_succ (fun i => q ^ (i + 1) * _ * _ * _),
      gaussBinom_eq_zero_of_lt q x.lt_succ_self, sum_range_succ']
    cases x <;> simp [gaussBinom]

/-- The relation of a band determines the first column from the first row. -/
theorem BandRelation.eq_sum (h : BandRelation N q (fun d => a * q ^ d) β) (hq : q ≠ 0) {x : ℕ}
    (hx : x ≤ N) : β x 0 = ∑ i ∈ range (N + 1), gaussBinom q x i * a ^ (x - i) * β 0 i := by
  rw [h.eq_sum_add hq (by omega)]
  simp only [pow_zero, mul_one, zero_add]
  refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [mem_range] at hi
  rw [gaussBinom_eq_zero_of_lt q (by omega), zero_mul, zero_mul]

/-- The first row after a positive crossing. -/
theorem crossingStep_true_zero (q : K) (β : ℕ → ℕ → K) (e : ℕ) :
    crossingStep q true β 0 e = twistSign q e * β e 0 := by
  rw [crossingStep, zero_add, sum_eq_single (e, 0)]
  · simp [rootEntry, qSymbol, mul_comm]
  · intro p hp h
    have : p.2 ≠ 0 := fun h2 => h (Prod.ext (by simpa [h2] using hp) h2)
    simp [rootEntry, this]
  · simp

/-- The first column after a negative crossing. -/
theorem crossingStep_false_zero (q : K) (β : ℕ → ℕ → K) (e : ℕ) :
    crossingStep q false β e 0 = twistSign q⁻¹ e * β 0 e := by
  rw [crossingStep_false, crossingStep_true_zero]

/-- The ends of a band without crossings satisfy the relation of a horizontal band. -/
theorem bandRelation_unit (N : ℕ) (q : K) :
    BandRelation N q (fun d => 1 * q ^ d) fun _ y => if y = 0 then 1 else 0 := by
  intro x y _
  cases y <;> simp

/-- The values on the left side in terms of the values on the lower side. -/
theorem BandRelation.eq_sum_reflect (hq : IsPrimitiveRoot q (N + 1))
    (h : BandRelation N q (fun _ => -q⁻¹) β) {c : ℕ} (hc : c ≤ N) :
    q⁻¹ ^ c * β 0 (N - c) = ∑ e ∈ range (N + 1), twistSign q⁻¹ c * gaussBinom q⁻¹ e c *
      (twistSign q e * q⁻¹ ^ e * β (N - e) 0) := by
  have hq0 : q ≠ 0 := hq.ne_zero N.succ_ne_zero
  have h1 := h.swap hq0
  simp only [mul_neg, neg_neg] at h1
  simp only [mul_comm _ q⁻¹] at h1
  rw [h1.eq_sum (inv_ne_zero hq0) (N.sub_le c), ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [mem_range] at he
  rw [← gaussBinom_reflect hq.inv hc (by omega), show N + 1 - 1 - e = N - e by omega]
  obtain hec | hec := lt_or_ge e c
  · rw [gaussBinom_eq_zero_of_lt _ (by omega)]
    ring
  · have h2 : q⁻¹ ^ e = q⁻¹ ^ c * q⁻¹ ^ (N - c - (N - e)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2]
    linear_combination -(q⁻¹ ^ c * gaussBinom q⁻¹ (N - c) (N - e) * q⁻¹ ^ (N - c - (N - e)) *
      β (N - e) 0) * twistSign_inv_mul hq0 e

/-- Orthogonality of the signed Gaussian binomial coefficients against powers of `q`. -/
theorem sum_twistSign_mul (hq : q ≠ 0) {e : ℕ} (he : e ≤ N) :
    ∑ c ∈ range (N + 1), twistSign q⁻¹ c * gaussBinom q⁻¹ e c * q ^ c =
      if e = 0 then 1 else 0 := by
  cases e with
  | zero =>
    rw [sum_range_succ', sum_eq_zero fun c _ => by simp [gaussBinom]]
    simp [twistSign, gaussBinom]
  | succ e =>
    have h : ∀ c ∈ range N, twistSign q⁻¹ (c + 1) * gaussBinom q⁻¹ (e + 1) (c + 1) * q ^ (c + 1) =
        twistSign q⁻¹ (c + 1) * gaussBinom q⁻¹ e (c + 1) -
          twistSign q⁻¹ c * gaussBinom q⁻¹ e c := by
      intro c _
      have h1 : q⁻¹ ^ (c + 1) * q ^ (c + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
      rw [gaussBinom, twistSign_succ]
      linear_combination (-twistSign q⁻¹ c * gaussBinom q⁻¹ e c -
        q⁻¹ ^ (c + 1) * twistSign q⁻¹ c * gaussBinom q⁻¹ e (c + 1)) * h1
    rw [sum_range_succ', sum_congr rfl h,
      sum_range_sub fun c => twistSign q⁻¹ c * gaussBinom q⁻¹ e c,
      gaussBinom_eq_zero_of_lt _ (by omega : e < N)]
    cases e <;> simp [twistSign, gaussBinom]

/-- Any number of crossings keeps the relation of a band. -/
theorem BandRelation.iterate (hq : IsPrimitiveRoot q (N + 1)) (h : BandRelation N q g β) (t : Bool)
    (n : ℕ) : BandRelation N q g ((DoubleTwist.crossingStep q t)^[n] β) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Function.iterate_succ_apply' _ n β ▸ ih.crossingStep hq t

/-- The matrix of Gaussian binomial coefficients is injective. -/
theorem eq_zero_of_sum_gaussBinom {z : ℕ → K}
    (h : ∀ e ≤ N, ∑ i ∈ range (N + 1), gaussBinom q e i * z i = 0) : ∀ e ≤ N, z e = 0 := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he
    have h1 := h e he
    rwa [sum_eq_single e, gaussBinom_self, one_mul] at h1
    · intro i hi hie
      obtain hlt | hlt := lt_or_gt_of_ne hie
      · rw [ih i hlt (by omega), mul_zero]
      · rw [gaussBinom_eq_zero_of_lt q hlt, zero_mul]
    · simp [Nat.lt_succ_of_le he]

variable {v w : ℤ → ℕ → K}

/-- A horizontal band acts by powers of the full twist. -/
theorem iterate_crossingStep_zero (hq : IsPrimitiveRoot q (N + 1))
    (h0 : ∀ j ≤ N, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j ≤ N, v (r + 1) j =
      ∑ i ∈ range (N + 1), twistSign q i * gaussBinom q j i * v r i) (s : Bool) (n : ℕ) :
    ∀ e ≤ N, (crossingStep q s)^[n] (fun _ y => if y = 0 then 1 else 0) 0 e =
      twistSign q e * v (if s then n else -n) e := by
  have hq0 : q ≠ 0 := hq.ne_zero N.succ_ne_zero
  induction n with
  | zero =>
    intro e he
    rw [Nat.cast_zero, neg_zero, ite_self, h0 e he]
    cases e <;> simp [twistSign]
  | succ n ih =>
    have h1 := fun m => (bandRelation_unit N q).iterate hq s m
    have h2 := fun m {e} (he : e ≤ N) => (h1 m).eq_sum hq0 he
    simp only [one_pow, mul_one] at h2
    cases s
    · have h3 : ∀ e ≤ N, ∑ i ∈ range (N + 1), gaussBinom q e i *
          ((crossingStep q false)^[n + 1] (fun _ y => if y = 0 then 1 else 0) 0 i -
            twistSign q i * v (-(n + 1 : ℕ)) i) = 0 := by
        intro e he
        have h4 := hv (-(n + 1 : ℕ)) e he
        rw [Nat.cast_succ, neg_add, neg_add_cancel_right] at h4
        simp only [mul_sub, sum_sub_distrib]
        rw [← h2 (n + 1) he, Function.iterate_succ_apply', crossingStep_false_zero, ih e he,
          ← mul_assoc, twistSign_inv_mul hq0, one_mul, if_neg Bool.false_ne_true, h4, sub_eq_zero,
          Nat.cast_succ, neg_add]
        exact sum_congr rfl fun i _ => by ring
      exact fun e he => sub_eq_zero.1 (eq_zero_of_sum_gaussBinom h3 e he)
    · intro e he
      rw [Function.iterate_succ_apply', crossingStep_true_zero, h2 n he, if_pos rfl, Nat.cast_succ,
        hv _ e he]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (by rw [mem_range] at hi; omega), if_pos rfl]
      ring

/-- A vertical band acts by powers of the adjoint of the full twist. -/
theorem sum_iterate_crossingStep (hq : IsPrimitiveRoot q (N + 1))
    (h0 : ∀ j ≤ N, w 0 j = if j = 0 then 1 else 0)
    (hw : ∀ r, ∀ j ≤ N, w (r + 1) j =
      ∑ i ∈ range (N + 1), twistSign q⁻¹ i * gaussBinom q⁻¹ j i * w r i) (t : Bool) (m : ℕ)
    (h : BandRelation N q (fun _ => -q⁻¹) β) :
    ∑ e ∈ range (N + 1), (crossingStep q t)^[m] β 0 e =
      ∑ e ∈ range (N + 1), w (if t then -m else m) e *
        (twistSign q e * q⁻¹ ^ e * β (N - e) 0) := by
  have hq0 : q ≠ 0 := hq.ne_zero N.succ_ne_zero
  have key : ∀ {β}, BandRelation N q (fun _ => -q⁻¹) β → ∀ u : ℕ → K,
      ∑ c ∈ range (N + 1), u c * (q⁻¹ ^ c * β 0 (N - c)) = ∑ e ∈ range (N + 1),
        (∑ c ∈ range (N + 1), twistSign q⁻¹ c * gaussBinom q⁻¹ e c * u c) *
          (twistSign q e * q⁻¹ ^ e * β (N - e) 0) := by
    intro β h u
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    rw [h.eq_sum_reflect hq (by rw [mem_range] at hc; omega), mul_sum]
    exact sum_congr rfl fun e _ => by ring
  induction m generalizing β with
  | zero =>
    have h1 := key h fun c => q ^ c
    simp only [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul] at h1
    rw [Function.iterate_zero, id, ← sum_range_reflect]
    simp only [Nat.add_sub_cancel, Nat.cast_zero, neg_zero, ite_self, ← mul_assoc]
    rw [h1]
    refine sum_congr rfl fun e he => ?_
    rw [mem_range] at he
    rw [sum_twistSign_mul hq0 (by omega), h0 e (by omega)]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (h.crossingStep hq t)]
    cases t
    · have h1 : ∀ e ∈ range (N + 1), w m e *
          (twistSign q e * q⁻¹ ^ e * crossingStep q false β (N - e) 0) =
          w m e * (q⁻¹ ^ e * β 0 (N - e)) := by
        intro e he
        rw [mem_range] at he
        rw [crossingStep_false_zero, twistSign_reflect hq.inv (by omega)]
        linear_combination w m e * q⁻¹ ^ e * β 0 (N - e) * twistSign_inv_mul hq0 e
      simp only [Bool.false_eq_true, if_false]
      rw [sum_congr rfl h1, key h]
      refine sum_congr rfl fun e he => ?_
      rw [mem_range] at he
      rw [Nat.cast_succ, hw _ e (by omega)]
    · have h1 : ∀ e ∈ range (N + 1), w (-(m + 1 : ℕ)) e * (twistSign q e * q⁻¹ ^ e * β (N - e) 0) =
          w (-(m + 1 : ℕ)) e * (q⁻¹ ^ e * crossingStep q true β 0 (N - e)) := by
        intro e he
        rw [mem_range] at he
        rw [crossingStep_true_zero, twistSign_reflect hq (by omega)]
        ring
      simp only [if_true]
      rw [sum_congr rfl h1, key (h.crossingStep hq true)]
      refine sum_congr rfl fun e he => ?_
      rw [mem_range] at he
      rw [← hw _ e (by omega), Nat.cast_succ, neg_add, neg_add_cancel_right]

end Steps

section Matrices

variable {K : Type*} [Field K] {N : ℕ} {q : Kˣ}

open Matrix

/-- The matrix of a crossing acts on functions of a pair of colours as the step of a crossing. -/
theorem vecMul_crossingMatrix (hq : IsPrimitiveRoot (q : K) (N + 1)) (t : Bool) {d : ℕ} (hd : d ≤ N)
    {f : Pair N → K} {β : ℕ → ℕ → K} (h : ∀ X : Pair N, (X.1 + X.2 : ℕ) = d → f X = β X.1 X.2)
    {Y : Pair N} (hY : (Y.1 + Y.2 : ℕ) = d) :
    (f ᵥ* crossingMatrix N q t) Y = crossingStep (q : K) t β Y.1 Y.2 := by
  have hval : ∀ p ∈ antidiagonal d, p.1 % (N + 1) = p.1 ∧ p.2 % (N + 1) = p.2 := fun p hp => by
    rw [mem_antidiagonal] at hp
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  rw [vecMul, dotProduct, crossingStep, hY]
  symm
  refine sum_of_injOn (fun p => (Fin.ofNat (N + 1) p.1, Fin.ofNat (N + 1) p.2)) ?_
    (fun _ _ => mem_coe.2 (mem_univ _)) ?_ ?_
  · intro p hp p' hp' h'
    rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat,
      Fin.val_ofNat, (hval p hp).1, (hval p hp).2, (hval p' hp').1, (hval p' hp').2] at h'
    exact Prod.ext h'.1 h'.2
  · intro X _ hX
    rw [crossingMatrix, if_neg, mul_zero]
    exact fun h' => hX ⟨(X.1, X.2), mem_coe.2 (mem_antidiagonal.2 (h'.trans hY)), by simp⟩
  · intro p hp
    have h1 := hval p hp
    rw [mem_antidiagonal] at hp
    rw [h, crossingMatrix, Fin.val_ofNat, Fin.val_ofNat, h1.1, h1.2, if_pos (hp.trans hY.symm),
      crossingEntry_eq hq (by omega), crossingEntry_eq (by simpa using hq.inv) (by omega),
      Units.val_inv_eq_inv_val]
    rw [Fin.val_ofNat, Fin.val_ofNat, h1.1, h1.2, hp]

/-- The powers of the matrix of a crossing act as repeated steps. -/
theorem vecMul_crossingMatrix_pow (hq : IsPrimitiveRoot (q : K) (N + 1)) (t : Bool) {d : ℕ}
    (hd : d ≤ N) {f : Pair N → K} {β : ℕ → ℕ → K}
    (h : ∀ X : Pair N, (X.1 + X.2 : ℕ) = d → f X = β X.1 X.2) (n : ℕ) :
    ∀ Y : Pair N, (Y.1 + Y.2 : ℕ) = d →
      (f ᵥ* crossingMatrix N q t ^ n) Y = (crossingStep (q : K) t)^[n] β Y.1 Y.2 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro Y hY
    rw [pow_succ, ← vecMul_vecMul, vecMul_crossingMatrix hq t hd ih hY,
      Function.iterate_succ_apply']

/-- The sum for two bands as a sum over the ends of a vertical band. -/
theorem twoBandSum_eq_sum (hq : IsPrimitiveRoot (q : K) (N + 1)) (s t : Bool) (n m : ℕ) :
    twoBandSum N q s t n m = ∑ e ∈ range (N + 1), (crossingStep (q : K) t)^[m] (fun a b =>
      (q : K) ^ ((N - a - b) * (a + 1)) * (crossingStep (q : K) s)^[n]
        (fun _ y => if y = 0 then 1 else 0) b (N - a - b)) 0 e := by
  set γ : ℕ → ℕ → K := fun a b => (q : K) ^ ((N - a - b) * (a + 1)) *
    (crossingStep (q : K) s)^[n] (fun _ y => if y = 0 then 1 else 0) b (N - a - b) with hγ
  have h1 : ∀ c : Fin (N + 1), ∑ X : Pair N, (q : K) ^ (c * (N - X.1.rev + 1) : ℕ) *
      (crossingMatrix N q s ^ n) (X.1.rev, 0) (X.2, c) * (crossingMatrix N q t ^ m) X (0, c.rev) =
      (crossingStep (q : K) t)^[m] γ 0 c.rev := by
    intro c
    refine vecMul_crossingMatrix_pow hq t (d := N - c) (Nat.sub_le _ _) (f := fun X => (q : K) ^
      (c * (N - X.1.rev + 1) : ℕ) * (crossingMatrix N q s ^ n) (X.1.rev, 0) (X.2, c)) ?_ m
      (0, c.rev) (by simp [Fin.val_rev])
    intro X hX
    have hc := c.is_le
    have h2 := vecMul_crossingMatrix_pow hq s (d := N - X.1) (Nat.sub_le _ _)
      (f := Pi.single (X.1.rev, 0) 1) (β := fun _ y => if y = 0 then 1 else 0) ?_ n (X.2, c)
      (by dsimp only; omega)
    · have h3 : ((crossingMatrix N q s ^ n) (X.1.rev, 0) (X.2, c) : K) =
          (crossingStep (q : K) s)^[n] (fun _ y => if y = 0 then 1 else 0) X.2 c := by
        simpa using h2
      rw [h3, hγ]
      dsimp only
      rw [show N - X.1 - X.2 = (c : ℕ) by omega, Fin.val_rev,
        show N - (N + 1 - (X.1 + 1)) = X.1 by omega]
    · intro Z hZ
      rw [Pi.single_apply]
      refine if_congr ⟨fun h => by simp [h], fun h => ?_⟩ rfl rfl
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [Fin.val_rev]
        omega
      · simpa using h
  rw [← Fin.sum_univ_eq_sum_range (fun e => (crossingStep (q : K) t)^[m] γ 0 e),
    ← Equiv.sum_comp Fin.revPerm]
  refine Eq.trans ?_ (sum_congr rfl fun c _ => h1 c)
  rw [twoBandSum, ← Equiv.sum_comp Fin.revPerm]
  simp only [Fintype.sum_prod_type, Fin.revPerm_apply, Fin.rev_rev]
  refine (sum_congr rfl fun a _ => sum_comm).trans sum_comm

variable {v w : ℤ → ℕ → K}

/-- **The sum for two bands** as a pairing of two vectors. -/
theorem twoBandSum_eq_sum_mul (hq : IsPrimitiveRoot (q : K) (N + 1))
    (hv0 : ∀ j ≤ N, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j ≤ N, v (r + 1) j =
      ∑ i ∈ range (N + 1), twistSign (q : K) i * gaussBinom (q : K) j i * v r i)
    (hw0 : ∀ j ≤ N, w 0 j = if j = 0 then 1 else 0)
    (hw : ∀ r, ∀ j ≤ N, w (r + 1) j =
      ∑ i ∈ range (N + 1), twistSign (q : K)⁻¹ i * gaussBinom (q : K)⁻¹ j i * w r i)
    (s t : Bool) (n m : ℕ) : twoBandSum N q s t n m =
      ∑ j ∈ range (N + 1), v (if s then n else -n) j * w (if t then -m else m) j := by
  have h := (bandRelation_unit N (q : K)).iterate hq s n
  have hq0 := q.ne_zero
  rw [twoBandSum_eq_sum hq, sum_iterate_crossingStep hq hw0 hw]
  · refine sum_congr rfl fun e he => ?_
    rw [mem_range] at he
    have h1 : (q : K) ^ (e * (e + 1)) * (q : K)⁻¹ ^ e * (q : K) ^ (e * (N - e + 1)) = 1 := by
      have h2 : (q : K) ^ e * (q : K)⁻¹ ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      have h3 : (q : K) ^ (e * e) * (q : K) ^ (e * (N - e + 1)) = 1 := by
        rw [← pow_add, ← mul_add, show e + (N - e + 1) = N + 1 by omega, mul_comm, pow_mul,
          hq.pow_eq_one, one_pow]
      rw [mul_add_one, pow_add]
      linear_combination (q : K) ^ (e * e) * (q : K) ^ (e * (N - e + 1)) * h2 + h3
    rw [← twistSign_sq] at h1
    rw [Nat.sub_zero, Nat.sub_sub_self (by omega),
      iterate_crossingStep_zero hq hv0 hv s n e (by omega)]
    linear_combination v (if s then n else -n) e * w (if t then -m else m) e * h1
  · intro a b hab
    obtain ⟨c, hc⟩ : ∃ c, N = a + b + c + 1 := ⟨N - a - b - 1, by omega⟩
    have h1 := h b c (by omega)
    dsimp only
    rw [show N - (a + 1) - b = c by omega, show N - a - (b + 1) = c by omega,
      show N - a - b = c + 1 by omega]
    generalize (crossingStep (q : K) s)^[n] (fun _ y => if y = 0 then 1 else 0) = β at h1 ⊢
    change _ = 1 * (q : K) ^ (b + c) * β b c at h1
    rw [one_mul, pow_add, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (pow_ne_zero b hq0) h1
    have h3 : (q : K)⁻¹ * (q : K) ^ ((c + 1) * (a + 1)) = (q : K) ^ (c * (a + 1) + a) := by
      rw [show (c + 1) * (a + 1) = c * (a + 1) + a + 1 by ring, pow_succ', inv_mul_cancel_left₀ hq0]
    linear_combination -(q : K) ^ (c * (a + 1) + a) * h2 + β b (c + 1) * h3

end Matrices

open Complex ComplexConjugate in
/-- **The sum for two bands at the first root of unity** in terms of the powers of a full twist. -/
theorem twoBandSum_unitRoot {N : ℕ} {v : ℤ → ℕ → ℂ}
    (h0 : ∀ j < N + 1, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j < N + 1, v (r + 1) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot (N + 1)) j i * v r i)
    (q : ℂˣ) (hq : (q : ℂ) = unitRoot (N + 1)) (s t : Bool) (n m : ℕ) : twoBandSum N q s t n m =
      ∑ j ∈ range (N + 1), v (if s then n else -n) j * conj (v (if t then -m else m) j) := by
  have hr : IsPrimitiveRoot (q : ℂ) (N + 1) := hq ▸ isPrimitiveRoot_unitRoot N.succ_ne_zero
  have hv' : ∀ r, ∀ j ≤ N, v (r + 1) j =
      ∑ i ∈ range (N + 1), twistSign (q : ℂ) i * gaussBinom (q : ℂ) j i * v r i := by
    intro r j hj
    have h1 : ∀ i ∈ range (j + 1), twistEntry (unitRoot (N + 1)) j i * v r i =
        twistSign (q : ℂ) i * gaussBinom (q : ℂ) j i * v r i := fun i hi => by
      rw [mem_range] at hi
      rw [← hq, twistEntry_eq hr (by omega) hj]
    rw [hv r j (by omega), sum_congr rfl h1]
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    rw [gaussBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_mul]
  have hc := inv_eq_conj (hr.norm'_eq_one N.succ_ne_zero)
  refine twoBandSum_eq_sum_mul (w := fun r j => conj (v r j)) hr (fun j hj => h0 j (by omega)) hv'
    (fun j hj => ?_) (fun r j hj => ?_) s t n m
  · rw [h0 j (by omega)]
    split_ifs <;> simp
  · rw [hv' r j hj, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_gaussBinom, hc, twistSign, twistSign]
    simp

end KashaevVolumeConjecture.DoubleTwist

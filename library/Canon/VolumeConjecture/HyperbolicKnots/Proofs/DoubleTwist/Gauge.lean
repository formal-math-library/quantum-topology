/-
The open vertex sum of a double twist diagram in terms of the matrices of the crossings.
-/
import Canon.Lemmas.Links3.Proofs.ColoredJones.CrossingWeight
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.LineClosure
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.StateSum

/-!
# The normalised matrices of the crossings

The weight of a crossing is, up to a power of the variable and factors for the arcs that it joins,
an entry of the matrix `crossingMatrix`, which is a Laurent polynomial.  The factors of the arcs
cancel in the sum over the states, up to the power of `q` in `twoBandSum`.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.arcFactor`: the factor of two parallel arcs.
* `KashaevVolumeConjecture.DoubleTwist.framing`: the exponent of a crossing.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.weightMatrix_mul_arcFactor`: the weight of a crossing.
* `KashaevVolumeConjecture.DoubleTwist.Chart.sum_vertexWeight_eq_twoBandSum`: the open vertex sum.
-/

open Finset MelvinMorton ColoredJones.Tail Published3.Links.CrossingWeight

namespace KashaevVolumeConjecture.DoubleTwist

variable {K : Type*} [Field K] {N : ℕ}

/-- A product of consecutive factors of `(q)ₙ`. -/
theorem prod_range_one_sub_pow (q : K) (c k : ℕ) :
    (∏ i ∈ range k, (1 - q ^ (c + i + 1))) * qPochhammerSelf q c = qPochhammerSelf q (c + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ← add_assoc, QuiverSeries.qPochhammerSelf_succ', ← ih]
    ring

/-- The factor of two parallel arcs. -/
noncomputable def arcFactor (A : Kˣ) (q : K) (N x y : ℕ) : K :=
  qPochhammerSelf q (N - x) / qPochhammerSelf q x *
    (qPochhammerSelf q (N - y) / qPochhammerSelf q y) *
    ↑((-1 : Kˣ) ^ (y : ℤ) * A ^ ((2 * (x + y) - 2 * N - 2) * y : ℤ))

/-- Twice the number of pairs. -/
theorem two_mul_choose_two (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    linear_combination ih

variable {η A : Kˣ} {φ : PowerSeries ℤ →+* K}

/-- Signed powers of `A`. -/
theorem neg_one_zpow_mul_zpow (A : Kˣ) {s t a b : ℤ} (h : Even (s - t)) (hab : a = b) :
    (-1 : Kˣ) ^ s * A ^ a = (-1) ^ t * A ^ b := by
  rw [hab, ← sub_add_cancel s t, zpow_add, h.neg_one_zpow, one_mul]

/-- The weight of a crossing whose even strand is under. -/
theorem crossingWeight_mul_arcFactor_true (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) {x y x' y' : ℕ} (h : x + y = x' + y')
    (hx : x ≤ N) (hy : y ≤ N) (hx' : x' ≤ N) (hy' : y' ≤ N) :
    crossingWeight η A φ N x y (N - y') (N - x') * ↑(η ^ ((x : ℤ) - y + x' - y')) *
        arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x y =
      ↑(A ^ (-(N ^ 2 : ℤ))) * (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x' y' *
        crossingEntry N (A ^ (-4 : ℤ)) x y x') := by
  set q : K := ((A ^ (-4 : ℤ) : Kˣ) : K) with hq
  have hP (n : ℕ) : qPochhammerSelf q n ≠ 0 :=
    left_ne_zero_of_mul_eq_one (qPochhammerSelf_mul_map_invOfUnit q hφ n)
  have hI (n : ℕ) : φ (PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X n) 1) =
      (qPochhammerSelf q n)⁻¹ :=
    eq_inv_of_mul_eq_one_right (qPochhammerSelf_mul_map_invOfUnit q hφ n)
  rcases lt_or_ge x' y with hlt | hle
  · have h1 : crossingWeight η A φ N x y (N - y') (N - x') = 0 := by
      by_contra h'
      have := le_of_crossingWeight_ne_zero h'
      omega
    rw [h1, crossingEntry, FurtherTheorems.KnotsQuivers.gaussBinom_eq_zero _ hlt]
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain rfl : x = y' + k := by omega
  have h1 := tail_crossingWeight_eq (A := A) η hφ (n := N) (i := y' + k) (j := N - y') (k := k)
    (m₁ := y) (m₃ := N - (y + k : ℕ)) hx (Nat.sub_le _ _) (by omega) (by omega) (by omega)
  have h2 := FurtherTheorems.KnotsQuivers.gaussBinom_mul_qPochhammerSelf q y k
  have h3 := prod_range_one_sub_pow q (N - (y + k)) k
  rw [show N - (y + k) + k = N - y by omega] at h3
  rw [Nat.cast_sub hy'] at h1
  have h4 : η ^ (4 : ℤ) = -1 * A ^ (2 : ℤ) := by
    rw [neg_one_mul]
    exact_mod_cast hη
  have hU : A ^ ((N : ℤ) ^ 2 - 2 * ((N - (y' + k : ℕ)) * (N - (y + k : ℕ)) +
      (N - (N - y')) * y)) * η ^ (2 * k : ℤ) * η ^ ((y' + k : ℕ) - y + (y + k : ℕ) - y' : ℤ) *
      ((-1) ^ (y : ℤ) * A ^ ((2 * ((y' + k : ℕ) + y) - 2 * N - 2) * y : ℤ)) =
    A ^ (-(N ^ 2 : ℤ)) * ((-1) ^ (y' : ℤ) * A ^ ((2 * ((y + k : ℕ) + y') - 2 * N - 2) * y' : ℤ)) *
      ((-1) ^ ((y' + k + y : ℕ) : ℤ) * A ^ (-4 * (((y' + k + y).choose 2 : ℤ) +
        y * (N - (y + k : ℕ) + 1) - N * ((y' + k : ℕ) + y)))) := by
    have h5 : η ^ (2 * k : ℤ) * η ^ ((y' + k : ℕ) - y + (y + k : ℕ) - y' : ℤ) =
        (-1) ^ (k : ℤ) * A ^ (2 * k : ℤ) := by
      rw [← zpow_add, show 2 * (k : ℤ) + ((y' + k : ℕ) - y + (y + k : ℕ) - y' : ℤ) = 4 * k by
        push_cast; ring, zpow_mul, h4, mul_zpow, ← zpow_mul]
    have h6 := two_mul_choose_two (y' + k + y)
    rw [mul_assoc (A ^ _), h5]
    calc _ = (-1) ^ (k + y : ℤ) * A ^ ((N : ℤ) ^ 2 - 2 * ((N - (y' + k : ℕ)) * (N - (y + k : ℕ)) +
          (N - (N - y')) * y) + 2 * k + (2 * ((y' + k : ℕ) + y) - 2 * N - 2) * y) := by
          rw [zpow_add, zpow_add, zpow_add]
          ac_rfl
      _ = (-1) ^ (y' + (y' + k + y : ℕ) : ℤ) * A ^ (-(N ^ 2 : ℤ) +
          (2 * ((y + k : ℕ) + y') - 2 * N - 2) * y' + -4 * (((y' + k + y).choose 2 : ℤ) +
            y * (N - (y + k : ℕ) + 1) - N * ((y' + k : ℕ) + y))) := by
          refine neg_one_zpow_mul_zpow A ⟨-y', ?_⟩ ?_
          · push_cast
            ring
          · push_cast
            push_cast at h6
            linear_combination 2 * h6
      _ = _ := by
          rw [zpow_add, zpow_add, zpow_add]
          ac_rfl
  have hU' := congrArg Units.val hU
  have h7 : ((-1 : K) ^ (y' + k + y)) = (((-1 : Kˣ) ^ ((y' + k + y : ℕ) : ℤ) : Kˣ) : K) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [h1, hI, hI, hI, crossingEntry, arcFactor, arcFactor, h7, ← hq, Nat.add_sub_cancel_left,
    eq_div_of_mul_eq (mul_ne_zero (hP y) (hP k)) h2, eq_div_of_mul_eq (hP _) h3,
    Nat.sub_sub_self hy', ← zpow_mul]
  have n1 := hP (y' + k)
  have n2 := hP (N - (y' + k))
  have n3 := hP (y + k)
  have n4 := hP (N - (y + k))
  have n5 := hP y
  have n6 := hP y'
  have n7 := hP k
  simp only [Units.val_mul] at hU' ⊢
  field_simp
  linear_combination qPochhammerSelf q (N - y') * qPochhammerSelf q (N - y) * hU'

/-- The product `(q)ₙ` for the inverse of `q`. -/
theorem qPochhammerSelf_inv (A : Kˣ) (n : ℕ) :
    qPochhammerSelf (((A ^ (-4 : ℤ))⁻¹ : Kˣ) : K) n =
      ↑((-1 : Kˣ) ^ (n : ℤ) * A ^ (4 * ((n + 1).choose 2 : ℤ))) *
        qPochhammerSelf ((A ^ (-4 : ℤ) : Kˣ) : K) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (A : K) ≠ 0 := A.ne_zero
    have h1 : ((A : K) ^ (-4 : ℤ))⁻¹ ^ (n + 1) = (A : K) ^ (4 * (n + 1 : ℤ)) := by
      rw [← zpow_neg, ← zpow_natCast, ← zpow_mul]
      push_cast
      ring_nf
    have h2 : ((A : K) ^ (-4 : ℤ)) ^ (n + 1) = ((A : K) ^ (4 * (n + 1 : ℤ)))⁻¹ := by
      rw [← h1, inv_pow, inv_inv]
    rw [QuiverSeries.qPochhammerSelf_succ', QuiverSeries.qPochhammerSelf_succ', ih,
      Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]
    push_cast
    rw [h1, h2, mul_add 4 (n + 1 : ℤ), zpow_add₀ h0, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
      zpow_one]
    have h3 : (A : K) ^ (4 * (n + 1 : ℤ)) ≠ 0 := zpow_ne_zero _ h0
    generalize (A : K) ^ (4 * (n + 1 : ℤ)) = w at h3 ⊢
    linear_combination -(-1 : K) ^ (n : ℤ) * (A : K) ^ (4 * ((n + 1).choose 2 : ℤ)) *
      qPochhammerSelf ((A : K) ^ (-4 : ℤ)) n * mul_inv_cancel₀ h3

/-- The weight of a crossing whose odd strand is under. -/
theorem crossingWeight_mul_arcFactor_false
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) {x y x' y' : ℕ} (h : x + y = x' + y')
    (hx : x ≤ N) (hy : y ≤ N) (hx' : x' ≤ N) (hy' : y' ≤ N) :
    crossingWeight η A φ N y (N - y') (N - x') x * ↑(η ^ ((x : ℤ) - y + x' - y')) *
        arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x y =
      ↑(A ^ (N ^ 2 : ℤ)) * (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x' y' *
        crossingEntry N (A ^ (-4 : ℤ))⁻¹ y x y') := by
  have hQ := qPochhammerSelf_inv A
  set q : K := ((A ^ (-4 : ℤ) : Kˣ) : K) with hq
  set r : K := (((A ^ (-4 : ℤ))⁻¹ : Kˣ) : K) with hr
  have hP (n : ℕ) : qPochhammerSelf q n ≠ 0 :=
    left_ne_zero_of_mul_eq_one (qPochhammerSelf_mul_map_invOfUnit q hφ n)
  have hR (n : ℕ) : qPochhammerSelf r n ≠ 0 := by
    rw [hQ]
    exact mul_ne_zero (Units.ne_zero _) (hP n)
  have hI (n : ℕ) : φ (PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X n) 1) =
      (qPochhammerSelf q n)⁻¹ :=
    eq_inv_of_mul_eq_one_right (qPochhammerSelf_mul_map_invOfUnit q hφ n)
  rcases lt_or_ge y' x with hlt | hle
  · have h1 : crossingWeight η A φ N y (N - y') (N - x') x = 0 := by
      by_contra h'
      have := le_of_crossingWeight_ne_zero h'
      omega
    rw [h1, crossingEntry, FurtherTheorems.KnotsQuivers.gaussBinom_eq_zero _ hlt]
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain rfl : y = x' + k := by omega
  have h1 := tail_crossingWeight_eq (A := A) η hφ (n := N) (i := x' + k) (j := N - x') (k := k)
    (m₁ := N - (x + k : ℕ)) (m₃ := x) hy (Nat.sub_le _ _) (by omega) (by omega) (by omega)
  have h2 := FurtherTheorems.KnotsQuivers.gaussBinom_mul_qPochhammerSelf r x k
  have h3 := prod_range_one_sub_pow r (N - (x + k)) k
  rw [show N - (x + k) + k = N - x by omega] at h3
  rw [Nat.cast_sub hx'] at h1
  have c1 := Nat.cast_sub (R := ℤ) hx
  have c2 := Nat.cast_sub (R := ℤ) hy'
  have hU : A ^ ((N : ℤ) ^ 2 - 2 * ((N - (x' + k : ℕ)) * x +
      (N - (N - x')) * (N - (x + k : ℕ)))) * η ^ (2 * k : ℤ) *
      η ^ (x - (x' + k : ℕ) + x' - (x + k : ℕ) : ℤ) *
      ((-1) ^ ((x' + k : ℕ) : ℤ) *
        A ^ ((2 * (x + (x' + k : ℕ)) - 2 * N - 2) * (x' + k : ℕ) : ℤ)) *
      ((-1) ^ (x : ℤ) * A ^ (4 * ((x + 1).choose 2 : ℤ)) *
        ((-1) ^ (k : ℤ) * A ^ (4 * ((k + 1).choose 2 : ℤ))) *
        ((-1) ^ ((N - (x + k) : ℕ) : ℤ) * A ^ (4 * ((N - (x + k) + 1).choose 2 : ℤ)))) =
    A ^ (N ^ 2 : ℤ) * ((-1) ^ ((x + k : ℕ) : ℤ) *
        A ^ ((2 * (x' + (x + k : ℕ)) - 2 * N - 2) * (x + k : ℕ) : ℤ)) *
      ((-1) ^ ((x' + k + x : ℕ) : ℤ) * A ^ (4 * (((x' + k + x).choose 2 : ℤ) +
        x * (N - (x + k : ℕ) + 1) - N * ((x' + k : ℕ) + x)))) *
      ((-1) ^ ((x + k : ℕ) : ℤ) * A ^ (4 * ((x + k + 1).choose 2 : ℤ)) *
        ((-1) ^ ((N - x : ℕ) : ℤ) * A ^ (4 * ((N - x + 1).choose 2 : ℤ)))) := by
    have h5 : η ^ (2 * k : ℤ) * η ^ (x - (x' + k : ℕ) + x' - (x + k : ℕ) : ℤ) = 1 := by
      rw [← zpow_add, show 2 * (k : ℤ) + (x - (x' + k : ℕ) + x' - (x + k : ℕ) : ℤ) = 0 by
        push_cast; ring, zpow_zero]
    rw [mul_assoc (A ^ _), h5, mul_one]
    calc _ = (-1) ^ ((x' + k : ℕ) + x + k + (N - (x + k) : ℕ) : ℤ) *
          A ^ ((N : ℤ) ^ 2 - 2 * ((N - (x' + k : ℕ)) * x + (N - (N - x')) * (N - (x + k : ℕ))) +
          (2 * (x + (x' + k : ℕ)) - 2 * N - 2) * (x' + k : ℕ) + 4 * ((x + 1).choose 2 : ℤ) +
          4 * ((k + 1).choose 2 : ℤ) + 4 * ((N - (x + k) + 1).choose 2 : ℤ)) := by
          simp only [zpow_add]
          ac_rfl
      _ = (-1) ^ ((x + k : ℕ) + (x' + k + x : ℕ) + (x + k : ℕ) + (N - x : ℕ) : ℤ) *
          A ^ (N ^ 2 + (2 * (x' + (x + k : ℕ)) - 2 * N - 2) * (x + k : ℕ) +
            4 * (((x' + k + x).choose 2 : ℤ) + x * (N - (x + k : ℕ) + 1) - N * ((x' + k : ℕ) + x)) +
            4 * ((x + k + 1).choose 2 : ℤ) + 4 * ((N - x + 1).choose 2 : ℤ)) := by
          refine neg_one_zpow_mul_zpow A ⟨-(x + k : ℕ), ?_⟩ ?_
          · rw [c1, c2]
            push_cast
            ring
          · have t1 := two_mul_choose_two (x + 1)
            have t2 := two_mul_choose_two (k + 1)
            have t3 := two_mul_choose_two (N - (x + k) + 1)
            have t4 := two_mul_choose_two (x' + k + x)
            have t5 := two_mul_choose_two (x + k + 1)
            have t6 := two_mul_choose_two (N - x + 1)
            rw [Nat.cast_add, c2] at t3
            rw [Nat.cast_add, c1] at t6
            push_cast at t1 t2 t3 t4 t5 t6 ⊢
            linear_combination 2 * (t1 + t2 + t3 - t4 - t5 - t6)
      _ = _ := by
          simp only [zpow_add]
          ac_rfl
  have hU' := congrArg Units.val hU
  have h7 : ((-1 : K) ^ (x' + k + x)) = (((-1 : Kˣ) ^ ((x' + k + x : ℕ) : ℤ) : Kˣ) : K) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have h8 (z : ℤ) : (A ^ (-4 : ℤ))⁻¹ ^ z = A ^ (4 * z) := by
    rw [← zpow_neg, neg_neg, ← zpow_mul]
  rw [h1, hI, hI, hI, crossingEntry, arcFactor, arcFactor, h7, h8, ← hr, Nat.add_sub_cancel_left,
    eq_div_of_mul_eq (mul_ne_zero (hR x) (hR k)) h2, eq_div_of_mul_eq (hR _) h3,
    Nat.sub_sub_self hx', hQ, hQ, hQ, hQ, hQ]
  have n1 := hP (x' + k)
  have n2 := hP (N - (x' + k))
  have n3 := hP (x + k)
  have n4 := hP (N - (x + k))
  have n5 := hP x
  have n6 := hP x'
  have n7 := hP k
  simp only [Units.val_mul] at hU' ⊢
  field_simp
  linear_combination qPochhammerSelf q (N - x') * qPochhammerSelf q (N - x) * hU'

/-- The exponent of the framing at a crossing of either hand. -/
def framing (N : ℕ) (t : Bool) : ℤ := if t then -(N ^ 2 : ℤ) else N ^ 2

/-- The weights of the crossings are the entries of the matrices, up to factors of the arcs. -/
theorem weightMatrix_mul_arcFactor (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) (t : Bool) (X Y : Pair N) :
    weightMatrix η A φ N t X Y * arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N X.1 X.2 =
      ((A ^ framing N t : Kˣ) : K) * (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N Y.1 Y.2 *
        crossingMatrix N (A ^ (-4 : ℤ)) t X Y) := by
  rw [weightMatrix, crossingMatrix, framing]
  by_cases h : (X.1 + X.2 : ℕ) = Y.1 + Y.2
  · rw [if_pos h, if_pos (by exact_mod_cast h)]
    have h1 := Nat.lt_succ_iff.1 X.1.isLt
    have h2 := Nat.lt_succ_iff.1 X.2.isLt
    have h3 := Nat.lt_succ_iff.1 Y.1.isLt
    have h4 := Nat.lt_succ_iff.1 Y.2.isLt
    cases t
    · exact crossingWeight_mul_arcFactor_false hφ h h1 h2 h3 h4
    · exact crossingWeight_mul_arcFactor_true hη hφ h h1 h2 h3 h4
  · rw [if_neg h, if_neg (by exact_mod_cast h)]
    ring

/-- The same for the powers of the matrices. -/
theorem weightMatrix_pow_mul_arcFactor (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) (t : Bool) (n : ℕ) (X Y : Pair N) :
    (weightMatrix η A φ N t ^ n) X Y * arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N X.1 X.2 =
      ((A ^ framing N t : Kˣ) : K) ^ n * (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N Y.1 Y.2 *
        (crossingMatrix N (A ^ (-4 : ℤ)) t ^ n) X Y) := by
  induction n generalizing Y with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, Matrix.one_apply]
    split_ifs with h
    · rw [h, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun Z _ => ?_
    have h1 := weightMatrix_mul_arcFactor hη hφ t Z Y
    linear_combination weightMatrix η A φ N t Z Y * ih Z + ((A ^ framing N t : Kˣ) : K) ^ n *
      (crossingMatrix N (A ^ (-4 : ℤ)) t ^ n) X Z * h1

/-- A band keeps the number of strands. -/
theorem crossingMatrix_pow_eq_zero {R : Type*} [CommRing R] (q : Rˣ) (t : Bool) (n : ℕ)
    {X Y : Pair N} (h : (X.1 + X.2 : ℕ) ≠ Y.1 + Y.2) : (crossingMatrix N q t ^ n) X Y = 0 := by
  induction n generalizing Y with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    exact h rfl
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun Z _ => ?_
    by_cases h1 : (X.1 + X.2 : ℕ) = Z.1 + Z.2
    · rw [crossingMatrix, if_neg (h1 ▸ h), mul_zero]
    · rw [ih h1, zero_mul]

/-- The factors of the arcs at the ends of the two bands. -/
theorem arcFactor_mul_arcFactor (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) {b c : ℕ} (h : b + c ≤ N) :
    ↑(η ^ (-6 * (b + c : ℕ) + 2 * b - 2 * c : ℤ)) *
        (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N b c *
          arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N 0 (N - c)) =
      ↑(η ^ (-4 * N : ℤ)) * ((A ^ (-4 : ℤ) : Kˣ) : K) ^ (c * (N - (b + c) + 1)) *
        (arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N (b + c) 0 *
          arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N (N - (b + c)) b) := by
  have h4 : η ^ (4 : ℤ) = -1 * A ^ (2 : ℤ) := by
    rw [neg_one_mul]
    exact_mod_cast hη
  have c1 := Nat.cast_sub (R := ℤ) h
  have c2 := Nat.cast_sub (R := ℤ) (show c ≤ N by omega)
  have hU : η ^ (-6 * (b + c : ℕ) + 2 * b - 2 * c : ℤ) *
      ((-1) ^ (c : ℤ) * A ^ ((2 * (b + c) - 2 * N - 2) * c : ℤ) *
        ((-1) ^ ((N - c : ℕ) : ℤ) *
          A ^ ((2 * ((0 : ℕ) + (N - c : ℕ)) - 2 * N - 2) * (N - c : ℕ) : ℤ))) =
      η ^ (-4 * N : ℤ) * A ^ (-4 * ((c * (N - (b + c) + 1) : ℕ) : ℤ)) *
      ((-1) ^ ((0 : ℕ) : ℤ) * A ^ ((2 * ((b + c : ℕ) + (0 : ℕ)) - 2 * N - 2) * (0 : ℕ) : ℤ) *
        ((-1) ^ (b : ℤ) * A ^ ((2 * ((N - (b + c) : ℕ) + b) - 2 * N - 2) * b : ℤ))) := by
    have h5 : η ^ (-6 * (b + c : ℕ) + 2 * b - 2 * c : ℤ) =
        (-1) ^ (-b - 2 * c : ℤ) * A ^ (2 * (-b - 2 * c) : ℤ) := by
      rw [show (-6 * (b + c : ℕ) + 2 * b - 2 * c : ℤ) = 4 * (-b - 2 * c) by push_cast; ring,
        zpow_mul, h4, mul_zpow, ← zpow_mul]
    have h6 : η ^ (-4 * N : ℤ) = (-1) ^ (-N : ℤ) * A ^ (2 * -N : ℤ) := by
      rw [show (-4 * N : ℤ) = 4 * -N by ring, zpow_mul, h4, mul_zpow, ← zpow_mul]
    rw [h5, h6]
    calc _ = (-1) ^ (-b - 2 * c + c + (N - c : ℕ) : ℤ) * A ^ (2 * (-b - 2 * c) +
          (2 * (b + c) - 2 * N - 2) * c +
            (2 * ((0 : ℕ) + (N - c : ℕ)) - 2 * N - 2) * (N - c : ℕ) : ℤ) := by
          rw [zpow_add, zpow_add, zpow_add, zpow_add]
          ac_rfl
      _ = (-1) ^ (-N + (0 : ℕ) + b : ℤ) * A ^ (2 * -N +
          -4 * ((c * (N - (b + c) + 1) : ℕ) : ℤ) +
          (2 * ((b + c : ℕ) + (0 : ℕ)) - 2 * N - 2) * (0 : ℕ) +
          (2 * ((N - (b + c) : ℕ) + b) - 2 * N - 2) * b : ℤ) := by
          refine neg_one_zpow_mul_zpow A ⟨N - b - c, ?_⟩ ?_
          · rw [c2]
            push_cast
            ring
          · rw [Nat.cast_mul, Nat.cast_add (N - (b + c)), c1, c2]
            push_cast
            ring
      _ = _ := by
          rw [zpow_add, zpow_add, zpow_add, zpow_add, zpow_add]
          ac_rfl
  have hU' := congrArg Units.val hU
  have hP (n : ℕ) : qPochhammerSelf ((A ^ (-4 : ℤ) : Kˣ) : K) n ≠ 0 :=
    left_ne_zero_of_mul_eq_one (qPochhammerSelf_mul_map_invOfUnit _ hφ n)
  have h8 : ((A ^ (-4 : ℤ) : Kˣ) : K) ^ (c * (N - (b + c) + 1)) =
      ((A ^ (-4 * ((c * (N - (b + c) + 1) : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [h8]
  generalize hq : ((A ^ (-4 : ℤ) : Kˣ) : K) = q at hP ⊢
  rw [arcFactor, arcFactor, arcFactor, arcFactor, Nat.sub_sub_self h, Nat.sub_sub_self
    (show c ≤ N by omega), Nat.sub_zero]
  have n1 := hP (b + c)
  have n2 := hP (N - (b + c))
  have n3 := hP (N - c)
  have n4 := hP c
  have n5 := hP b
  have n6 := hP 0
  simp only [Units.val_mul] at hU' ⊢
  field_simp
  linear_combination qPochhammerSelf q (N - b) * qPochhammerSelf q N * hU'

/-- The factors of the arcs do not vanish. -/
theorem arcFactor_ne_zero (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) (x y : ℕ) :
    arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x y ≠ 0 := by
  have hP (n : ℕ) : qPochhammerSelf ((A ^ (-4 : ℤ) : Kˣ) : K) n ≠ 0 :=
    left_ne_zero_of_mul_eq_one (qPochhammerSelf_mul_map_invOfUnit _ hφ n)
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (hP _) (hP _)) (div_ne_zero (hP _) (hP _)))
    (Units.ne_zero _)

/-- **The open vertex sum of a diagram with two bands** as a sum over the ends of the bands. -/
theorem Chart.sum_vertexWeight_eq_twoBandSum {D : Diagram.PD} {n m : ℕ} (C : Chart D n m)
    (hη : η ^ 4 = -A ^ 2) (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Kˣ) : K)) {p q : Bool}
    (hp : ∀ i, D.oddOver (C.crossing (.inl i)) = p)
    (hq : ∀ j, D.oddOver (C.crossing (.inr j)) = q) :
    ∑ c ∈ (D.vertexStates N).filter (fun c => c (C.crossing (.inl 0), 1) = 0),
        D.vertexWeight η A φ C.turn N c =
      ↑(η ^ (-4 * N : ℤ) * A ^ (framing N p * (n + 1 : ℕ) + framing N (!q) * (m + 1 : ℕ))) *
        twoBandSum N (A ^ (-4 : ℤ)) p (!q) (n + 1) (m + 1) := by
  rw [C.sum_vertexWeight η A φ hp hq, twoBandSum, mul_sum, zpow_add, zpow_mul A, zpow_mul A,
    zpow_natCast, zpow_natCast]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  have h1 := weightMatrix_pow_mul_arcFactor (N := N) hη hφ p (n + 1) (x, 0) X
  have h2 := weightMatrix_pow_mul_arcFactor (N := N) hη hφ (!q) (m + 1) (x.rev, X.1) (0, X.2.rev)
  have n1 := arcFactor_ne_zero (N := N) hφ x 0
  have n2 := arcFactor_ne_zero (N := N) hφ (N - x) X.1
  have hr (i : Fin (N + 1)) : (i.rev : ℕ) = N - i := by
    rw [Fin.val_rev]
    omega
  simp only [hr, Fin.val_zero] at h1 h2
  by_cases h : (x : ℕ) = X.1 + X.2
  · have h3 := arcFactor_mul_arcFactor (N := N) hη hφ (b := X.1) (c := X.2)
      (by have := x.isLt; omega)
    rw [← h] at h3
    refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h3 ⊢
    generalize ((η ^ (-6 * (x : ℕ) + 2 * (X.1 : ℕ) - 2 * (X.2 : ℕ) : ℤ) : Kˣ) : K) = e at h3 ⊢
    generalize (weightMatrix η A φ N p ^ (n + 1)) (x, 0) X = W1 at h1 ⊢
    generalize (weightMatrix η A φ N (!q) ^ (m + 1)) (x.rev, X.1) (0, X.2.rev) = W2 at h2 ⊢
    generalize (crossingMatrix N (A ^ (-4 : ℤ)) p ^ (n + 1)) (x, 0) X = M1 at h1 ⊢
    generalize (crossingMatrix N (A ^ (-4 : ℤ)) (!q) ^ (m + 1)) (x.rev, X.1) (0, X.2.rev) = M2
      at h2 ⊢
    generalize arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N x 0 = g1 at h1 h3 ⊢
    generalize arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N X.1 X.2 = g2 at h1 h3
    generalize arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N (N - x) X.1 = g3 at h2 h3 ⊢
    generalize arcFactor A ((A ^ (-4 : ℤ) : Kˣ) : K) N 0 (N - X.2) = g4 at h2 h3
    generalize ((A ^ framing N p : Kˣ) : K) ^ (n + 1) = F1 at h1 ⊢
    generalize ((A ^ framing N (!q) : Kˣ) : K) ^ (m + 1) = F2 at h2 ⊢
    linear_combination e * W2 * g3 * h1 + e * F1 * g2 * M1 * h2 + F1 * F2 * M1 * M2 * h3
  · rw [crossingMatrix_pow_eq_zero _ _ _ (by simpa using h), mul_zero, mul_zero] at h1
    rw [crossingMatrix_pow_eq_zero _ _ _ (by simpa using h), (mul_eq_zero.1 h1).resolve_right n1]
    ring

end KashaevVolumeConjecture.DoubleTwist

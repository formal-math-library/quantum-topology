import Canon.Topology.Knot.TriplyGraded.TorusRecursion
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Hogancamp–Mellit recursion

* The five rules for the recursion run in a commutative ring, the fifth in the form of the
  source once `(1 - q) c = 1`; the recursion commutes with ring homomorphisms and is symmetric on
  two sequences with equally many ones.
* Values: `p(1ˡ, 1ˡ)`, the unknot `p(0, 0)`, the Hopf link `p(00, 00)`, the trefoil `p(00, 000)`,
  and the same at integers that tell the rules apart.
* The ring of values: the geometric series inverts `1 - q`, `tInv` inverts `t`, `q` and `1 + a`
  are not invertible, and evaluations at rational numbers separate `q`, `t`, `tInv` and `a`.
* The family: the five rules as the source states them, uniqueness of a family that obeys them,
  the values above, the values `p(10, 10)`, `p(110, 011)` and `p(011, 110)` in which rules (5),
  (3) and (4) leave their trace, and the semiring `ℕ[q, t, t⁻¹, a, (1 - q)⁻¹]` that contains all
  values.
* The comparison with `HogancampMellit.poly`, the same recursion in the field `ℚ(q, t, a)`.
-/

namespace TriplyGraded

namespace Sanity

/-! ### Inversions of a binary sequence -/

/-- The sequence `10` has one inversion. -/
theorem binaryInversions_true_false : binaryInversions [true, false] = 1 := by
  decide

/-- The sequence `1100` has four inversions and the sorted sequence `0011` has none. -/
theorem binaryInversions_sorted :
    binaryInversions [true, true, false, false] = 4 ∧
      binaryInversions [false, false, true, true] = 0 := by
  decide

/-- Moving a zero from the end of a sequence to its front removes one inversion for each one of
the sequence. -/
theorem binaryInversions_cons_false_add (u : List Bool) :
    binaryInversions (false :: u) + u.count true = binaryInversions (u ++ [false]) := by
  rw [binaryInversions_concat_false, binaryInversions]

/-! ### The recursion in a commutative ring -/

section Generic

variable {K : Type*} [CommRing K] (q t tInv a c : K)

/-- Rule (1), first half: the value on the empty sequence and a sequence of length `n`. -/
theorem rec_nil_left (w : List Bool) :
    hogancampMellitRec q t tInv a c [] w = ((1 + a) * c) ^ w.length := by
  rw [hogancampMellitRec]
  simp

/-- Rule (1), second half. -/
theorem rec_nil_right (v : List Bool) :
    hogancampMellitRec q t tInv a c v [] = ((1 + a) * c) ^ v.length := by
  rw [hogancampMellitRec]
  rcases h : v.getLast? with _ | b
  · simp [List.getLast?_eq_none_iff.mp h]
  · cases b <;> simp

/-- Rule (2): `p(v1, w1) = (t ^ |v| + a) p(v, w)`. -/
theorem rec_concat_true_true (v w : List Bool) :
    hogancampMellitRec q t tInv a c (v ++ [true]) (w ++ [true]) =
      (t ^ v.count true + a) * hogancampMellitRec q t tInv a c v w := by
  rw [hogancampMellitRec]
  split <;> simp_all

/-- Rule (3): `p(v0, w1) = p(v, 1w)`. -/
theorem rec_concat_false_true (v w : List Bool) :
    hogancampMellitRec q t tInv a c (v ++ [false]) (w ++ [true]) =
      hogancampMellitRec q t tInv a c v (true :: w) := by
  rw [hogancampMellitRec]
  split <;> simp_all

/-- Rule (4): `p(v1, w0) = p(1v, w)`. -/
theorem rec_concat_true_false (v w : List Bool) :
    hogancampMellitRec q t tInv a c (v ++ [true]) (w ++ [false]) =
      hogancampMellitRec q t tInv a c (true :: v) w := by
  rw [hogancampMellitRec]
  split <;> simp_all

/-- Rule (5) when `v` has a one. -/
theorem rec_concat_false_false (v w : List Bool) (h : true ∈ v) :
    hogancampMellitRec q t tInv a c (v ++ [false]) (w ++ [false]) =
      tInv ^ v.count true * hogancampMellitRec q t tInv a c (true :: v) (true :: w) +
        q * tInv ^ v.count true * hogancampMellitRec q t tInv a c (false :: v) (false :: w) := by
  rw [hogancampMellitRec]
  split <;> simp_all

/-- Rule (5) solved for `p(v0, w0)` when `v` has no one. -/
theorem rec_concat_false_false_of_not (v w : List Bool) (h : true ∉ v) :
    hogancampMellitRec q t tInv a c (v ++ [false]) (w ++ [false]) =
      c * hogancampMellitRec q t tInv a c (true :: v) (true :: w) := by
  rw [hogancampMellitRec]
  split <;> simp_all

/-- Rule (5) as the source states it, for two sequences with equally many ones, zero sequences
included: it holds as soon as `c` inverts `1 - q`. -/
theorem rec_concat_false_false_of_count_eq (hc : (1 - q) * c = 1) (v w : List Bool)
    (h : v.count true = w.count true) :
    hogancampMellitRec q t tInv a c (v ++ [false]) (w ++ [false]) =
      tInv ^ v.count true * hogancampMellitRec q t tInv a c (true :: v) (true :: w) +
        q * tInv ^ v.count true * hogancampMellitRec q t tInv a c (false :: v) (false :: w) := by
  by_cases hv : true ∈ v
  · exact rec_concat_false_false q t tInv a c v w hv
  · have hv0 : v.count true = 0 := List.count_eq_zero_of_not_mem hv
    have hw0 : w.count true = 0 := by rw [← h, hv0]
    rw [HogancampMellit.cons_false_eq_append_false hv0,
      HogancampMellit.cons_false_eq_append_false hw0,
      rec_concat_false_false_of_not q t tInv a c v w hv, hv0, pow_zero]
    linear_combination hogancampMellitRec q t tInv a c (true :: v) (true :: w) * hc

/-- The recursion commutes with ring homomorphisms. -/
theorem map_rec {L : Type*} [CommRing L] (φ : K →+* L) (v w : List Bool) :
    φ (hogancampMellitRec q t tInv a c v w) =
      hogancampMellitRec (φ q) (φ t) (φ tInv) (φ a) (φ c) v w := by
  induction v, w using HogancampMellit.pair_induction with
  | nil_left w => simp [rec_nil_left]
  | nil_right v => simp [rec_nil_right]
  | tt v w ih => simp [rec_concat_true_true, ih]
  | ft v w ih => simp [rec_concat_false_true, ih]
  | tf v w ih => simp [rec_concat_true_false, ih]
  | ff₀ v w h0 ih =>
    have hv : true ∉ v := List.count_eq_zero.mp h0
    simp [rec_concat_false_false_of_not _ _ _ _ _ v w hv, ih]
  | ff v w h0 ih1 ih2 =>
    have hv : true ∈ v := List.count_pos_iff.mp (Nat.pos_of_ne_zero h0)
    simp [rec_concat_false_false _ _ _ _ _ v w hv, ih1, ih2]

/-- On two sequences with equally many ones the recursion is symmetric in the two sequences. -/
theorem rec_comm (v w : List Bool) (h : v.count true = w.count true) :
    hogancampMellitRec q t tInv a c v w = hogancampMellitRec q t tInv a c w v := by
  induction v, w using HogancampMellit.pair_induction with
  | nil_left w => rw [rec_nil_left, rec_nil_right]
  | nil_right v => rw [rec_nil_left, rec_nil_right]
  | tt v w ih =>
    have h' : v.count true = w.count true := by simpa using h
    rw [rec_concat_true_true, rec_concat_true_true, ih h', h']
  | ft v w ih => rw [rec_concat_false_true, rec_concat_true_false, ih (by simpa using h)]
  | tf v w ih => rw [rec_concat_true_false, rec_concat_false_true, ih (by simpa using h)]
  | ff₀ v w h0 ih =>
    have hvw : v.count true = w.count true := by simpa using h
    have hv : true ∉ v := List.count_eq_zero.mp h0
    have hw : true ∉ w := List.count_eq_zero.mp (by rw [← hvw, h0])
    rw [rec_concat_false_false_of_not _ _ _ _ _ v w hv,
      rec_concat_false_false_of_not _ _ _ _ _ w v hw, ih (by simpa using h)]
  | ff v w h0 ih1 ih2 =>
    have hvw : v.count true = w.count true := by simpa using h
    have hv : true ∈ v := List.count_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have hw : true ∈ w := List.count_pos_iff.mp (Nat.pos_of_ne_zero (by rwa [← hvw]))
    rw [rec_concat_false_false _ _ _ _ _ v w hv, rec_concat_false_false _ _ _ _ _ w v hw,
      ih1 (by simpa using h), ih2 (by simpa using h), hvw]

/-- The value on two empty sequences is `1`. -/
theorem rec_nil_nil : hogancampMellitRec q t tInv a c [] [] = 1 := by
  rw [rec_nil_left]
  simp

/-- `p(1, 1) = 1 + a`. -/
theorem rec_true_true : hogancampMellitRec q t tInv a c [true] [true] = 1 + a := by
  have h := rec_concat_true_true q t tInv a c [] []
  rw [List.nil_append, rec_nil_nil] at h
  rw [h]
  simp

/-- The unknot: `p(0, 0) = (1 + a) (1 - q)⁻¹`. -/
theorem rec_false_false : hogancampMellitRec q t tInv a c [false] [false] = c * (1 + a) := by
  have h := rec_concat_false_false_of_not q t tInv a c [] [] (by simp)
  rw [List.nil_append, rec_true_true] at h
  exact h

/-- `p(11, 11) = (t + a) (1 + a)`. -/
theorem rec_true_true_true_true :
    hogancampMellitRec q t tInv a c [true, true] [true, true] = (t + a) * (1 + a) := by
  have h := rec_concat_true_true q t tInv a c [true] [true]
  rw [rec_true_true] at h
  simpa using h

/-- `p(1ˡ, 1ˡ) = (1 + a) (t + a) ⋯ (t ^ (l - 1) + a)`, Example 4.7 of Hogancamp and Mellit. -/
theorem rec_replicate_true (l : ℕ) :
    hogancampMellitRec q t tInv a c (List.replicate l true) (List.replicate l true) =
      ∏ i ∈ Finset.range l, (t ^ i + a) := by
  induction l with
  | zero => simp [rec_nil_nil]
  | succ l ih =>
    rw [List.replicate_succ', rec_concat_true_true, ih, Finset.prod_range_succ, mul_comm]
    simp

/-- `p(01, 01) = (1 + a) ^ 2 (1 - q)⁻¹`. -/
theorem rec_false_true_false_true :
    hogancampMellitRec q t tInv a c [false, true] [false, true] = (1 + a) * (c * (1 + a)) := by
  have h := rec_concat_true_true q t tInv a c [false] [false]
  rw [rec_false_false] at h
  simpa using h

/-- `p(10, 10) = t⁻¹ (1 + a) (t + a + q (1 + a) (1 - q)⁻¹)`. -/
theorem rec_true_false_true_false :
    hogancampMellitRec q t tInv a c [true, false] [true, false] =
      tInv * (1 + a) * (t + a + q * c * (1 + a)) := by
  have h := rec_concat_false_false q t tInv a c [true] [true] (by simp)
  rw [rec_true_true_true_true, rec_false_true_false_true] at h
  simp only [List.singleton_append, List.count_singleton_self, pow_one] at h
  rw [h]
  ring

/-- The Hopf link `T(2, 2)`: the value `p(00, 00)`. -/
theorem rec_hopf :
    hogancampMellitRec q t tInv a c [false, false] [false, false] =
      c * (tInv * (1 + a) * (t + a + q * c * (1 + a))) := by
  have h := rec_concat_false_false_of_not q t tInv a c [false] [false] (by simp)
  rw [rec_true_false_true_false] at h
  exact h

/-- `p(10, 01) = 1 + a`: rules (3) and (4) move the ones to the front. -/
theorem rec_true_false_false_true :
    hogancampMellitRec q t tInv a c [true, false] [false, true] = 1 + a := by
  have h1 := rec_concat_false_true q t tInv a c [true] [false]
  have h2 := rec_concat_true_false q t tInv a c [] [true]
  simp only [List.nil_append, List.cons_append] at h1 h2
  rw [h1, h2, rec_true_true]

/-- The trefoil `T(2, 3)`: the value `p(00, 000)`. -/
theorem rec_trefoil :
    hogancampMellitRec q t tInv a c [false, false] [false, false, false] =
      c * (tInv * (1 + a) * (t + a + q)) := by
  have h1 := rec_concat_false_false_of_not q t tInv a c [false] [false, false] (by simp)
  have h2 := rec_concat_false_false q t tInv a c [true] [true, false] (by simp)
  have h3 := rec_concat_true_false q t tInv a c [true] [true, true]
  have h4 := rec_concat_true_false q t tInv a c [false] [false, true]
  simp only [List.nil_append, List.cons_append, List.count_singleton_self, pow_one]
    at h1 h2 h3 h4
  rw [h1, h2, h3, h4, rec_true_true_true_true, rec_true_false_false_true]
  ring

/-- `p(110, 011) = (t + a) (1 + a)`: rule (3) puts the one at the front of `w`. -/
theorem rec_true_true_false_false_true_true :
    hogancampMellitRec q t tInv a c [true, true, false] [false, true, true] =
      (t + a) * (1 + a) := by
  have h1 := rec_concat_false_true q t tInv a c [true, true] [false, true]
  have h2 := rec_concat_true_true q t tInv a c [true] [true, false]
  have h3 := rec_concat_true_false q t tInv a c [] [true]
  simp only [List.nil_append, List.cons_append, List.count_singleton_self, pow_one]
    at h1 h2 h3
  rw [h1, h2, h3, rec_true_true]

/-- `p(011, 110) = (t + a) (1 + a)`: rule (4) puts the one at the front of `v`. -/
theorem rec_false_true_true_true_true_false :
    hogancampMellitRec q t tInv a c [false, true, true] [true, true, false] =
      (t + a) * (1 + a) := by
  have h1 := rec_concat_true_false q t tInv a c [false, true] [true, true]
  have h2 := rec_concat_true_true q t tInv a c [true, false] [true]
  have h3 := rec_concat_false_true q t tInv a c [true] []
  simp only [List.nil_append, List.cons_append, List.count_cons_self, List.count_singleton]
    at h1 h2 h3
  rw [h1, h2, h3, rec_true_true]
  simp

end Generic

/-! ### The recursion at integers

The recursion run in `ℤ` with `q = 2`, `t = 3`, `a = 7` and the integers `5` and `11` in the
places of `t⁻¹` and `(1 - q)⁻¹`: five distinct values, so that each rule leaves its own trace in
the numbers below. -/

/-- Rule (2) at integers: `p(1, 1) = 3 ^ 0 + 7`. -/
theorem rec_int_true_true : hogancampMellitRec (2 : ℤ) 3 5 7 11 [true] [true] = 8 := by
  rw [rec_true_true]
  norm_num

/-- Rule (2) at integers: `p(11, 11) = (3 + 7) * 8`. -/
theorem rec_int_true_true_true_true :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [true, true] [true, true] = 80 := by
  rw [rec_true_true_true_true]
  norm_num

/-- Rule (1) at integers: `p(∅, 00) = (8 * 11) ^ 2`. -/
theorem rec_int_nil_false_false :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [] [false, false] = 7744 := by
  rw [rec_nil_left]
  norm_num

/-- Rule (1) at integers: `p(00, ∅) = (8 * 11) ^ 2`. -/
theorem rec_int_false_false_nil :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [false, false] [] = 7744 := by
  rw [rec_nil_right]
  norm_num

/-- Rule (5) for zero sequences at integers: `p(0, 0) = 11 * 8`. -/
theorem rec_int_false_false : hogancampMellitRec (2 : ℤ) 3 5 7 11 [false] [false] = 88 := by
  rw [rec_false_false]
  norm_num

/-- Rule (5) at integers: `p(10, 10) = 5 * 80 + 2 * 5 * 704`. -/
theorem rec_int_true_false_true_false :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [true, false] [true, false] = 7440 := by
  rw [rec_true_false_true_false]
  norm_num

/-- The Hopf link at integers. -/
theorem rec_int_hopf :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [false, false] [false, false] = 81840 := by
  rw [rec_hopf]
  norm_num

/-- The trefoil at integers. -/
theorem rec_int_trefoil :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [false, false] [false, false, false] = 5280 := by
  rw [rec_trefoil]
  norm_num

/-- Rule (3) at integers: `p(110, 011) = p(11, 101) = 80`. -/
theorem rec_int_true_true_false_false_true_true :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [true, true, false] [false, true, true] = 80 := by
  rw [rec_true_true_false_false_true_true]
  norm_num

/-- Rule (4) at integers: `p(011, 110) = p(101, 11) = 80`. -/
theorem rec_int_false_true_true_true_true_false :
    hogancampMellitRec (2 : ℤ) 3 5 7 11 [false, true, true] [true, true, false] = 80 := by
  rw [rec_false_true_true_true_true_false]
  norm_num

/-! ### The ring of values -/

section Ring

open HogancampMellitRing

/-- The geometric series inverts `1 - q`. -/
theorem one_sub_q_mul_invOneSubQ : (1 - q) * invOneSubQ = 1 := by
  rw [mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one _

/-- Every coefficient of the geometric series is `1`. -/
theorem coeff_invOneSubQ (n : ℕ) : PowerSeries.coeff n invOneSubQ = 1 := by
  simp [invOneSubQ]

/-- The element `tInv` is the inverse of `t`. -/
theorem t_mul_tInv : t * tInv = 1 := by
  rw [t, tInv, ← map_mul, ← LaurentPolynomial.T_add]
  simp

/-- The variable `q` is not invertible: the ring is not a ring of rational functions. -/
theorem not_isUnit_q : ¬ IsUnit q := by
  intro h
  have h0 := h.map (PowerSeries.constantCoeff (R := LaurentPolynomial (Polynomial ℤ)))
  rw [q, PowerSeries.constantCoeff_X] at h0
  exact not_isUnit_zero h0

/-- Evaluation of a series at `q = 0`, `t = t₀` and `a = a₀`, for rational numbers `t₀ ≠ 0` and
`a₀`. -/
noncomputable def evalAt (t₀ : ℚˣ) (a₀ : ℚ) : HogancampMellitRing →+* ℚ :=
  (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) a₀) t₀).comp
    PowerSeries.constantCoeff

/-- The evaluation sends `q` to `0`. -/
theorem evalAt_q (t₀ : ℚˣ) (a₀ : ℚ) : evalAt t₀ a₀ q = 0 := by
  simp [evalAt, q]

/-- The evaluation sends `t` to `t₀`. -/
theorem evalAt_t (t₀ : ℚˣ) (a₀ : ℚ) : evalAt t₀ a₀ t = t₀ := by
  simp [evalAt, t]

/-- The evaluation sends `tInv` to the inverse of `t₀`. -/
theorem evalAt_tInv (t₀ : ℚˣ) (a₀ : ℚ) : evalAt t₀ a₀ tInv = (t₀ : ℚ)⁻¹ := by
  simp [evalAt, tInv]

/-- The evaluation sends `a` to `a₀`. -/
theorem evalAt_a (t₀ : ℚˣ) (a₀ : ℚ) : evalAt t₀ a₀ a = a₀ := by
  simp [evalAt, a]

/-- The evaluation sends the geometric series to `1`. -/
theorem evalAt_invOneSubQ (t₀ : ℚˣ) (a₀ : ℚ) : evalAt t₀ a₀ invOneSubQ = 1 := by
  simp [evalAt, invOneSubQ]

/-- The elements `t` and `tInv` are different. -/
theorem t_ne_tInv : t ≠ tInv := by
  intro h
  have h2 := congrArg (evalAt (Units.mk0 2 two_ne_zero) 0) h
  rw [evalAt_t, evalAt_tInv] at h2
  norm_num at h2

/-- The elements `q`, `t` and `a` are pairwise different. -/
theorem q_ne_t_and_q_ne_a_and_t_ne_a : q ≠ t ∧ q ≠ a ∧ t ≠ a := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := congrArg (evalAt (Units.mk0 2 two_ne_zero) 3) h
    rw [evalAt_q, evalAt_t] at h2
    norm_num at h2
  · have h2 := congrArg (evalAt (Units.mk0 2 two_ne_zero) 3) h
    rw [evalAt_q, evalAt_a] at h2
    norm_num at h2
  · have h2 := congrArg (evalAt (Units.mk0 2 two_ne_zero) 3) h
    rw [evalAt_t, evalAt_a] at h2
    norm_num at h2

/-- The natural numbers embed into the ring: it has characteristic zero. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → HogancampMellitRing) := by
  intro m n h
  have h2 := congrArg (evalAt 1 0) h
  rw [map_natCast, map_natCast] at h2
  exact_mod_cast h2

/-- The number `2` is not invertible: the coefficients are integers, not rational numbers. -/
theorem not_isUnit_two : ¬ IsUnit (2 : HogancampMellitRing) := by
  intro h
  have h0 := h.map ((LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (RingHom.id ℤ) 0)
    (1 : ℤˣ)).comp PowerSeries.constantCoeff)
  rw [map_ofNat] at h0
  have h1 := Int.isUnit_iff.mp h0
  omega

/-- The element `1 + a` is not invertible. -/
theorem not_isUnit_one_add_a : ¬ IsUnit (1 + a) := by
  intro h
  have h0 := h.map (evalAt 1 (-1))
  rw [map_add, map_one, evalAt_a] at h0
  norm_num at h0

end Ring

/-! ### The family -/

section Family

open HogancampMellitRing

/-- Rule (1): `p(∅, 0ⁿ) = ((1 + a) / (1 - q)) ^ n`. -/
theorem family_nil_replicate (n : ℕ) :
    hogancampMellitFamily [] (List.replicate n false) = ((1 + a) * invOneSubQ) ^ n := by
  rw [hogancampMellitFamily, rec_nil_left, List.length_replicate]

/-- Rule (1): `p(0ᵐ, ∅) = ((1 + a) / (1 - q)) ^ m`. -/
theorem family_replicate_nil (m : ℕ) :
    hogancampMellitFamily (List.replicate m false) [] = ((1 + a) * invOneSubQ) ^ m := by
  rw [hogancampMellitFamily, rec_nil_right, List.length_replicate]

/-- Rule (2): `p(v1, w1) = (t ^ |v| + a) p(v, w)`. -/
theorem family_concat_true_true (v w : List Bool) :
    hogancampMellitFamily (v ++ [true]) (w ++ [true]) =
      (t ^ v.count true + a) * hogancampMellitFamily v w :=
  rec_concat_true_true _ _ _ _ _ v w

/-- Rule (3): `p(v0, w1) = p(v, 1w)`. -/
theorem family_concat_false_true (v w : List Bool) :
    hogancampMellitFamily (v ++ [false]) (w ++ [true]) = hogancampMellitFamily v (true :: w) :=
  rec_concat_false_true _ _ _ _ _ v w

/-- Rule (4): `p(v1, w0) = p(1v, w)`. -/
theorem family_concat_true_false (v w : List Bool) :
    hogancampMellitFamily (v ++ [true]) (w ++ [false]) = hogancampMellitFamily (true :: v) w :=
  rec_concat_true_false _ _ _ _ _ v w

/-- Rule (5): `p(v0, w0) = t ^ (-|v|) p(1v, 1w) + q t ^ (-|v|) p(0v, 0w)` for two sequences with
equally many ones, zero sequences included. -/
theorem family_concat_false_false (v w : List Bool) (h : v.count true = w.count true) :
    hogancampMellitFamily (v ++ [false]) (w ++ [false]) =
      tInv ^ v.count true * hogancampMellitFamily (true :: v) (true :: w) +
        q * tInv ^ v.count true * hogancampMellitFamily (false :: v) (false :: w) :=
  rec_concat_false_false_of_count_eq _ _ _ _ _ one_sub_q_mul_invOneSubQ v w h

/-- The family is the only one that obeys the five rules: a function on pairs of binary
sequences that obeys them on the pairs with equally many ones agrees there with the family. -/
theorem eq_family_of_rules (F : List Bool → List Bool → HogancampMellitRing)
    (h1 : ∀ n, F [] (List.replicate n false) = ((1 + a) * invOneSubQ) ^ n)
    (h1' : ∀ m, F (List.replicate m false) [] = ((1 + a) * invOneSubQ) ^ m)
    (h2 : ∀ v w, v.count true = w.count true →
      F (v ++ [true]) (w ++ [true]) = (t ^ v.count true + a) * F v w)
    (h3 : ∀ v w, v.count true = w.count true + 1 → F (v ++ [false]) (w ++ [true]) = F v (true :: w))
    (h4 : ∀ v w, v.count true + 1 = w.count true → F (v ++ [true]) (w ++ [false]) = F (true :: v) w)
    (h5 : ∀ v w, v.count true = w.count true →
      F (v ++ [false]) (w ++ [false]) =
        tInv ^ v.count true * F (true :: v) (true :: w) +
          q * tInv ^ v.count true * F (false :: v) (false :: w))
    (v w : List Bool) (h : v.count true = w.count true) : F v w = hogancampMellitFamily v w := by
  induction v, w using HogancampMellit.pair_induction with
  | nil_left w =>
    have hw : w.count true = 0 := by simpa using h.symm
    rw [HogancampMellit.eq_replicate_of_count_true_eq_zero hw, h1, family_nil_replicate]
  | nil_right v =>
    have hv : v.count true = 0 := by simpa using h
    rw [HogancampMellit.eq_replicate_of_count_true_eq_zero hv, h1', family_replicate_nil]
  | tt v w ih =>
    have h' : v.count true = w.count true := by simpa using h
    rw [h2 v w h', ih h', family_concat_true_true]
  | ft v w ih =>
    have h' : v.count true = w.count true + 1 := by simpa using h
    rw [h3 v w h', ih (by simpa using h'), family_concat_false_true]
  | tf v w ih =>
    have h' : v.count true + 1 = w.count true := by simpa using h
    rw [h4 v w h', ih (by simpa using h'), family_concat_true_false]
  | ff₀ v w h0 ih =>
    have h' : v.count true = w.count true := by simpa using h
    have hw0 : w.count true = 0 := by rw [← h', h0]
    have key := h5 v w h'
    rw [HogancampMellit.cons_false_eq_append_false h0,
      HogancampMellit.cons_false_eq_append_false hw0, h0, pow_zero, ih (by simpa using h')] at key
    have key' := family_concat_false_false v w h'
    rw [HogancampMellit.cons_false_eq_append_false h0,
      HogancampMellit.cons_false_eq_append_false hw0, h0, pow_zero] at key'
    have hsub : (1 - q) * (F (v ++ [false]) (w ++ [false]) -
        hogancampMellitFamily (v ++ [false]) (w ++ [false])) = 0 := by
      linear_combination key - key'
    have := congrArg (invOneSubQ * ·) hsub
    simp only [mul_zero, ← mul_assoc, mul_comm invOneSubQ (1 - q), one_sub_q_mul_invOneSubQ,
      one_mul] at this
    exact sub_eq_zero.mp this
  | ff v w h0 ih1 ih2 =>
    have h' : v.count true = w.count true := by simpa using h
    rw [h5 v w h', ih1 (by simpa using h'), ih2 (by simpa using h'),
      family_concat_false_false v w h']

/-- The zero family does not obey rule (1), which asks for the value `1` on two empty
sequences. -/
theorem zero_ne_family_nil_nil : (0 : HogancampMellitRing) ≠ hogancampMellitFamily [] [] := by
  rw [hogancampMellitFamily, rec_nil_nil]
  exact zero_ne_one

/-- On two sequences with equally many ones the family is symmetric. -/
theorem family_comm (v w : List Bool) (h : v.count true = w.count true) :
    hogancampMellitFamily v w = hogancampMellitFamily w v :=
  rec_comm _ _ _ _ _ v w h

/-- The values of the family lie in the semiring `ℕ[q, t, t⁻¹, a, (1 - q)⁻¹]` of the source. -/
theorem family_mem_closure (v w : List Bool) :
    hogancampMellitFamily v w ∈
      Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) := by
  have hq : q ∈ Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    Subsemiring.subset_closure (by simp)
  have ht : t ∈ Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    Subsemiring.subset_closure (by simp)
  have hti : tInv ∈ Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    Subsemiring.subset_closure (by simp)
  have ha : a ∈ Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    Subsemiring.subset_closure (by simp)
  have hc : invOneSubQ ∈
      Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    Subsemiring.subset_closure (by simp)
  have hu : (1 + a) * invOneSubQ ∈
      Subsemiring.closure ({q, t, tInv, a, invOneSubQ} : Set HogancampMellitRing) :=
    mul_mem (add_mem (one_mem _) ha) hc
  induction v, w using HogancampMellit.pair_induction with
  | nil_left w =>
    rw [hogancampMellitFamily, rec_nil_left]
    exact pow_mem hu _
  | nil_right v =>
    rw [hogancampMellitFamily, rec_nil_right]
    exact pow_mem hu _
  | tt v w ih =>
    rw [family_concat_true_true]
    exact mul_mem (add_mem (pow_mem ht _) ha) ih
  | ft v w ih => rwa [family_concat_false_true]
  | tf v w ih => rwa [family_concat_true_false]
  | ff₀ v w h0 ih =>
    rw [hogancampMellitFamily,
      rec_concat_false_false_of_not _ _ _ _ _ v w (List.count_eq_zero.mp h0)]
    exact mul_mem hc ih
  | ff v w h0 ih1 ih2 =>
    rw [hogancampMellitFamily,
      rec_concat_false_false _ _ _ _ _ v w (List.count_pos_iff.mp (Nat.pos_of_ne_zero h0))]
    exact add_mem (mul_mem (pow_mem hti _) ih1) (mul_mem (mul_mem hq (pow_mem hti _)) ih2)

/-- The value on two empty sequences is `1`. -/
theorem family_nil_nil : hogancampMellitFamily [] [] = 1 :=
  rec_nil_nil _ _ _ _ _

/-- `p(1, 1) = 1 + a`. -/
theorem family_true_true : hogancampMellitFamily [true] [true] = 1 + a :=
  rec_true_true _ _ _ _ _

/-- `p(11, 11) = (t + a) (1 + a)`. -/
theorem family_true_true_true_true :
    hogancampMellitFamily [true, true] [true, true] = (t + a) * (1 + a) :=
  rec_true_true_true_true _ _ _ _ _

/-- `p(1ˡ, 1ˡ) = (1 + a) (t + a) ⋯ (t ^ (l - 1) + a)`. -/
theorem family_replicate_true (l : ℕ) :
    hogancampMellitFamily (List.replicate l true) (List.replicate l true) =
      ∏ i ∈ Finset.range l, (t ^ i + a) :=
  rec_replicate_true _ _ _ _ _ l

/-- The unknot: `p(0, 0) = (1 + a) / (1 - q)`. -/
theorem family_false_false : hogancampMellitFamily [false] [false] = invOneSubQ * (1 + a) :=
  rec_false_false _ _ _ _ _

/-- The series of the unknot is `(1 + a) (1 + q + q ^ 2 + ⋯)`: each of its coefficients is
`1 + a`. -/
theorem coeff_family_false_false (n : ℕ) :
    PowerSeries.coeff n (hogancampMellitFamily [false] [false]) =
      1 + LaurentPolynomial.C Polynomial.X := by
  rw [family_false_false, a, ← map_one PowerSeries.C, ← map_add, mul_comm,
    PowerSeries.coeff_C_mul, coeff_invOneSubQ, mul_one]

/-- The series of the unknot is not the polynomial `1 + a`. -/
theorem family_false_false_ne : hogancampMellitFamily [false] [false] ≠ 1 + a := by
  intro h
  have h1 := coeff_family_false_false 1
  rw [h, a, ← map_one PowerSeries.C, ← map_add, PowerSeries.coeff_C, if_neg one_ne_zero] at h1
  have h2 := congrArg (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1)
    (1 : ℚˣ)) h1
  norm_num at h2

/-- The Hopf link `T(2, 2)`:
`p(00, 00) = (1 - q)⁻¹ t⁻¹ (1 + a) (t + a + q (1 + a) (1 - q)⁻¹)`. -/
theorem family_hopf :
    hogancampMellitFamily [false, false] [false, false] =
      invOneSubQ * (tInv * (1 + a) * (t + a + q * invOneSubQ * (1 + a))) :=
  rec_hopf _ _ _ _ _

/-- The trefoil `T(2, 3)`: `p(00, 000) = (1 - q)⁻¹ t⁻¹ (1 + a) (t + a + q)`. -/
theorem family_trefoil :
    hogancampMellitFamily [false, false] [false, false, false] =
      invOneSubQ * (tInv * (1 + a) * (t + a + q)) :=
  rec_trefoil _ _ _ _ _

/-- The series of the trefoil at `q = 0`, `t = 2`, `a = 3`: the value `4 * (2 + 3) / 2`. -/
theorem evalAt_family_trefoil :
    evalAt (Units.mk0 2 two_ne_zero) 3 (hogancampMellitFamily [false, false] [false, false, false]) =
      10 := by
  rw [family_trefoil]
  simp only [map_mul, map_add, map_one, evalAt_q, evalAt_t, evalAt_tInv, evalAt_a,
    evalAt_invOneSubQ, Units.val_mk0]
  norm_num

/-- `p(10, 10) = t⁻¹ (1 + a) (t + a + q (1 + a) (1 - q)⁻¹)`: rule (5) on two sequences with a
one, where both terms of the rule and both powers of `t⁻¹` enter the value. -/
theorem family_true_false_true_false :
    hogancampMellitFamily [true, false] [true, false] =
      tInv * (1 + a) * (t + a + q * invOneSubQ * (1 + a)) :=
  rec_true_false_true_false _ _ _ _ _

/-- `p(110, 011) = (t + a) (1 + a)`: rule (3) puts the one at the front of `w`. -/
theorem family_true_true_false_false_true_true :
    hogancampMellitFamily [true, true, false] [false, true, true] = (t + a) * (1 + a) :=
  rec_true_true_false_false_true_true _ _ _ _ _

/-- `p(011, 110) = (t + a) (1 + a)`: rule (4) puts the one at the front of `v`. -/
theorem family_false_true_true_true_true_false :
    hogancampMellitFamily [false, true, true] [true, true, false] = (t + a) * (1 + a) :=
  rec_false_true_true_true_true_false _ _ _ _ _

end Family

/-! ### The family of the theorem library -/

/-- The family `HogancampMellit.poly` of rational functions in `q`, `t`, `a` is the same
recursion, run in the field `ℚ(q, t, a)` with the inverses of `t` and of `1 - q`. -/
theorem poly_eq_rec (v w : List Bool) :
    HogancampMellit.poly v w =
      hogancampMellitRec HogancampMellit.q HogancampMellit.t HogancampMellit.t⁻¹
        HogancampMellit.a (1 - HogancampMellit.q)⁻¹ v w := by
  induction v, w using HogancampMellit.pair_induction with
  | nil_left w => rw [HogancampMellit.poly_nil_left, rec_nil_left, div_eq_mul_inv]
  | nil_right v => rw [HogancampMellit.poly_nil_right, rec_nil_right, div_eq_mul_inv]
  | tt v w ih => rw [HogancampMellit.poly_append_true_true, rec_concat_true_true, ih]
  | ft v w ih => rw [HogancampMellit.poly_append_false_true, rec_concat_false_true, ih]
  | tf v w ih => rw [HogancampMellit.poly_append_true_false, rec_concat_true_false, ih]
  | ff₀ v w h0 ih =>
    rw [HogancampMellit.poly_append_false_false_of_eq _ _ h0,
      rec_concat_false_false_of_not _ _ _ _ _ v w (List.count_eq_zero.mp h0), ih]
  | ff v w h0 ih1 ih2 =>
    rw [HogancampMellit.poly_append_false_false_of_ne _ _ h0,
      rec_concat_false_false _ _ _ _ _ v w (List.count_pos_iff.mp (Nat.pos_of_ne_zero h0)),
      ih1, ih2]

/-- The value of the theorem library's family for the trefoil, read off from the recursion. -/
theorem poly_trefoil :
    HogancampMellit.poly [false, false] [false, false, false] =
      (1 - HogancampMellit.q)⁻¹ * (HogancampMellit.t⁻¹ * (1 + HogancampMellit.a) *
        (HogancampMellit.t + HogancampMellit.a + HogancampMellit.q)) := by
  rw [poly_eq_rec, rec_trefoil]

end Sanity

end TriplyGraded

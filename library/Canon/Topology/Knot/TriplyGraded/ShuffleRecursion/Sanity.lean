import Canon.Topology.Knot.TriplyGraded.ShuffleRecursion
import Canon.TorusLinkHomology.EliasHogancamp
import Canon.Lemmas.TorusLinkHomology.EliasHogancamp
import Canon.Lemmas.TriplyGraded.AwayEval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of the Elias–Hogancamp family

* the four clauses of the recursion, and its uniform form `f_{v·0} = q * f_{0·v} + f_{1·v}`, which
  holds for zero sequences too;
* uniqueness: a family with `f_∅ = 1` that obeys the clause for a final one and the uniform clause
  for a final zero is the Elias–Hogancamp family;
* values: the sequences `1`, `0`, `11`, `01`, `10`, the product formula for `11⋯1`, and the series
  of the full twists on two and three strands, `f_{00}` and `f_{000}`;
* the values of `10` and `01` differ, as do those of `0` and `1`;
* the ring of values embeds in the field `ℚ(q, t, a)` of rational functions, and there the family
  is `EliasHogancamp.family`, the one family of rational functions that satisfies the rules.

In the statements `q`, `a`, `t` and `invOneSubQ` are the elements of `EliasHogancampRing` of
these names: the images of `X 0`, `X 1`, `X 2`, and the inverse of `1 - q`.
-/

namespace TriplyGraded

section

open MvPolynomial EliasHogancampRing

/-- Property. In the ring of values, `invOneSubQ` is the inverse of `1 - q`. -/
theorem one_sub_q_mul_invOneSubQ : (1 - q) * invOneSubQ = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := EliasHogancampRing)
    (1 - X 0 : MvPolynomial (Fin 3) ℤ)
  rwa [map_sub, map_one] at h

/-- Value. The empty sequence has `f = 1`. -/
theorem eliasHogancampFamily_nil : eliasHogancampFamily [] = 1 := by
  rw [eliasHogancampFamily]
  rfl

/-- Property. Adding a one at the right end of `v` multiplies `f` by `t ^ |v| + a`, where `|v|`
is the number of ones of `v`. -/
theorem eliasHogancampFamily_append_true (v : List Bool) :
    eliasHogancampFamily (v ++ [true]) = (t ^ v.count true + a) * eliasHogancampFamily v := by
  rw [eliasHogancampFamily]
  split
  · rename_i h; simp at h
  · simp
  · rename_i h; simp at h

/-- Property. For a sequence `v` that has a one, `f_{v·0} = q * f_{0·v} + f_{1·v}`. -/
theorem eliasHogancampFamily_append_false_of_mem {v : List Bool} (hv : true ∈ v) :
    eliasHogancampFamily (v ++ [false]) =
      q * eliasHogancampFamily (false :: v) + eliasHogancampFamily (true :: v) := by
  rw [eliasHogancampFamily]
  split
  · rename_i h; simp at h
  · rename_i h; simp at h
  · simp [hv]

/-- Property. For the sequence of `n + 1` zeroes, `f = (1 - q)⁻¹ * f_{1·0ⁿ}`. -/
theorem eliasHogancampFamily_replicate_false_succ (n : ℕ) :
    eliasHogancampFamily (List.replicate (n + 1) false) =
      invOneSubQ * eliasHogancampFamily (true :: List.replicate n false) := by
  rw [List.replicate_succ', eliasHogancampFamily]
  split
  · rename_i h; simp at h
  · rename_i h; simp at h
  · simp

/-- Property. The recursion in the form that holds for every sequence, zero or not:
`f_{v·0} = q * f_{0·v} + f_{1·v}`. -/
theorem eliasHogancampFamily_append_false (v : List Bool) :
    eliasHogancampFamily (v ++ [false]) =
      q * eliasHogancampFamily (false :: v) + eliasHogancampFamily (true :: v) := by
  by_cases hv : true ∈ v
  · exact eliasHogancampFamily_append_false_of_mem hv
  · have hrep : v = List.replicate v.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by cases b <;> simp_all⟩
    have h1 : v ++ [false] = List.replicate (v.length + 1) false := by
      rw [List.replicate_succ', ← hrep]
    have h2 : false :: v = List.replicate (v.length + 1) false := by
      rw [List.replicate_succ, ← hrep]
    have h3 : true :: v = true :: List.replicate v.length false := by rw [← hrep]
    rw [h1, h2, h3, eliasHogancampFamily_replicate_false_succ]
    linear_combination (eliasHogancampFamily (true :: List.replicate v.length false)) *
      one_sub_q_mul_invOneSubQ

/-- Property. The family is the only one with `f_∅ = 1`, `f_{v·1} = (t ^ |v| + a) * f_v` and
`f_{v·0} = q * f_{0·v} + f_{1·v}` for all `v`. -/
theorem eliasHogancampFamily_unique (g : List Bool → EliasHogancampRing) (h0 : g [] = 1)
    (h1 : ∀ v, g (v ++ [true]) = (t ^ v.count true + a) * g v)
    (h2 : ∀ v, g (v ++ [false]) = q * g (false :: v) + g (true :: v)) (v : List Bool) :
    g v = eliasHogancampFamily v := by
  refine WellFounded.induction (C := fun v => g v = eliasHogancampFamily v)
    (r := fun u v : List Bool => Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      (u.length, u.count false, u.reverse.idxOf true)
      (v.length, v.count false, v.reverse.idxOf true))
    (InvImage.wf (fun v : List Bool => (v.length, v.count false, v.reverse.idxOf true))
      (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)))
    v ?_
  intro v ih
  rcases List.eq_nil_or_concat v with rfl | ⟨u, b, rfl⟩
  · rw [h0, eliasHogancampFamily_nil]
  rw [List.concat_eq_append] at ih ⊢
  cases b
  · have hT : g (true :: u) = eliasHogancampFamily (true :: u) := by
      refine ih _ ?_
      have e : (true :: u).length = (u ++ [false]).length := by simp
      rw [e]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp))
    by_cases hu : true ∈ u
    · have hF : g (false :: u) = eliasHogancampFamily (false :: u) := by
        refine ih _ ?_
        have e : (false :: u).length = (u ++ [false]).length := by simp
        have e' : (false :: u).count false = (u ++ [false]).count false := by simp
        rw [e, e']
        refine Prod.Lex.right _ (Prod.Lex.right _ ?_)
        rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.idxOf_append_of_mem (List.mem_reverse.mpr hu),
          List.idxOf_cons_ne _ (by decide)]
        exact Nat.lt_succ_self _
      rw [h2, eliasHogancampFamily_append_false_of_mem hu, hF, hT]
    · have hrep : u = List.replicate u.length false :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by cases b <;> simp_all⟩
      have e1 : u ++ [false] = List.replicate (u.length + 1) false := by
        rw [List.replicate_succ', ← hrep]
      have e2 : false :: u = u ++ [false] := by
        rw [e1, List.replicate_succ, ← hrep]
      have key := h2 u
      rw [e2, hT] at key
      have e3 : eliasHogancampFamily (u ++ [false]) = invOneSubQ * eliasHogancampFamily (true :: u) := by
        rw [e1, eliasHogancampFamily_replicate_false_succ, ← hrep]
      rw [e3]
      linear_combination (invOneSubQ) * key + (-(g (u ++ [false]))) * one_sub_q_mul_invOneSubQ
  · have hU : g u = eliasHogancampFamily u :=
      ih _ (Prod.Lex.left _ _ (by simp))
    rw [h1, eliasHogancampFamily_append_true, hU]

/-- Value. The sequence `1` has `f = 1 + a`. -/
theorem eliasHogancampFamily_true : eliasHogancampFamily [true] = 1 + a := by
  have h := eliasHogancampFamily_append_true []
  rw [eliasHogancampFamily_nil] at h
  simpa using h

/-- Value. The sequence `0` has `f = (1 + a) / (1 - q)`. -/
theorem eliasHogancampFamily_false : eliasHogancampFamily [false] = (1 + a) * invOneSubQ := by
  have h := eliasHogancampFamily_replicate_false_succ 0
  simp only [zero_add, List.replicate_one, List.replicate_zero] at h
  rw [h, eliasHogancampFamily_true, mul_comm]

/-- Value. The sequence `11` has `f = (1 + a) * (t + a)`. -/
theorem eliasHogancampFamily_true_true :
    eliasHogancampFamily [true, true] = (1 + a) * (t + a) := by
  have h := eliasHogancampFamily_append_true [true]
  rw [eliasHogancampFamily_true] at h
  simp only [List.singleton_append, List.count_singleton_self, pow_one] at h
  rw [h, mul_comm]

/-- Value. The sequence `01` has `f = (1 + a) ^ 2 / (1 - q)`. -/
theorem eliasHogancampFamily_false_true :
    eliasHogancampFamily [false, true] = (1 + a) ^ 2 * invOneSubQ := by
  have h := eliasHogancampFamily_append_true [false]
  rw [eliasHogancampFamily_false] at h
  simp only [List.singleton_append] at h
  rw [h]
  simp
  ring

/-- Value. The sequence `10` has `f = q * (1 + a) ^ 2 / (1 - q) + (1 + a) * (t + a)`. -/
theorem eliasHogancampFamily_true_false :
    eliasHogancampFamily [true, false] = q * ((1 + a) ^ 2 * invOneSubQ) + (1 + a) * (t + a) := by
  have h := eliasHogancampFamily_append_false_of_mem (v := [true]) (by simp)
  rw [eliasHogancampFamily_false_true, eliasHogancampFamily_true_true] at h
  exact h

/-- Value. The sequence `00` has `f = (1 + a) * (q + t - q * t + a) / (1 - q) ^ 2`, the series
of the full twist on two strands. -/
theorem eliasHogancampFamily_false_false :
    eliasHogancampFamily [false, false] = (1 + a) * invOneSubQ ^ 2 * (q + t - q * t + a) := by
  have h := eliasHogancampFamily_replicate_false_succ 1
  simp only [List.replicate_one] at h
  have h' : List.replicate (1 + 1) false = [false, false] := rfl
  rw [h', eliasHogancampFamily_true_false] at h
  rw [h]
  linear_combination ((-1) * invOneSubQ * t + (-1) * invOneSubQ * a + (-1) * invOneSubQ * a * t + (-1) * invOneSubQ * a ^ 2) * one_sub_q_mul_invOneSubQ

/-- Value. The sequence `000` has
`f = (1 + a) * (A₀ + A₁ * a + a ^ 2) / (1 - q) ^ 3`, the series of the full twist on three
strands, with the polynomials `A₀` and `A₁` in `q` and `t` displayed below. -/
theorem eliasHogancampFamily_false_false_false :
    eliasHogancampFamily [false, false, false] = (1 + a) * invOneSubQ ^ 3 *
      ((t ^ 3 * q ^ 2 + q ^ 3 * t ^ 2 - 2 * t ^ 2 * q ^ 2 - 2 * t * q ^ 3 - 2 * q * t ^ 3 + t ^ 3 +
          q ^ 3 + t * q ^ 2 + q * t ^ 2 + t * q) +
        (t ^ 2 * q ^ 2 - 2 * t * q ^ 2 - 2 * q * t ^ 2 + t ^ 2 + q ^ 2 + t * q + t + q) * a +
        a ^ 2) := by
  have h000 := eliasHogancampFamily_replicate_false_succ 2
  have e3 : List.replicate (2 + 1) false = [false, false, false] := rfl
  have e2 : List.replicate 2 false = [false, false] := rfl
  rw [e3, e2] at h000
  have h100 := eliasHogancampFamily_append_false_of_mem (v := [true, false]) (by simp)
  have h010 := eliasHogancampFamily_append_false_of_mem (v := [false, true]) (by simp)
  have h110 := eliasHogancampFamily_append_false_of_mem (v := [true, true]) (by simp)
  have h001 := eliasHogancampFamily_append_true [false, false]
  have h101 := eliasHogancampFamily_append_true [true, false]
  have h011 := eliasHogancampFamily_append_true [false, true]
  have h111 := eliasHogancampFamily_append_true [true, true]
  simp only [List.cons_append, List.nil_append, List.count_cons_self, List.count_nil,
    List.count_cons_of_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
    zero_add, pow_zero, pow_one] at h100 h010 h110 h001 h101 h011 h111
  rw [h000, h100, h010, h110, h001, h101, h011, h111, eliasHogancampFamily_false_false,
    eliasHogancampFamily_true_false, eliasHogancampFamily_false_true,
    eliasHogancampFamily_true_true]
  linear_combination (
      (-1) * invOneSubQ * t ^ 3 + (-1) * invOneSubQ * a * t + (-1) * invOneSubQ * a * t ^ 2 + (-1) * invOneSubQ * a * t ^ 3 +
      (-1) * invOneSubQ * a ^ 2 + (-1) * invOneSubQ * a ^ 2 * t + (-1) * invOneSubQ * a ^ 2 * t ^ 2 + (-1) * invOneSubQ * a ^ 3
      + (-1) * invOneSubQ * q * t ^ 2 + (-2) * invOneSubQ * q * a * t + (-1) * invOneSubQ * q * a * t ^ 2 + (-1) * invOneSubQ *
      q * a ^ 2 + (-2) * invOneSubQ * q * a ^ 2 * t + (-1) * invOneSubQ * q * a ^ 3 + (-1) * invOneSubQ ^ 2 * t ^ 3 +
      (-1) * invOneSubQ ^ 2 * a * t + (-1) * invOneSubQ ^ 2 * a * t ^ 2 + (-1) * invOneSubQ ^ 2 * a * t ^ 3 + (-1) * invOneSubQ
      ^ 2 * a ^ 2 + (-1) * invOneSubQ ^ 2 * a ^ 2 * t + (-1) * invOneSubQ ^ 2 * a ^ 2 * t ^ 2 + (-1) * invOneSubQ ^ 2
      * a ^ 3 + (-1) * invOneSubQ ^ 2 * q * t + (-1) * invOneSubQ ^ 2 * q * t ^ 2 + invOneSubQ ^ 2 * q * t ^ 3 + (-1)
      * invOneSubQ ^ 2 * q * a + (-3) * invOneSubQ ^ 2 * q * a * t + invOneSubQ ^ 2 * q * a * t ^ 3 + (-2) * invOneSubQ ^ 2 * q
      * a ^ 2 + (-2) * invOneSubQ ^ 2 * q * a ^ 2 * t + invOneSubQ ^ 2 * q * a ^ 2 * t ^ 2 + (-1) * invOneSubQ ^ 2 * q
      * a ^ 3 + (-1) * invOneSubQ ^ 2 * q ^ 2 * t + invOneSubQ ^ 2 * q ^ 2 * t ^ 2 + (-1) * invOneSubQ ^ 2 * q ^ 2 * a
      + invOneSubQ ^ 2 * q ^ 2 * a * t ^ 2 + (-1) * invOneSubQ ^ 2 * q ^ 2 * a ^ 2 + invOneSubQ ^ 2 * q ^ 2 * a ^ 2 *
      t) * one_sub_q_mul_invOneSubQ

/-- Value. The sequence of `n` ones has `f = ∏ i < n, (t ^ i + a)`. -/
theorem eliasHogancampFamily_replicate_true (n : ℕ) :
    eliasHogancampFamily (List.replicate n true) = ∏ i ∈ Finset.range n, (t ^ i + a) := by
  induction n with
  | zero => simp [eliasHogancampFamily_nil]
  | succ n ih =>
    rw [List.replicate_succ', eliasHogancampFamily_append_true, ih, Finset.prod_range_succ,
      List.count_replicate_self, mul_comm]

/-- Non-example. The value depends on the order of the entries: the sequences `10` and `01` have
different values. -/
theorem eliasHogancampFamily_true_false_ne_false_true :
    eliasHogancampFamily [true, false] ≠ eliasHogancampFamily [false, true] := by
  rw [eliasHogancampFamily_true_false, eliasHogancampFamily_false_true]
  intro h
  have h' := congrArg (awayEval ![2, 3, 5] (by norm_num)) h
  simp [q, a, t, invOneSubQ] at h'
  norm_num at h'

/-- Non-example. Inverting `1 - q` matters: the sequences `0` and `1` have different values. -/
theorem eliasHogancampFamily_false_ne_true :
    eliasHogancampFamily [false] ≠ eliasHogancampFamily [true] := by
  rw [eliasHogancampFamily_false, eliasHogancampFamily_true]
  intro h
  have h' := congrArg (awayEval ![2, 3, 5] (by norm_num)) h
  simp [a, invOneSubQ] at h'
  norm_num at h'

/-- Link. A ring homomorphism from the ring of values to the field `ℚ(q, t, a)` of rational
functions that sends `q`, `a`, `t` to the variables of these names carries the family to
`EliasHogancamp.family`, the one assignment of rational functions to binary sequences with
`f_∅ = 1`, `f_{v·1} = (t ^ |v| + a) * f_v` and `f_{v·0} = q * f_{0·v} + f_{1·v}`. -/
theorem map_eliasHogancampFamily
    (φ : EliasHogancampRing →+* FractionRing (MvPolynomial (Fin 3) ℚ))
    (hq : φ q = HogancampMellit.q) (ha : φ a = HogancampMellit.a) (ht : φ t = HogancampMellit.t)
    (v : List Bool) : φ (eliasHogancampFamily v) = EliasHogancamp.family v := by
  have h : EliasHogancamp.IsFamily fun v => φ (eliasHogancampFamily v) :=
    ⟨by
      show φ (eliasHogancampFamily []) = 1
      rw [eliasHogancampFamily_nil, map_one],
    fun v => by
      show φ (eliasHogancampFamily (v ++ [true])) = _ * φ (eliasHogancampFamily v)
      rw [eliasHogancampFamily_append_true, map_mul, map_add, map_pow, ht, ha],
    fun v => by
      show φ (eliasHogancampFamily (v ++ [false])) =
        _ * φ (eliasHogancampFamily (false :: v)) + φ (eliasHogancampFamily (true :: v))
      rw [eliasHogancampFamily_append_false, map_add, map_mul, hq]⟩
  exact congrFun h.eq_family v

/-- Link. There is such a homomorphism, and it is injective: the ring of values embeds in
`ℚ(q, t, a)` in such a way that the family becomes the family `EliasHogancamp.family` of rational
functions. -/
theorem exists_injective_ringHom_map_eliasHogancampFamily :
    ∃ φ : EliasHogancampRing →+* FractionRing (MvPolynomial (Fin 3) ℚ),
      Function.Injective φ ∧ ∀ v, φ (eliasHogancampFamily v) = EliasHogancamp.family v := by
  have hσ : Function.Injective (![0, 2, 1] : Fin 3 → Fin 3) := by decide
  let g : MvPolynomial (Fin 3) ℤ →+* FractionRing (MvPolynomial (Fin 3) ℚ) :=
    (algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))).comp
      ((MvPolynomial.map (Int.castRingHom ℚ)).comp
        (MvPolynomial.rename (![0, 2, 1] : Fin 3 → Fin 3)).toRingHom)
  have hginj : Function.Injective g :=
    (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ))).comp
      ((MvPolynomial.map_injective _ Int.cast_injective).comp
        (MvPolynomial.rename_injective _ hσ))
  have hne : (1 - X 0 : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℤ))) h
    simp at h0
  have hg : IsUnit (g (1 - X 0)) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff g hginj).mpr hne)
  have hloc : Function.Injective (algebraMap (MvPolynomial (Fin 3) ℤ) EliasHogancampRing) :=
    IsLocalization.injective (M := Submonoid.powers (1 - X 0 : MvPolynomial (Fin 3) ℤ)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  refine ⟨IsLocalization.Away.lift (1 - X 0) hg, ?_,
    map_eliasHogancampFamily _ ?_ ?_ ?_⟩
  · rw [IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (1 - X 0 : MvPolynomial (Fin 3) ℤ))]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact ⟨fun h => congrArg g (hloc h), fun h => congrArg _ (hginj h)⟩
  · rw [q, IsLocalization.Away.lift_eq]
    simp [g, HogancampMellit.q]
  · rw [a, IsLocalization.Away.lift_eq]
    simp [g, HogancampMellit.a]
  · rw [t, IsLocalization.Away.lift_eq]
    simp [g, HogancampMellit.t]

end

end TriplyGraded

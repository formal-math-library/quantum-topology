/-
Tests of the cyclotomic expansion of the coloured Jones polynomials.
-/
import Canon.Published3.ColouredJones.CyclotomicExpansion
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumSl2.HabiroPChebyshev
import Canon.LinkPoly.MultiColoredJones.Sanity
import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement

/-!
# Tests of the cyclotomic expansion

* The factors are the coefficients of Habiro's elements `P'_k` in the classes `V_n`.
* The twist coefficients are those of Habiro's twist element, and their sum against the values of
  the `P'_k` on the irreducible representation of dimension `2i + 1` is the scalar by which the
  twist acts there.
* The trivial links have the expansion `1, 0, 0, …`; a diagram has at most one expansion; the
  members with the indices `1` and `2` of the expansion of the left-handed trefoil are the values of
  the formula.
-/

namespace Published3

namespace CyclotomicExpansionSanity

open QuantumSl2

section Coefficients

variable {R : Type*} [CommRing R]

/-- The factors of `P'_0 = 1` are the quantum dimensions `[n + 1]`. -/
theorem cyclotomicFactor_zero (v : Rˣ) (n : ℕ) :
    cyclotomicFactor v 0 n = QuantumGroup.qInt v (n + 1) := by
  rw [cyclotomicFactor, balancedFallingProd, Finset.prod_range_zero, mul_one]
  exact (QuantumGroup.qBinomial_one_right v (n + 1)).trans (by push_cast; rfl)

/-- The factor with `k = n` is `{n}!`. -/
theorem cyclotomicFactor_self (v : Rˣ) (n : ℕ) :
    cyclotomicFactor v n n = balancedFallingProd v n n := by
  rw [cyclotomicFactor, ← two_mul, QuantumGroup.qBinomial_self, one_mul]

/-- The factor vanishes for `n < k`. -/
theorem cyclotomicFactor_eq_zero (v : Rˣ) {k n : ℕ} (h : n < k) : cyclotomicFactor v k n = 0 := by
  rw [cyclotomicFactor, QuantumGroup.qBinomial_eq_zero_of_lt v (by omega), zero_mul]

/-- The binomial coefficient times `{k}!` is the product `{n}{n - 1} ⋯ {n - k + 1}`. -/
theorem qBinomial_mul_balancedFallingProd (v : Rˣ) (n k : ℕ) :
    QuantumGroup.qBinomial v n k * balancedFallingProd v k k = balancedFallingProd v n k := by
  have hnum : ∀ i : ℤ, balancedNum v i =
      ((v : R) - ((v⁻¹ : Rˣ) : R)) * QuantumGroup.qInt v i := fun i =>
    (QuantumGroup.sub_inv_mul_qInt v i).symm
  induction k with
  | zero => simp [balancedFallingProd, QuantumGroup.qBinomial_zero_right]
  | succ k ih =>
    have h := QuantumGroup.qInt_mul_qBinomial_succ v n k
    have h1 : balancedFallingProd v ((k + 1 : ℕ) : ℤ) (k + 1) =
        balancedNum v ((k : ℤ) + 1) * balancedFallingProd v k k := by
      rw [balancedFallingProd, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm,
        balancedFallingProd]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
    have h2 : balancedFallingProd v (n : ℤ) (k + 1) =
        balancedFallingProd v n k * balancedNum v ((n : ℤ) - k) := Finset.prod_range_succ _ _
    rw [h1, h2, ← ih, hnum, hnum]
    linear_combination ((v : R) - ((v⁻¹ : Rˣ) : R)) * balancedFallingProd v (k : ℤ) k * h

/-- The number `{1}` times the quantum integer `[j]` is `{j}`. -/
theorem balancedNum_one_mul_qInt (v : Rˣ) (j : ℤ) :
    balancedNum v 1 * QuantumGroup.qInt v j = balancedNum v j := by
  simpa [balancedNum] using QuantumGroup.sub_inv_mul_qInt v j

/-- The first coefficients of the twist elements: `1, v², v⁵, …` and `1, -v⁻², v⁻⁵, …`. -/
theorem twistCoefficient_values (v : Rˣ) :
    twistCoefficient v 1 0 = 1 ∧ twistCoefficient v 1 1 = (v : R) ^ 2 ∧
      twistCoefficient v 1 2 = (v : R) ^ 5 ∧ twistCoefficient v (-1) 0 = 1 ∧
      twistCoefficient v (-1) 1 = -((v⁻¹ : Rˣ) : R) ^ 2 ∧
      twistCoefficient v (-1) 2 = ((v⁻¹ : Rˣ) : R) ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [twistCoefficient, zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]

/-- The power `v^j` times the number `{j}` is `v^(2j) - 1`. -/
theorem pow_mul_balancedNum (v : Rˣ) (j : ℕ) :
    (v : R) ^ j * balancedNum v j = (v : R) ^ (2 * j) - 1 := by
  rw [balancedNum, mul_sub, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← Units.val_mul, mul_inv_cancel, ← pow_add, two_mul, Units.val_one, ← Units.val_pow_eq_pow_val]

/-- The coefficient of the trefoil with the index `0` is `1`. -/
theorem trefoilCyclotomicCoefficient_zero (v : Rˣ) : trefoilCyclotomicCoefficient v 0 = 1 := by
  simp [trefoilCyclotomicCoefficient, balancedFallingProd, QuantumGroup.qInt_one]

/-- The coefficient of the trefoil is the quotient of the source: `{1}` times the coefficient is
`(-1)^k v^(k (k + 3)) {2k + 1}{2k} ⋯ {k + 1}`. -/
theorem balancedNum_one_mul_trefoilCyclotomicCoefficient (v : Rˣ) (k : ℕ) :
    balancedNum v 1 * trefoilCyclotomicCoefficient v k =
      (-1) ^ k * (v : R) ^ (k * (k + 3)) * balancedFallingProd v (2 * k + 1) (k + 1) := by
  have h : balancedFallingProd v (2 * k + 1) (k + 1) =
      balancedNum v (2 * k + 1) * balancedFallingProd v (2 * k) k := by
    rw [balancedFallingProd, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm,
      balancedFallingProd]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
  rw [h, ← balancedNum_one_mul_qInt v (2 * k + 1), trefoilCyclotomicCoefficient]
  ring

/-- The coloured Jones polynomials of the left-handed trefoil in the colours `1` and `2`, with
`V² + V⁶ - V⁸` the Jones polynomial at `V = v`, are the sums of the formula. -/
theorem sum_cyclotomicFactor_mul_trefoilCyclotomicCoefficient (v : Rˣ) :
    QuantumGroup.qInt v 2 * ((v : R) ^ 2 + (v : R) ^ 6 - (v : R) ^ 8) =
      QuantumGroup.qInt v 2 + cyclotomicFactor v 1 1 * trefoilCyclotomicCoefficient v 1 ∧
    QuantumGroup.qInt v 3 * ((v : R) ^ 4 + (v : R) ^ 10 - (v : R) ^ 14 + (v : R) ^ 16 -
        (v : R) ^ 18 - (v : R) ^ 20 + (v : R) ^ 22) =
      QuantumGroup.qInt v 3 + cyclotomicFactor v 1 2 * trefoilCyclotomicCoefficient v 1 +
        cyclotomicFactor v 2 2 * trefoilCyclotomicCoefficient v 2 := by
  have b1 := pow_mul_balancedNum v 1
  have b2 := pow_mul_balancedNum v 2
  have b3 := pow_mul_balancedNum v 3
  have b4 := pow_mul_balancedNum v 4
  have b5 := pow_mul_balancedNum v 5
  have c4 : QuantumGroup.qBinomial v 4 3 = QuantumGroup.qInt v 4 :=
    (QuantumGroup.qBinomial_symm v (k := 1) (by decide)).trans (QuantumGroup.qBinomial_one_right v 4)
  have hq := balancedNum_one_mul_qInt v
  norm_num at b1 b2 b3 b4 b5
  constructor
  · norm_num [cyclotomicFactor, trefoilCyclotomicCoefficient, balancedFallingProd,
      Finset.prod_range_succ, QuantumGroup.qBinomial_self]
    linear_combination (v : R) ^ 4 * balancedNum v 2 * hq 3 - (v : R) ^ 4 * balancedNum v 3 * hq 2 +
      QuantumGroup.qInt v 2 * (v * balancedNum v 1) * b3 +
      QuantumGroup.qInt v 2 * ((v : R) ^ 6 - 1) * b1
  · refine (v.isUnit.pow 2).mul_left_cancel ?_
    norm_num [cyclotomicFactor, trefoilCyclotomicCoefficient, balancedFallingProd,
      Finset.prod_range_succ, QuantumGroup.qBinomial_self, c4]
    have e1 : (v : R) ^ 6 * (balancedNum v 2 * balancedNum v 4) =
        ((v : R) ^ 4 - 1) * ((v : R) ^ 8 - 1) := by rw [← b2, ← b4]; ring
    have e2 : (v : R) ^ 12 * (balancedNum v 1 * balancedNum v 2 * balancedNum v 4 * balancedNum v 5) =
        ((v : R) ^ 2 - 1) * ((v : R) ^ 4 - 1) * ((v : R) ^ 8 - 1) * ((v : R) ^ 10 - 1) := by
      rw [← b1, ← b2, ← b4, ← b5]; ring
    linear_combination (v : R) ^ 6 * QuantumGroup.qInt v 3 * balancedNum v 2 * hq 4 -
      (v : R) ^ 12 * balancedNum v 2 * balancedNum v 4 * balancedNum v 3 * hq 5 +
      (v : R) ^ 12 * balancedNum v 2 * balancedNum v 4 * balancedNum v 5 * hq 3 +
      QuantumGroup.qInt v 3 * (e1 - e2)

end Coefficients

section Field

open Polynomial

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)

/-- The expansion of the classes of the irreducible representations in Habiro's elements:
`V_n = ∑_{k ≤ n} [n + k + 1 choose 2k + 1] {k}! P'_k`, with `V_n` the Chebyshev polynomial `S_n`. -/
theorem chebyshev_S_eq_sum_cyclotomicFactor (hv : ¬IsOfFinOrder v) (n : ℕ) :
    Chebyshev.S 𝕜 (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), C (cyclotomicFactor v k n) * habiroPPrime v k := by
  rw [chebyshev_S_eq_sum_habiroP v hv n]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := qBinomial_mul_balancedFallingProd v (n + k + 1) (2 * k + 1)
  rw [cyclotomicFactor, habiroPPrime, ← mul_assoc, ← C_mul, mul_assoc,
    mul_inv_cancel₀ (balancedFallingProd_natCast_self_ne_zero v hv k), mul_one, ← h,
    mul_comm (QuantumGroup.qBinomial _ _ _), inv_mul_cancel_left₀
      (balancedFallingProd_natCast_self_ne_zero v hv _)]

/-- The twist element of the library has the coefficients `twistCoefficient`. -/
theorem twistElement_eq (hv : ¬IsOfFinOrder v) (ε : ℤˣ)
    (h : ∀ n, C (twistCoefficient v ε n) * habiroPPrime v n ∈ pFiltration v n) :
    twistElement v hv ε =
      pCompletionSum v hv (fun n => C (twistCoefficient v ε n) * habiroPPrime v n) h := by
  unfold twistElement
  congr 1
  funext n
  rw [twistCoefficient, Units.val_zpow_eq_zpow_val]

/-- On the irreducible representation of dimension `2i + 1` the twist element is the scalar
`v^(± 2i(i + 1))` of the change of the framing by `±1`. -/
theorem sum_twistCoefficient_mul_eval (hv : ¬IsOfFinOrder v) (ε : ℤˣ) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), twistCoefficient v ε k *
        (habiroPPrime v k).eval ((v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1)) =
      ((v ^ ((ε : ℤ) * (2 * i * (i + 1) : ℕ)) : 𝕜ˣ) : 𝕜) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [twistCoefficient, Units.val_one, Int.cast_one, one_pow, one_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact sum_eval_habiroPPrime_pos v hv i
  · simp only [twistCoefficient, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    simpa using sum_eval_habiroPPrime_neg v hv i

end Field

section Expansion

open Diagram LaurentPolynomial

/-- The powers of the unit `v = A²` are the even powers of the variable `A`. -/
theorem val_unit_T_two_zpow (j : ℤ) :
    (((isUnit_T (R := ℤ) 2).unit ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * j) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_comm]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, ← T_add, ← T_zero]
    congr 1
    ring

/-- At `v = A²` the number `{j}` is `A^(2j) - A^(-2j)`. -/
theorem balancedNum_unit_T_two (j : ℤ) :
    balancedNum (isUnit_T (R := ℤ) 2).unit j = T (2 * j) - T (-(2 * j)) := by
  rw [balancedNum, val_unit_T_two_zpow, val_unit_T_two_zpow, mul_neg]

/-- At `v = A²` the factor of every family of colours on itself is not zero. -/
theorem prod_cyclotomicFactor_self_ne_zero {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    ∏ i, cyclotomicFactor (isUnit_T (R := ℤ) 2).unit (n i) (n i) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [cyclotomicFactor_self, balancedFallingProd]
  refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [balancedNum_unit_T_two]
  intro h
  have h1 := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
  rw [degree_T, degree_T, WithBot.coe_inj] at h1
  omega

/-- A diagram has at most one cyclotomic expansion. -/
theorem isCyclotomicExpansion_unique {D : PD} {o : D.Orientation}
    {c c' : (D.Component → ℕ) → ℤ[T;T⁻¹]} (h : IsCyclotomicExpansion D o c)
    (h' : IsCyclotomicExpansion D o c') : c = c' := by
  have key : ∀ (N : ℕ) (n : D.Component → ℕ), ∑ i, n i = N → c n = c' n := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro n hn
      have e := (h n).symm.trans (h' n)
      have hmem : n ∈ Fintype.piFinset fun i => Finset.range (n i + 1) :=
        Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_self _)
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
        Finset.sum_congr rfl fun k hk => ?_] at e
      · exact mul_left_cancel₀ (prod_cyclotomicFactor_self_ne_zero n) (add_right_cancel e)
      · have hk1 := Finset.mem_erase.1 hk
        have hk2 : ∀ i, k i ≤ n i := fun i =>
          Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk1.2 i))
        have hlt : ∑ i, k i < ∑ i, n i := by
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hk1.1
          exact Finset.sum_lt_sum (fun i _ => hk2 i)
            ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hk2 i) hi⟩
        rw [ih _ (hn ▸ hlt) k rfl]
  exact funext fun n => key _ n rfl

/-- The member with all indices `0` is the value `1` on the trivial colours. -/
theorem isCyclotomicExpansion_apply_zero {D : PD} {o : D.Orientation}
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (h : IsCyclotomicExpansion D o c) :
    c (fun _ => 0) = 1 := by
  have h0 := h fun _ => 0
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_zero, Finset.sum_eq_single fun _ => 0] at h0
  · simpa [cyclotomicFactor_zero, QuantumGroup.qInt_one] using h0.symm
  · intro k hk hk'
    refine absurd (funext fun i => ?_) hk'
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)
    omega
  · intro hk
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_self _)) hk

/-- The trivial links: the expansion of a diagram without crossings is `1, 0, 0, …`. -/
theorem isCyclotomicExpansion_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) :
    IsCyclotomicExpansion D o fun k => if k = fun _ => 0 then 1 else 0 := by
  intro n
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_of_numCrossings_eq_zero D o h,
    Finset.sum_eq_single fun _ => 0]
  · beta_reduce
    rw [if_pos rfl, mul_one, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp only [← mul_pow, neg_mul_neg, one_mul, one_pow, Finset.prod_const_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [cyclotomicFactor_zero, ← Nat.cast_succ, QuantumGroup.qInt_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_unit_T_two_zpow]
    congr 1
    push_cast
    ring
  · intro k _ hk
    beta_reduce
    rw [if_neg hk, mul_zero]
  · intro hk
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.succ_pos _)) hk

/-- The diagrams of the unknot with one crossing have the expansion `1, 0, 0, …` too: the framing of
the diagram does not matter. -/
theorem isCyclotomicExpansion_kinkCode (b : Bool) (o : (Example.kinkCode b).Orientation) :
    IsCyclotomicExpansion (Example.kinkCode b) o fun k => if k = fun _ => 0 then 1 else 0 := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.card_component_kinkCode b)
  intro n
  obtain ⟨m, rfl⟩ : ∃ m, n = fun _ => m :=
    ⟨n default, funext fun i => by rw [Subsingleton.elim i default]⟩
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_kinkCode,
    Finset.sum_eq_single fun _ => 0]
  · beta_reduce
    rw [if_pos rfl, mul_one, Fintype.prod_unique, Fintype.sum_unique, ← mul_assoc, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_mul, cyclotomicFactor_zero, ← Nat.cast_succ,
      QuantumGroup.qInt_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_unit_T_two_zpow]
    congr 1
    push_cast
    ring
  · intro k _ hk
    beta_reduce
    rw [if_neg hk, mul_zero]
  · intro hk
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.succ_pos _)) hk

/-- Knots: for a diagram with one component the expansion is the one of the source,
`J_K(V_n) = ∑_{k ≤ n} [n + k + 1 choose 2k + 1] {k}! c(k)`. -/
theorem isCyclotomicExpansion_iff_of_card_component_eq_one {D : PD} (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]) :
    IsCyclotomicExpansion D o c ↔ ∀ n : ℕ,
      (-1) ^ n * LinkPoly.multiColoredJones D o (fun _ => n) =
        ∑ k ∈ Finset.range (n + 1),
          cyclotomicFactor (isUnit_T 2).unit k n * c fun _ => k := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hD
  have key : ∀ n : ℕ, (∑ k ∈ Fintype.piFinset fun _ : D.Component => Finset.range (n + 1),
      (∏ i, cyclotomicFactor (isUnit_T (R := ℤ) 2).unit (k i) n) * c k) =
        ∑ k ∈ Finset.range (n + 1),
          cyclotomicFactor (isUnit_T 2).unit k n * c fun _ => k := by
    intro n
    refine Finset.sum_nbij' (fun k => k default) (fun k _ => k) ?_ ?_ ?_ ?_ ?_
    · exact fun k hk => Fintype.mem_piFinset.1 hk default
    · exact fun k hk => Fintype.mem_piFinset.2 fun _ => hk
    · exact fun k _ => funext fun i => by rw [Subsingleton.elim i default]
    · exact fun k _ => rfl
    · intro k _
      have hk : (fun _ => k default) = k := funext fun i => by rw [Subsingleton.elim i default]
      rw [Fintype.prod_unique, hk]
  constructor
  · intro h n
    have := h fun _ => n
    rwa [Fintype.sum_unique, key] at this
  · intro h n
    have hn : n = fun _ => n default := funext fun i => by rw [Subsingleton.elim i default]
    rw [hn, Fintype.sum_unique, h, key]

/-- The left-handed trefoil: the members of its expansion with the indices `1` and `2` are the
values `-v⁴ {3}{2} / {1}` and `v¹⁰ {5}{4}{3} / {1}` of the formula. -/
theorem isCyclotomicExpansion_trefoilLeft {c : (Example.trefoilLeft.Component → ℕ) → ℤ[T;T⁻¹]}
    (h : IsCyclotomicExpansion Example.trefoilLeft Example.trefoilLeftOrientation c) :
    c (fun _ => 1) = trefoilCyclotomicCoefficient (isUnit_T 2).unit 1 ∧
      c (fun _ => 2) = trefoilCyclotomicCoefficient (isUnit_T 2).unit 2 := by
  have h' := (isCyclotomicExpansion_iff_of_card_component_eq_one _
    LinkPoly.CableWitness.card_component_values.2.2.2.1 c).1 h
  obtain ⟨t1, t2⟩ :=
    sum_cyclotomicFactor_mul_trefoilCyclotomicCoefficient (isUnit_T (R := ℤ) 2).unit
  have h1 := h' 1
  have h2 := h' 2
  have q2 : QuantumGroup.qInt (isUnit_T (R := ℤ) 2).unit 2 = T 2 + T (-2) := by
    have := QuantumGroup.qInt_natCast (isUnit_T (R := ℤ) 2).unit 2
    norm_num [Finset.sum_range_succ, val_unit_T_two_zpow] at this
    exact this
  have q3 : QuantumGroup.qInt (isUnit_T (R := ℤ) 2).unit 3 = T 4 + 1 + T (-4) := by
    have := QuantumGroup.qInt_natCast (isUnit_T (R := ℤ) 2).unit 3
    norm_num [Finset.sum_range_succ, val_unit_T_two_zpow] at this
    exact this
  have e1 := prod_cyclotomicFactor_self_ne_zero fun _ : Unit => 1
  have e2 := prod_cyclotomicFactor_self_ne_zero fun _ : Unit => 2
  rw [Fintype.prod_unique] at e1 e2
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_trefoilLeft_one, Finset.sum_range_succ,
    Finset.sum_range_one, isCyclotomicExpansion_apply_zero h, cyclotomicFactor_zero] at h1
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_trefoilLeft_two, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, isCyclotomicExpansion_apply_zero h,
    cyclotomicFactor_zero] at h2
  norm_num [q2, q3, IsUnit.unit_spec, T_pow] at h1 h2 t1 t2
  have k1 := mul_left_cancel₀ e1 (add_left_cancel (h1.symm.trans t1))
  rw [k1] at h2
  exact ⟨k1, mul_left_cancel₀ e2 (add_left_cancel (h2.symm.trans t2))⟩

end Expansion

end CyclotomicExpansionSanity

end Published3

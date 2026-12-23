/-
Tests for the idempotent `e_m` of the nilHecke ring.
-/
import Canon.RingTheory.NilHecke.Faithful
import Canon.RingTheory.NilHecke.GradedPolynomialRing.Sanity
import Canon.RingTheory.NilHecke.OperatorIdempotent
import Canon.RingTheory.NilHecke.OperatorRing.Sanity

/-!
# Tests for `NilHeckeRing.operatorIdempotent`

* The word: `longestWord n` lists, for `k = 0, …, n - 1` in turn, the indices `k, …, 0`
  (`map_val_longestWord`); it is a word of the reversal of the order
  (`prod_map_swap_longestWord`) with `n (n + 1) / 2` letters (`length_longestWord`), hence a
  reduced word of the longest permutation.
* The operators: `e_{n+1}` applies `∂_{w₀}` and then multiplies by `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`
  (`coe_operatorIdempotent`, `operatorIdempotent_apply`), and `∂_{w₀}` is the operator
  `MvPolynomial.divDiffOfPerm ℤ w₀` of the library (`prod_map_dividedDifference_longestWord`).
* Independence of the reduced word: every word of the reversal of the order with `n (n + 1) / 2`
  letters gives the operator `∂_{w₀}` (`prod_map_dividedDifference_eq_of_reduced`) and the
  element `e_{n+1}` (`operatorIdempotent_eq_of_reduced`); for three variables
  `∂₀ ∂₁ ∂₀ = ∂₁ ∂₀ ∂₁` (`longestOperatorDiff_two`) and `e₃ = x₀² x₁ ∂₀ ∂₁ ∂₀ = x₀² x₁ ∂₁ ∂₀ ∂₁`
  (`operatorIdempotent_two`).
* Values: `∂_{w₀}` sends `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}` to `1` (`longestOperatorDiff_apply_stair`), so
  `e_{n+1}` fixes this monomial (`operatorIdempotent_apply_stair`); `e₁ = 1`
  (`operatorIdempotent_zero`), `e₂ = x₀ ∂₀` (`operatorIdempotent_one`) sends `1`, `x₀`, `x₁` to
  `0`, `x₀`, `-x₀` (`operatorIdempotent_one_values`), and `e_{n+2}` sends `1` to `0`
  (`operatorIdempotent_succ_apply_one`).
* The assertions of the source: `e_{n+1}` is an idempotent (`isIdempotentElem_operatorIdempotent`)
  and is homogeneous of degree `0` (`operatorIdempotent_mem_polynomialComponent`), the divided
  difference operators lowering degrees by `2` (`dividedDifference_mem_polynomialComponent`).
* Elements that are not `e_{n+1}`: `0` (`operatorIdempotent_ne_zero`), `1` for at least two
  variables (`operatorIdempotent_succ_ne_one`), the product `∂₀ x₀` in the other order
  (`operatorDiff_mul_operatorX_ne`); with the wrong variable, `x₁ ∂₀` is not an idempotent
  (`not_isIdempotentElem_operatorX_one_mul_operatorDiff`).
* The library: `e_{n+1}` is the operator of `NilHeckeAlgebra.idempotent ℤ n`
  (`nilHeckeAlgebra_polynomialRep_idempotent`), and of the corresponding product of generators of
  `NilHeckeRing n` (`polynomialRep_prod`).
-/

namespace NilHeckeRing

open MvPolynomial

variable {n : ℕ}

/-! ### The reduced word of the longest permutation -/

/-- The numbers at most `k` among `0, …, n - 1` are `0, …, k`, for `k < n`. -/
theorem filter_le_range {n k : ℕ} (hk : k < n) :
    (List.range n).filter (fun j => j ≤ k) = List.range (k + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · rw [ih h, List.filter_cons_of_neg (by simp; omega), List.filter_nil, List.append_nil]
    · rw [List.filter_eq_self.2 (fun j hj => by simpa using (List.mem_range.1 hj).le),
        List.filter_cons_of_pos (by simp), List.filter_nil, ← List.range_succ]

/-- The indices of the letters of `longestWord n`: for `k = 0, …, n - 1` in turn, the numbers
`k, k - 1, …, 0`. -/
theorem map_val_longestWord (n : ℕ) :
    (longestWord n).map Fin.val = (List.range n).flatMap fun k => (List.range (k + 1)).reverse := by
  rw [longestWord, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  have h : (List.finRange n).filter (fun j => j ≤ k) =
      (List.finRange n).filter ((fun j : ℕ => decide (j ≤ (k : ℕ))) ∘ Fin.val) :=
    List.filter_congr fun j _ => by simp
  rw [List.map_reverse, h, ← List.filter_map, List.map_coe_finRange_eq_range]
  exact congrArg List.reverse (filter_le_range k.2)

/-- The indices of the letters of the word `Schubert.downWord n k`: the numbers `k - 1, …, 0`. -/
theorem map_val_downWord (n : ℕ) :
    ∀ k, k ≤ n → (Schubert.downWord n k).map Fin.val = (List.range k).reverse
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Schubert.downWord_succ n k (by omega), List.map_cons, map_val_downWord n k (by omega),
      List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- The indices of the letters of the word `Schubert.topWord n k`. -/
theorem map_val_topWord (n : ℕ) :
    ∀ k, k ≤ n → (Schubert.topWord n k).map Fin.val =
      (List.range k).flatMap fun i => (List.range (i + 1)).reverse
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Schubert.topWord, List.map_append, map_val_topWord n k (by omega),
      map_val_downWord n (k + 1) hk]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- The word `longestWord n` is the word `Schubert.topWord n n` of the library. -/
theorem longestWord_eq_topWord (n : ℕ) : longestWord n = Schubert.topWord n n :=
  List.map_injective_iff.2 Fin.val_injective
    ((map_val_longestWord n).trans (map_val_topWord n n le_rfl).symm)

/-- The word `longestWord n` is a word of the longest permutation of `0, …, n`, the reversal of
the order: the product of the exchanges `s_j` of `j` and `j + 1` along it sends `i` to `n - i`. -/
theorem prod_map_swap_longestWord (n : ℕ) :
    ((longestWord n).map fun j : Fin n => Equiv.swap j.castSucc j.succ).prod = Fin.revPerm := by
  rw [longestWord_eq_topWord]
  exact Schubert.topWord_prod n

/-- The word `longestWord n` has `n (n + 1) / 2` letters, the number of inversions of the
reversal of the order. -/
theorem length_longestWord (n : ℕ) : (longestWord n).length = n * (n + 1) / 2 := by
  have h : (longestWord n).length = ((longestWord n).map Fin.val).length := (List.length_map _).symm
  rw [h, map_val_longestWord]
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_reverse, List.length_range]
    have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have h3 : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h3
    rw [ha, hb, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith

/-! ### The operators -/

/-- The element `operatorX i` of the nilHecke ring is the multiplication by `x_i`. -/
theorem coe_operatorX (i : Fin (n + 1)) :
    (operatorX i : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) = LinearMap.mulLeft ℤ (X i) :=
  rfl

/-- The element `operatorDiff j` of the nilHecke ring is the divided difference operator `∂_j`. -/
theorem coe_operatorDiff (j : Fin n) :
    (operatorDiff j : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) = dividedDifference j :=
  rfl

/-- As an operator, `∂_{w₀}` is the composite of the divided difference operators along the word
`longestWord n`. -/
theorem coe_longestOperatorDiff (n : ℕ) :
    (longestOperatorDiff n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) =
      ((longestWord n).map dividedDifference).prod := by
  rw [longestOperatorDiff, SubmonoidClass.coe_list_prod, List.map_map]
  rfl

/-- As an operator, `e_{n+1}` applies `∂_{w₀}` and then multiplies by the monomial
`x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`. -/
theorem coe_operatorIdempotent (n : ℕ) :
    (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) =
      LinearMap.mulLeft ℤ (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) *
        ((longestWord n).map dividedDifference).prod := by
  have h : LinearMap.mulLeft ℤ
      (∏ k : Fin (n + 1), (X k : MvPolynomial (Fin (n + 1)) ℤ) ^ (n - (k : ℕ))) =
      Algebra.lmul ℤ _ (∏ k : Fin (n + 1), (X k : MvPolynomial (Fin (n + 1)) ℤ) ^ (n - (k : ℕ))) :=
    rfl
  rw [operatorIdempotent, Subring.coe_mul, coe_longestOperatorDiff, SubmonoidClass.coe_list_prod,
    List.map_ofFn, h, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  refine congrArg (· * _) (congrArg List.prod (congrArg List.ofFn (funext fun k => ?_)))
  rw [Function.comp_apply, Function.comp_apply, SubmonoidClass.coe_pow, map_pow]
  rfl

/-- The divided difference operator `∂_j` is the operator `MvPolynomial.divDiff ℤ j` of the
library. -/
theorem dividedDifference_eq_divDiff (j : Fin n) :
    dividedDifference j = MvPolynomial.divDiff ℤ j :=
  (polynomialRep_u j).symm.trans (polynomialRep_u_eq_neg_demazure j).2

/-- The operator `∂_{w₀}` is the operator `MvPolynomial.divDiffOfPerm ℤ w₀` of the library, for
its longest permutation `w₀`, and the word `longestWord n` is a reduced word of `w₀`. -/
theorem prod_map_dividedDifference_longestWord (n : ℕ) :
    ((longestWord n).map dividedDifference).prod =
        divDiffOfPerm ℤ (Equiv.Perm.longestElement n) ∧
      Equiv.Perm.coxeterLength n (Equiv.Perm.longestElement n) = (longestWord n).length := by
  have hW := Schubert.stepWord ℤ n (Schubert.hWordSpec n) (Schubert.hGenMul n)
    (Schubert.hDesc2 n) (Schubert.hDesc3 n) (Schubert.topWord n n)
  have h1 : (dividedDifference : Fin n → Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) =
      MvPolynomial.divDiff ℤ := funext dividedDifference_eq_divDiff
  have h := Schubert.topWord_stair ℤ n
  rw [Schubert.topWord_prod, ← (Schubert.hLongest n).1] at hW
  rw [longestWord_eq_topWord, h1]
  split_ifs at hW with hc
  · exact ⟨hW, hc⟩
  · rw [hW, LinearMap.zero_apply] at h
    exact absurd h zero_ne_one

/-! ### Independence of the reduced word -/

/-- The operator `∂_{w₀}` does not depend on the reduced word of `w₀`: along every word of the
reversal of the order with `n (n + 1) / 2` letters, the composite of the divided difference
operators is `∂_{w₀}`. -/
theorem prod_map_dividedDifference_eq_of_reduced (l : List (Fin n))
    (hp : (l.map fun j : Fin n => Equiv.swap j.castSucc j.succ).prod = Fin.revPerm)
    (hl : l.length = n * (n + 1) / 2) :
    (l.map dividedDifference).prod =
      (longestOperatorDiff n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) := by
  obtain ⟨h1, h2⟩ := prod_map_dividedDifference_longestWord n
  have hW := Schubert.stepWord ℤ n (Schubert.hWordSpec n) (Schubert.hGenMul n)
    (Schubert.hDesc2 n) (Schubert.hDesc3 n) l
  have hp' : (l.map (Equiv.Perm.coxeterGen n)).prod = Equiv.Perm.longestElement n :=
    hp.trans (Schubert.hLongest n).1.symm
  rw [hp', if_pos (by rw [h2, length_longestWord, hl])] at hW
  rw [coe_longestOperatorDiff, h1, ← hW, funext dividedDifference_eq_divDiff]

/-- For three variables the two reduced words `s₀ s₁ s₀` and `s₁ s₀ s₁` of the longest
permutation give the same operator. -/
theorem longestOperatorDiff_two :
    (longestOperatorDiff 2 : Module.End ℤ (MvPolynomial (Fin 3) ℤ)) =
      dividedDifference 1 * dividedDifference 0 * dividedDifference 1 := by
  rw [coe_longestOperatorDiff, (by decide : longestWord 2 = [0, 1, 0])]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  exact dividedDifference_braid (0 : Fin 2) 1 rfl

/-! ### Values -/

/-- The operator `∂_{w₀}` sends the monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}` to `1`. -/
theorem longestOperatorDiff_apply_stair (n : ℕ) :
    (longestOperatorDiff n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ))
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) = 1 := by
  rw [coe_longestOperatorDiff, longestWord_eq_topWord, funext dividedDifference_eq_divDiff]
  exact Schubert.topWord_stair ℤ n

/-- The operator `e_{n+1}` sends `f` to `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1} ∂_{w₀} f`. -/
theorem operatorIdempotent_apply (n : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) f =
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) *
        (longestOperatorDiff n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) f := by
  rw [coe_operatorIdempotent, coe_longestOperatorDiff, Module.End.mul_apply,
    LinearMap.mulLeft_apply]

/-- The operator `e_{n+1}` fixes the monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}`. -/
theorem operatorIdempotent_apply_stair (n : ℕ) :
    (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ))
      (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ))) = ∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)) := by
  rw [operatorIdempotent_apply, longestOperatorDiff_apply_stair, mul_one]

/-- For one variable, `e₁ = 1`. -/
theorem operatorIdempotent_zero : operatorIdempotent 0 = 1 := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  rw [operatorIdempotent_apply, coe_longestOperatorDiff, (by decide : longestWord 0 = [])]
  simp

/-- For two variables, `e₂ = x₀ ∂₀`. -/
theorem operatorIdempotent_one : operatorIdempotent 1 = operatorX 0 * operatorDiff 0 := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  rw [operatorIdempotent_apply, coe_longestOperatorDiff, (by decide : longestWord 1 = [0])]
  simp [coe_operatorX, coe_operatorDiff]

/-- For two variables, `e₂` sends `1` to `0`, `x₀` to `x₀` and `x₁` to `-x₀`. -/
theorem operatorIdempotent_one_values :
    (operatorIdempotent 1 : Module.End ℤ (MvPolynomial (Fin 2) ℤ)) 1 = 0 ∧
      (operatorIdempotent 1 : Module.End ℤ (MvPolynomial (Fin 2) ℤ)) (X 0) = X 0 ∧
      (operatorIdempotent 1 : Module.End ℤ (MvPolynomial (Fin 2) ℤ)) (X 1) = -X 0 := by
  have hne : (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ := Fin.castSucc_lt_succ.ne
  rw [operatorIdempotent_one, Subring.coe_mul, coe_operatorX, coe_operatorDiff]
  simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, dividedDifference]
  refine ⟨?_, ?_, ?_⟩
  · rw [Soergel.demazure_one hne, mul_zero]
  · rw [show (X 0 : MvPolynomial (Fin 2) ℤ) = X (0 : Fin 1).castSucc from rfl,
      Soergel.demazure_X_left hne, mul_one]
  · rw [show (X 1 : MvPolynomial (Fin 2) ℤ) = X (0 : Fin 1).succ from rfl,
      Soergel.demazure_X_right hne, mul_neg, mul_one]

/-- The element `e_{n+1}` does not depend on the reduced word of `w₀` along which `∂_{w₀}` is
taken: for every word of the reversal of the order with `n (n + 1) / 2` letters, it is the
product of the monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}` and of the divided difference operators along
this word. -/
theorem operatorIdempotent_eq_of_reduced (l : List (Fin n))
    (hp : (l.map fun j : Fin n => Equiv.swap j.castSucc j.succ).prod = Fin.revPerm)
    (hl : l.length = n * (n + 1) / 2) :
    operatorIdempotent n =
      (List.ofFn fun k : Fin (n + 1) => operatorX k ^ (n - (k : ℕ))).prod *
        (l.map operatorDiff).prod := by
  have h : longestOperatorDiff n = (l.map operatorDiff).prod := by
    refine Subtype.ext ?_
    rw [← prod_map_dividedDifference_eq_of_reduced l hp hl, SubmonoidClass.coe_list_prod,
      List.map_map]
    rfl
  rw [operatorIdempotent, h]

/-- For three variables, `e₃ = x₀² x₁ ∂₀ ∂₁ ∂₀ = x₀² x₁ ∂₁ ∂₀ ∂₁`, along the two reduced words
`s₀ s₁ s₀` and `s₁ s₀ s₁` of the longest permutation. -/
theorem operatorIdempotent_two :
    operatorIdempotent 2 =
        operatorX 0 ^ 2 * operatorX 1 * (operatorDiff 0 * operatorDiff 1 * operatorDiff 0) ∧
      operatorIdempotent 2 =
        operatorX 0 ^ 2 * operatorX 1 * (operatorDiff 1 * operatorDiff 0 * operatorDiff 1) := by
  have h : longestOperatorDiff 2 = operatorDiff 0 * operatorDiff 1 * operatorDiff 0 := by
    rw [longestOperatorDiff, (by decide : longestWord 2 = [0, 1, 0])]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have h' : longestOperatorDiff 2 = operatorDiff 1 * operatorDiff 0 * operatorDiff 1 :=
    Subtype.ext longestOperatorDiff_two
  have hx : (List.ofFn fun k : Fin (2 + 1) => (operatorX k : operatorRing 2) ^ (2 - (k : ℕ))).prod =
      operatorX 0 ^ 2 * operatorX 1 := by
    simp [List.ofFn_succ]
  refine ⟨?_, ?_⟩
  · rw [operatorIdempotent, hx, h]
  · rw [operatorIdempotent, hx, h']

/-! ### Idempotence -/

/-- As an operator, `e_{n+1}` is the operator by which the element `NilHeckeAlgebra.idempotent`
of the nilHecke algebra of the library, given by generators and relations, acts on polynomials. -/
theorem nilHeckeAlgebra_polynomialRep_idempotent (n : ℕ) :
    NilHeckeAlgebra.polynomialRep ℤ n (NilHeckeAlgebra.idempotent ℤ n) =
      (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) := by
  rw [NilHeckeAlgebra.polynomialRep_idempotent, coe_operatorIdempotent,
    (prod_map_dividedDifference_longestWord n).1]
  rfl

/-- The element `e_{n+1}` is an idempotent of the nilHecke ring. -/
theorem isIdempotentElem_operatorIdempotent (n : ℕ) : IsIdempotentElem (operatorIdempotent n) := by
  refine Subtype.ext ?_
  rw [Subring.coe_mul, ← nilHeckeAlgebra_polynomialRep_idempotent]
  exact NilHeckeAlgebra.isIdempotentElem_polynomialRep_idempotent ℤ n

/-- In the ring `NilHeckeRing n` given by generators and relations, the element
`χ₀ⁿ χ₁ⁿ⁻¹ ⋯ χ_{n-1} (u₀) (u₁ u₀) ⋯ (u_{n-1} ⋯ u₀)` acts on polynomials as `e_{n+1}`. -/
theorem polynomialRep_prod (n : ℕ) :
    polynomialRep n ((List.ofFn fun k : Fin (n + 1) => χ k ^ (n - (k : ℕ))).prod *
        ((longestWord n).map u).prod) =
      (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) := by
  rw [operatorIdempotent, longestOperatorDiff, Subring.coe_mul, SubmonoidClass.coe_list_prod,
    SubmonoidClass.coe_list_prod, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn, List.map_map, List.map_map]
  refine congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun k => ?_)))
    (congrArg List.prod (List.map_congr_left fun j _ => ?_))
  · rw [Function.comp_apply, Function.comp_apply, map_pow, polynomialRep_χ,
      SubmonoidClass.coe_pow, coe_operatorX]
  · rw [Function.comp_apply, Function.comp_apply, polynomialRep_u, coe_operatorDiff]

/-! ### Degrees -/

/-- A divided difference operator lowers degrees by `2`, every variable having degree `2`, and
it kills the polynomials of degree less than `2`. -/
theorem dividedDifference_mem_polynomialComponent (j : Fin n) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) d) :
    dividedDifference j f ∈ NilHecke.polynomialComponent (n + 1) (d - 2) ∧
      (d < 2 → dividedDifference j f = 0) := by
  rcases d with _ | _ | d
  · rw [NilHecke.GradedPolynomialRingSanity.polynomialComponent_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    have h : dividedDifference j (algebraMap ℤ (MvPolynomial (Fin (n + 1)) ℤ) c) = 0 := by
      rw [← polynomialRep_u]
      exact polynomialRep_u_C j c
    exact ⟨h ▸ Submodule.zero_mem _, fun _ => h⟩
  · have h := NilHecke.GradedPolynomialRingSanity.polynomialComponent_two_mul_add_one (n + 1) 0
    rw [mul_zero, zero_add] at h
    rw [h, Submodule.mem_bot] at hf
    rw [hf, map_zero]
    exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    rw [← polynomialRep_u]
    exact polynomialRep_u_mem_polynomialComponent j hf

/-- The composite of `r` divided difference operators lowers degrees by `2 r`, and it kills the
polynomials of degree less than `2 r`. -/
theorem prod_map_dividedDifference_mem_polynomialComponent (l : List (Fin n)) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) d) :
    (l.map dividedDifference).prod f ∈ NilHecke.polynomialComponent (n + 1) (d - 2 * l.length) ∧
      (d < 2 * l.length → (l.map dividedDifference).prod f = 0) := by
  induction l with
  | nil => exact ⟨by simpa using hf, fun h => absurd h (by simp)⟩
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons]
    obtain ⟨h1, h2⟩ := dividedDifference_mem_polynomialComponent j ih.1
    refine ⟨?_, fun h => ?_⟩
    · rw [show d - 2 * (l.length + 1) = d - 2 * l.length - 2 by omega]
      exact h1
    · by_cases h' : d < 2 * l.length
      · rw [ih.2 h', map_zero]
      · exact h2 (by omega)

/-- The monomial `x₀ⁿ x₁ⁿ⁻¹ ⋯ x_{n-1}` has degree `n (n + 1)`, every variable having degree `2`. -/
theorem prod_X_pow_mem_polynomialComponent (n : ℕ) :
    (∏ k : Fin (n + 1), X k ^ (n - (k : ℕ)) : MvPolynomial (Fin (n + 1)) ℤ) ∈
      NilHecke.polynomialComponent (n + 1) (n * (n + 1)) := by
  have h : ∑ k : Fin (n + 1), (n - (k : ℕ)) • 2 = n * (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (n - k) • 2) (n + 1)]
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_range_reflect]
    have h2 := Finset.sum_range_id_mul_two (n + 1)
    have h3 : ∑ j ∈ Finset.range (n + 1), (n - (n + 1 - 1 - j)) = ∑ j ∈ Finset.range (n + 1), j :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.1 hj
        omega
    rw [h3, h2, Nat.add_sub_cancel, mul_comm]
  rw [← h]
  exact IsWeightedHomogeneous.prod _ _ _ fun k _ =>
    (isWeightedHomogeneous_X ℤ (fun _ : Fin (n + 1) => 2) k).pow (n - (k : ℕ))

/-- The element `e_{n+1}` is homogeneous of degree `0`: as an operator it sends a polynomial of
degree `d` to a polynomial of degree `d`, every variable having degree `2`. -/
theorem operatorIdempotent_mem_polynomialComponent (n : ℕ) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℤ} (hf : f ∈ NilHecke.polynomialComponent (n + 1) d) :
    (operatorIdempotent n : Module.End ℤ (MvPolynomial (Fin (n + 1)) ℤ)) f ∈
      NilHecke.polynomialComponent (n + 1) d := by
  rw [operatorIdempotent_apply, coe_longestOperatorDiff]
  obtain ⟨h1, h2⟩ := prod_map_dividedDifference_mem_polynomialComponent (longestWord n) hf
  have hlen : 2 * (longestWord n).length = n * (n + 1) := by
    rw [length_longestWord]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  by_cases h : d < 2 * (longestWord n).length
  · rw [h2 h, mul_zero]
    exact Submodule.zero_mem _
  · have h3 := SetLike.mul_mem_graded (prod_X_pow_mem_polynomialComponent n) h1
    rwa [hlen, Nat.add_sub_cancel' (by omega)] at h3

/-- For at least two variables, `e_{n+2}` sends `1` to `0`. -/
theorem operatorIdempotent_succ_apply_one (n : ℕ) :
    (operatorIdempotent (n + 1) : Module.End ℤ (MvPolynomial (Fin (n + 1 + 1)) ℤ)) 1 = 0 := by
  have h1 : (1 : MvPolynomial (Fin (n + 1 + 1)) ℤ) ∈ NilHecke.polynomialComponent (n + 1 + 1) 0 :=
    SetLike.GradedOne.one_mem
  have hlen : 0 < 2 * (longestWord (n + 1)).length := by
    rw [length_longestWord, Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd]
    positivity
  rw [operatorIdempotent_apply, coe_longestOperatorDiff,
    (prod_map_dividedDifference_mem_polynomialComponent (longestWord (n + 1)) h1).2 hlen, mul_zero]

/-! ### Elements that are not `e_{n+1}` -/

/-- The idempotent `e_{n+1}` is not `0`. -/
theorem operatorIdempotent_ne_zero (n : ℕ) : operatorIdempotent n ≠ 0 := fun h => by
  have h1 := operatorIdempotent_apply_stair n
  rw [h, Subring.coe_zero, LinearMap.zero_apply] at h1
  exact Finset.prod_ne_zero_iff.2 (fun k _ => pow_ne_zero _ (X_ne_zero k)) h1.symm

/-- For at least two variables, the idempotent `e_{n+2}` is not `1`. -/
theorem operatorIdempotent_succ_ne_one (n : ℕ) : operatorIdempotent (n + 1) ≠ 1 := fun h => by
  have h1 := operatorIdempotent_succ_apply_one n
  rw [h, Subring.coe_one, Module.End.one_apply] at h1
  exact one_ne_zero h1

/-- For two variables, the product `∂₀ x₀` in the other order is not `e₂ = x₀ ∂₀`: it sends `1`
to `1`. -/
theorem operatorDiff_mul_operatorX_ne : operatorDiff 0 * operatorX 0 ≠ operatorIdempotent 1 :=
  fun h => by
    have hne : (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ := Fin.castSucc_lt_succ.ne
    have h1 := congrArg (fun a : operatorRing 1 =>
      (a : Module.End ℤ (MvPolynomial (Fin 2) ℤ)) 1) h
    simp only [Subring.coe_mul, coe_operatorX, coe_operatorDiff, Module.End.mul_apply,
      LinearMap.mulLeft_apply, mul_one, operatorIdempotent_one_values.1, dividedDifference] at h1
    rw [show (X 0 : MvPolynomial (Fin 2) ℤ) = X (0 : Fin 1).castSucc from rfl,
      Soergel.demazure_X_left hne] at h1
    exact one_ne_zero h1

/-- For two variables, the element `x₁ ∂₀`, with the wrong variable, is not an idempotent: its
square is `-x₁ ∂₀`. -/
theorem not_isIdempotentElem_operatorX_one_mul_operatorDiff :
    ¬IsIdempotentElem (operatorX 1 * operatorDiff (0 : Fin 1)) := fun h => by
  have hne : (0 : Fin 1).castSucc ≠ (0 : Fin 1).succ := Fin.castSucc_lt_succ.ne
  have h1 := congrArg (fun a : operatorRing 1 =>
    (a : Module.End ℤ (MvPolynomial (Fin 2) ℤ)) (X 0)) h
  simp only [Subring.coe_mul, coe_operatorX, coe_operatorDiff, Module.End.mul_apply,
    LinearMap.mulLeft_apply, dividedDifference] at h1
  rw [show (X 0 : MvPolynomial (Fin 2) ℤ) = X (0 : Fin 1).castSucc from rfl,
    Soergel.demazure_X_left hne, mul_one,
    show (X 1 : MvPolynomial (Fin 2) ℤ) = X (0 : Fin 1).succ from rfl,
    Soergel.demazure_X_right hne, mul_neg, mul_one] at h1
  have h2 : (2 : MvPolynomial (Fin 2) ℤ) * X (0 : Fin 1).succ = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · exact X_ne_zero _ h3

end NilHeckeRing

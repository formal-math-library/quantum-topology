import Canon.Published.KacMoody.FreeVerma
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module

/-!
# Tests for the raising operators on the free algebra

With the Cartan operators and the left multiplications the raising operators satisfy the relations
of the auxiliary Lie algebra, and they are the only ones with `e i (1) = 0` which do.  In rank one
they are those of the Verma modules of `𝔰𝔩₂`.  For a Cartan matrix they send the elements of the
Serre relations to `0`.
-/

namespace Published.KacMoody.FreeVermaSanity

open FreeAlgebra (ι)

variable {I k : Type*} [CommRing k]

/-- The basis vector of a word is the product of its letters. -/
theorem basis_eq (w : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid k I w = (w.toList.map (ι k)).prod := by
  have h : FreeAlgebra.basisFreeMonoid k I w =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.of k (FreeMonoid I) w) := rfl
  rw [h, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  simp [FreeMonoid.lift_apply]

/-- A linear map on the free algebra is determined by its values on words. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] {f g : FreeAlgebra k I →ₗ[k] M}
    (h : ∀ w : List I, f (w.map (ι k)).prod = g (w.map (ι k)).prod) : f = g := by
  refine (FreeAlgebra.basisFreeMonoid k I).ext fun w => ?_
  rw [basis_eq]
  exact h _

variable (A : Matrix I I k) (μ : I → k) (i : I)

/-- A word is an eigenvector of the Cartan operator. -/
theorem cartanOperator_word (w : List I) :
    cartanOperator A μ i (w.map (ι k)).prod =
      (μ i - (w.map (A i)).sum) • (w.map (ι k)).prod := by
  have h := (FreeAlgebra.basisFreeMonoid k I).constr_basis k
    (fun w => (μ i - (w.toList.map (A i)).sum) • FreeAlgebra.basisFreeMonoid k I w)
    (FreeMonoid.ofList w)
  rw [basis_eq, FreeMonoid.toList_ofList] at h
  exact h

/-- The unit element has the highest weight `μ`. -/
theorem cartanOperator_one : cartanOperator A μ i 1 = μ i • 1 := by
  simpa using cartanOperator_word A μ i []

/-- The relation `[h i, f j] = -A i j f j`. -/
theorem cartanOperator_ι_mul (j : I) (a : FreeAlgebra k I) :
    cartanOperator A μ i (ι k j * a) =
      ι k j * cartanOperator A μ i a - A i j • (ι k j * a) := by
  have h : cartanOperator A μ i ∘ₗ LinearMap.mulLeft k (ι k j) =
      LinearMap.mulLeft k (ι k j) ∘ₗ cartanOperator A μ i -
        A i j • LinearMap.mulLeft k (ι k j) := by
    refine linearMap_ext fun w => ?_
    have h1 := cartanOperator_word A μ i (j :: w)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons] at h1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, h1, cartanOperator_word, mul_smul_comm]
    module
  exact LinearMap.congr_fun h a

variable [DecidableEq I]

/-- The value of the raising operator on a word. -/
theorem raisingOperator_word (w : List I) :
    raisingOperator A μ i (w.map (ι k)).prod = raiseWord A μ i w := by
  have h := (FreeAlgebra.basisFreeMonoid k I).constr_basis k
    (fun w => raiseWord A μ i w.toList) (FreeMonoid.ofList w)
  rw [basis_eq, FreeMonoid.toList_ofList] at h
  exact h

/-- The unit element is a highest weight vector. -/
theorem raisingOperator_one : raisingOperator A μ i 1 = 0 :=
  raisingOperator_word A μ i []

/-- The relation `[e i, f j] = δ_ij h i`. -/
theorem raisingOperator_ι_mul (j : I) (a : FreeAlgebra k I) :
    raisingOperator A μ i (ι k j * a) =
      (if i = j then cartanOperator A μ i a else 0) + ι k j * raisingOperator A μ i a := by
  have h : raisingOperator A μ i ∘ₗ LinearMap.mulLeft k (ι k j) =
      (if i = j then cartanOperator A μ i else 0) +
        LinearMap.mulLeft k (ι k j) ∘ₗ raisingOperator A μ i := by
    refine linearMap_ext fun w => ?_
    have h1 := raisingOperator_word A μ i (j :: w)
    rw [List.map_cons, List.prod_cons] at h1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, h1,
      raisingOperator_word]
    rw [raiseWord]
    split_ifs <;> rfl
  have h2 := LinearMap.congr_fun h a
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply] at h2
  rw [h2]
  split_ifs <;> rfl

/-- The two rules determine the raising operator. -/
theorem eq_raisingOperator {e : FreeAlgebra k I →ₗ[k] FreeAlgebra k I} (h1 : e 1 = 0)
    (h : ∀ j a, e (ι k j * a) = (if i = j then cartanOperator A μ i a else 0) + ι k j * e a) :
    e = raisingOperator A μ i := by
  refine linearMap_ext fun w => ?_
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, h1, raisingOperator_one]
  | cons j w ih => rw [List.map_cons, List.prod_cons, h, raisingOperator_ι_mul, ih]

/-- The relation `[h i, e j] = A i j e j`. -/
theorem cartanOperator_raisingOperator (j : I) (a : FreeAlgebra k I) :
    cartanOperator A μ i (raisingOperator A μ j a) =
      raisingOperator A μ j (cartanOperator A μ i a) + A i j • raisingOperator A μ j a := by
  have h : cartanOperator A μ i ∘ₗ raisingOperator A μ j =
      raisingOperator A μ j ∘ₗ cartanOperator A μ i + A i j • raisingOperator A μ j := by
    refine linearMap_ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    induction w with
    | nil =>
      rw [List.map_nil, List.prod_nil, raisingOperator_one, cartanOperator_one, map_smul,
        raisingOperator_one, map_zero, smul_zero, smul_zero, add_zero]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, raisingOperator_ι_mul, map_add, cartanOperator_ι_mul, ih,
        cartanOperator_ι_mul, map_sub, map_smul, raisingOperator_ι_mul, raisingOperator_ι_mul]
      by_cases hjl : j = l
      · subst hjl
        simp only [if_true, cartanOperator_word, map_smul, mul_smul_comm, mul_add]
        module
      · simp only [if_neg hjl, mul_smul_comm, mul_add, map_zero]
        module
  exact LinearMap.congr_fun h a

/-- In rank one the raising operator is that of the Verma module of `𝔰𝔩₂` of highest weight `μ`:
`e x ^ n = n (μ - n + 1) x ^ (n - 1)`. -/
theorem raisingOperator_pow (h : A i i = 2) (n : ℕ) :
    raisingOperator A μ i (ι k i ^ (n + 1)) =
      (((n : k) + 1) * (μ i - n)) • ι k i ^ n := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, ← mul_one (ι k i), raisingOperator_ι_mul, raisingOperator_one, if_pos rfl,
      cartanOperator_one]
    simp
  | succ n ih =>
    have hw := cartanOperator_word A μ i (List.replicate (n + 1) i)
    rw [List.map_replicate, List.map_replicate, List.prod_replicate, List.sum_replicate, h] at hw
    rw [pow_succ' _ (n + 1), raisingOperator_ι_mul, ih, if_pos rfl, hw, mul_smul_comm, ← pow_succ',
      ← add_smul]
    congr 1
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    ring

section Serre

variable {A i} {j : I} (h : A i i = 2)
include h

omit [DecidableEq I] in
/-- The Serre elements `(ad x i) ^ n (x j)` have the weight `-n α i - α j`. -/
theorem cartanOperator_ad_mul (n : ℕ) (a : FreeAlgebra k I) :
    cartanOperator A μ i ((⁅ι k i, ·⁆)^[n] (ι k j) * a) =
      (⁅ι k i, ·⁆)^[n] (ι k j) * cartanOperator A μ i a -
        (2 * n + A i j) • ((⁅ι k i, ·⁆)^[n] (ι k j) * a) := by
  induction n generalizing a with
  | zero => simp [cartanOperator_ι_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Ring.lie_def, sub_mul, sub_mul, mul_assoc, mul_assoc,
      mul_assoc, mul_assoc, map_sub, cartanOperator_ι_mul, ih, ih, cartanOperator_ι_mul, h]
    simp only [mul_sub, mul_smul_comm]
    push_cast
    module

/-- The raising operator `e i` lowers the exponent of the Serre elements. -/
theorem raisingOperator_ad_mul (hij : i ≠ j) (n : ℕ) (a : FreeAlgebra k I) :
    raisingOperator A μ i ((⁅ι k i, ·⁆)^[n + 1] (ι k j) * a) =
      (⁅ι k i, ·⁆)^[n + 1] (ι k j) * raisingOperator A μ i a -
        ((n + 1) * (A i j + n)) • ((⁅ι k i, ·⁆)^[n] (ι k j) * a) := by
  induction n generalizing a with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Ring.lie_def, sub_mul,
      mul_assoc, map_sub, raisingOperator_ι_mul, if_neg hij, if_true, cartanOperator_ι_mul,
      Nat.cast_zero, one_mul, add_zero, mul_add]
    module
  | succ n ih =>
    rw [Function.iterate_succ_apply', Ring.lie_def, sub_mul, sub_mul, mul_assoc, mul_assoc,
      mul_assoc, mul_assoc, map_sub, raisingOperator_ι_mul, ih, ih, raisingOperator_ι_mul,
      if_pos rfl, cartanOperator_ad_mul μ h, Function.iterate_succ_apply' _ n]
    simp only [mul_sub, mul_smul_comm, mul_add, Ring.lie_def, sub_mul, mul_assoc]
    push_cast
    module

omit h in
/-- The other raising operators commute with the iterated commutators of length at least two. -/
theorem raisingOperator_ad_mul_of_ne {c : I} (hc : c ≠ i) (n : ℕ) (a : FreeAlgebra k I) :
    raisingOperator A μ c ((⁅ι k i, ·⁆)^[n + 1] (ι k j) * a) =
      (⁅ι k i, ·⁆)^[n + 1] (ι k j) * raisingOperator A μ c a +
        (if c = j ∧ n = 0 then A c i else 0) • (ι k i * a) := by
  induction n generalizing a with
  | zero =>
    simp only [zero_add, Function.iterate_one, Ring.lie_def, sub_mul, mul_assoc, map_sub,
      raisingOperator_ι_mul, if_neg hc, and_true]
    split_ifs
    · rw [cartanOperator_ι_mul]
      simp only [mul_add]
      module
    · simp only [zero_add, zero_smul, add_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Ring.lie_def, sub_mul, sub_mul, mul_assoc, mul_assoc,
      mul_assoc, mul_assoc, map_sub, raisingOperator_ι_mul, ih, ih, raisingOperator_ι_mul,
      if_neg hc, if_neg hc]
    simp only [mul_add, mul_smul_comm, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, zero_smul]
    module

/-- For a Cartan matrix the Serre elements `(ad x i) ^ (1 - A i j) (x j)`, `i ≠ j`, are highest
weight vectors of the free algebra: every raising operator sends them to `0`. -/
theorem raisingOperator_serre (hij : i ≠ j) {n : ℕ} (hn : A i j = -n) (hji : n = 0 → A j i = 0)
    (c : I) : raisingOperator A μ c ((⁅ι k i, ·⁆)^[n + 1] (ι k j)) = 0 := by
  rw [← mul_one ((⁅ι k i, ·⁆)^[n + 1] (ι k j))]
  by_cases hc : c = i
  · subst hc
    rw [raisingOperator_ad_mul μ h hij, raisingOperator_one, hn]
    simp
  · rw [raisingOperator_ad_mul_of_ne μ hc, raisingOperator_one, mul_zero, zero_add]
    split_ifs with h1
    · rw [h1.1, hji h1.2, zero_smul]
    · rw [zero_smul]

end Serre

end Published.KacMoody.FreeVermaSanity

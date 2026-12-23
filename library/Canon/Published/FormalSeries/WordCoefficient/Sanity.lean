import Canon.Published.FormalSeries.WordCoefficient
import Canon.GroupTheory.MagnusExpansion
import Canon.KashiwaraVergne.Ass
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Data.Set.Finite.List

/-!
# Tests for the coefficient of a word in a noncommutative formal power series

A word has coefficient one on itself and zero on the other words.  A series is determined by its
coefficients, over finitely many variables every family of scalars is one of coefficients, and the
coefficients of a product come from the ways of cutting a word in two.  Some coefficients of
Magnus expansions are computed.
-/

namespace Published.FormalSeries.Sanity

open GradedCompletion FreeAlgebra

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- The word `u`, as a formal power series. -/
noncomputable def word (R : Type*) [CommSemiring R] {X : Type*} (u : FreeMonoid X) :
    GradedCompletion (gradedPart R X) :=
  ofHomogeneous (gradedPart R X) u.length
    ⟨basisFreeMonoid R X u, basisFreeMonoid_mem_gradedPart u⟩

/-- A word occurs in itself with coefficient one, and no other word occurs in it. -/
theorem wordCoeff_word [DecidableEq (FreeMonoid X)] (u w : FreeMonoid X) :
    wordCoeff R w (word R u) = if w = u then 1 else 0 := by
  rw [wordCoeff, LinearMap.comp_apply, word, component_ofHomogeneous]
  by_cases h : w = u
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with hl
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        if_neg (Ne.symm h)]
    · exact map_zero _

/-- The series `1` is the empty word. -/
theorem wordCoeff_one [DecidableEq (FreeMonoid X)] (w : FreeMonoid X) :
    wordCoeff R w (1 : GradedCompletion (gradedPart R X)) = if w = 1 then 1 else 0 := by
  have h : (1 : GradedCompletion (gradedPart R X)) = word R 1 := by
    refine GradedCompletion.ext fun d => ?_
    rw [word, component_ofHomogeneous, component_one]
    simp [basisFreeMonoid_apply]
  rw [h, wordCoeff_word]

/-- In the term of degree `d` the words of length `d` have the coefficients of the series, and
the other words do not occur. -/
theorem repr_component (S : GradedCompletion (gradedPart R X)) (d : ℕ) (w : FreeMonoid X) :
    (basisFreeMonoid R X).repr (component (gradedPart R X) d S) w =
      if w.length = d then wordCoeff R w S else 0 := by
  split_ifs with h
  · subst h
    rfl
  · exact repr_eq_zero_of_mem_gradedPart (component_mem d S) h

/-- A series is determined by the coefficients of all words. -/
theorem eq_of_wordCoeff_eq {S T : GradedCompletion (gradedPart R X)}
    (h : ∀ w, wordCoeff R w S = wordCoeff R w T) : S = T := by
  refine GradedCompletion.ext fun d => (basisFreeMonoid R X).repr.injective ?_
  ext w
  rw [repr_component, repr_component, h]

/-- Over finitely many variables every family of scalars, indexed by the words, is the family of
coefficients of exactly one series. -/
theorem existsUnique_wordCoeff_eq [Finite X] (c : FreeMonoid X → R) :
    ∃! S : GradedCompletion (gradedPart R X), ∀ w, wordCoeff R w S = c w := by
  classical
  have hfin (d : ℕ) : {w : FreeMonoid X | w.length = d}.Finite := List.finite_length_eq X d
  let t (d : ℕ) : gradedPart R X d :=
    ⟨∑ w ∈ (hfin d).toFinset, c w • basisFreeMonoid R X w, Submodule.sum_mem _ fun w hw =>
      Submodule.smul_mem _ _ <| by
        have h : w.length = d := (hfin d).mem_toFinset.mp hw
        exact h ▸ basisFreeMonoid_mem_gradedPart w⟩
  have ht (w : FreeMonoid X) : wordCoeff R w (GradedCompletion.mk _ t) = c w := by
    rw [wordCoeff, LinearMap.comp_apply, component_mk, Module.Basis.coord_apply, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single w]
    · simp
    · intro u _ hu
      simp [hu]
    · intro hw
      exact absurd ((hfin _).mem_toFinset.mpr rfl) hw
  exact ⟨_, ht, fun S hS => eq_of_wordCoeff_eq fun w => (hS w).trans (ht w).symm⟩

/-- The coefficient of a word in a product: the sum, over the ways of cutting the word in two, of
the products of the coefficients of the two pieces. -/
theorem wordCoeff_mul (S T : GradedCompletion (gradedPart R X)) (w : FreeMonoid X) :
    wordCoeff R w (S * T) = ∑ i ∈ Finset.range (w.length + 1),
      wordCoeff R (FreeMonoid.ofList (w.toList.take i)) S *
        wordCoeff R (FreeMonoid.ofList (w.toList.drop i)) T := by
  rw [wordCoeff, LinearMap.comp_apply, component_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hw : w.toList.length = w.length := rfl
  rw [Module.Basis.coord_apply, repr_mul_of_mem_gradedPart (component_mem i S), repr_component,
    repr_component, if_pos, if_pos]
  · change (w.toList.drop i).length = _
    rw [List.length_drop, hw]
  · change (w.toList.take i).length = _
    rw [List.length_take, hw, min_eq_left hi']

/-- Over a field this is the coefficient `KV.Ass.coeff` of the completed free associative
algebra. -/
theorem wordCoeff_eq_coeff {K : Type*} [Field K] (w : FreeMonoid X) :
    wordCoeff K w = KV.Ass.coeff w.toList :=
  rfl

/-- The coefficients of the Magnus expansion `1 + X_x` of a generator `x`. -/
theorem wordCoeff_magnus_of [DecidableEq (FreeMonoid X)] (x : X) (w : FreeMonoid X) :
    wordCoeff ℤ w (FreeGroup.magnus ℤ X (FreeGroup.of x)) =
      (if w = 1 then 1 else 0) + if w = FreeMonoid.of x then 1 else 0 := by
  have h : (FreeGroup.magnus ℤ X (FreeGroup.of x) : GradedCompletion (gradedPart ℤ X)) =
      1 + word ℤ (FreeMonoid.of x) := by
    refine GradedCompletion.ext fun d => ?_
    rw [FreeGroup.magnus, FreeGroup.lift_apply_of, map_add, component_one, word,
      component_ofHomogeneous]
    simp [onePlus, PowerSeries.coeff_one, PowerSeries.coeff_monomial, basisFreeMonoid_apply]
  rw [h, map_add, wordCoeff_one, wordCoeff_word]

/-- In the Magnus expansion `1 - X_x + X_x ^ 2 - ⋯` of the inverse of a generator `x` the power
`X_x ^ k` has the coefficient `(-1) ^ k`. -/
theorem wordCoeff_magnus_inv (x : X) (k : ℕ) :
    wordCoeff ℤ (FreeMonoid.of x ^ k) (FreeGroup.magnus ℤ X (FreeGroup.of x)⁻¹) = (-1) ^ k := by
  have hl : (FreeMonoid.of x ^ k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, FreeMonoid.length_mul, ih, FreeMonoid.length_of]
  have h : component (gradedPart ℤ X) (FreeMonoid.of x ^ k).length
      (FreeGroup.magnus ℤ X (FreeGroup.of x)⁻¹) =
        (-1 : ℤ) ^ k • basisFreeMonoid ℤ X (FreeMonoid.of x ^ k) := by
    rw [hl, map_inv, FreeGroup.magnus, FreeGroup.lift_apply_of, basisFreeMonoid_apply, map_pow,
      FreeMonoid.lift_eval_of]
    change PowerSeries.coeff k (PowerSeries.mk fun d => (-ι ℤ x) ^ d) = _
    rw [PowerSeries.coeff_mk, neg_pow]
    simp
  rw [wordCoeff, LinearMap.comp_apply, h, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end Published.FormalSeries.Sanity

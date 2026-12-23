import Canon.Lemmas.Links2.CharacterValuation.Laurent
import Canon.Lemmas.Links2.CharacterValuation.Order
import Canon.Published2.CharacterValuation.Order
import Canon.Published2.HughesFree.Sanity

/-!
# Tests for the order with respect to a real character

The order is unique and additive, and for elements of the group ring it is the smallest value on the
support. The field of Laurent series is an example.
-/

namespace Published2.CharacterValuationTests

open Published2.CharacterValuation Published2.HughesFree

section General

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

/-- The order of an element is unique. -/
theorem hasOrder_unique (hf : IsStronglyHughesFree f) {y : D} {s t : ℝ} (h : HasOrder f φ y s)
    (h' : HasOrder f φ y t) : s = t :=
  h.unique hf h'

/-- The order of a product is the sum of the orders. -/
theorem hasOrder_mul {x y : D} {s t : ℝ} (hx : HasOrder f φ x s) (hy : HasOrder f φ y t) :
    HasOrder f φ (x * y) (s + t) :=
  hx.mul hy

/-- The order of an element of the group ring is the smallest value of `φ` on its support. -/
theorem hasOrder_map (hf : IsStronglyHughesFree f) {x : MonoidAlgebra K G} {g : G}
    (hg : x.coeff g ≠ 0) (h : ∀ g', x.coeff g' ≠ 0 → φ g ≤ φ g') :
    HasOrder f φ (f x) (φ g).toAdd := by
  classical
  let a : MonoidAlgebra K G := ∑ i ∈ x.coeff.support with φ i = φ g, .single (i * g⁻¹) (x.coeff i)
  have ha : a ≠ 0 := fun e => hg <| by
    have := congrArg (fun y => y.coeff 1) e
    simp only [a, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, mul_inv_eq_one, Finset.sum_ite_eq'] at this
    simpa using this
  refine ⟨f a, ?_, fun e => ha (Sanity.injective hf (e.trans (map_zero f).symm)), g, rfl, ?_⟩
  · rw [map_sum]
    refine sum_mem fun i hi => Sanity.single_mem _ ?_ _
    rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.1 hi).2, mul_inv_cancel]
  · have e : x - a * .single g 1 =
        ∑ i ∈ x.coeff.support with ¬ φ i = φ g, .single i (x.coeff i) := by
      rw [Finset.sum_mul, sub_eq_iff_eq_add']
      simp only [MonoidAlgebra.single_mul_single, inv_mul_cancel_right, mul_one]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact x.sum_coeff_single.symm
    rw [← map_mul, ← map_sub, e, map_sum]
    refine sum_mem fun i hi => AddSubgroup.subset_closure
      ⟨f (.single 1 (x.coeff i)), Sanity.single_mem _ (one_mem _) _, i, ?_, ?_⟩
    · obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
      exact (h i (Finsupp.mem_support_iff.1 hi)).lt_of_ne (Ne.symm hi')
    · rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]

end General

/-- The Laurent polynomial `1 + t` has the order `0`. -/
theorem hasOrder_one_add : HasOrder laurent (Int.castAddHom ℝ).toMultiplicative
    (1 + laurent (.single (.ofAdd 1) 1)) 0 := by
  have e : laurent (.single 1 1) = 1 := map_one _
  refine ⟨1, one_mem _, one_ne_zero, 1, map_one _, ?_⟩
  rw [e, one_mul, add_sub_cancel_left]
  refine AddSubgroup.subset_closure ⟨1, one_mem _, .ofAdd 1, ?_, (one_mul _).symm⟩
  change (0 : ℝ) < ((1 : ℤ) : ℝ)
  norm_num

/-- The Laurent polynomial `1 + t` does not have the order `1`. -/
theorem not_hasOrder_one_add : ¬ HasOrder laurent (Int.castAddHom ℝ).toMultiplicative
    (1 + laurent (.single (.ofAdd 1) 1)) 1 :=
  fun h => one_ne_zero (h.unique isStronglyHughesFree_laurent hasOrder_one_add)

/-- Zero has no order. -/
theorem not_hasOrder_zero : ¬ HasOrder laurent (Int.castAddHom ℝ).toMultiplicative 0 0 :=
  fun h => h.ne_zero isStronglyHughesFree_laurent rfl

end Published2.CharacterValuationTests

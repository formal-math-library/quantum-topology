/-
Values and properties of the Chern classes given by Chern roots.
-/
import Canon.Published3.AlgebraicTopology.ChernRoots
import Canon.AlgebraicTopology.CharacteristicClass.FormalSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Chern classes from Chern roots: values and properties

The Chern classes are the elementary symmetric functions of the roots, the total class is
multiplicative, and it lies in the ring of formal sums.  The Segre class is its inverse.  The
classes of a difference `E - F` are those of the quotient when `F` is a subbundle of `E`; for the
tautological line on a projective space they are the powers of the hyperplane class.
-/

namespace Published3.ChernRootsSanity

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Value. The `m`-th Chern class is the `m`-th elementary symmetric function of the roots. -/
theorem coeff_chernSeries (s : Multiset R) (m : ℕ) : coeff m (chernSeries s) = s.esymm m := by
  induction s using Multiset.induction generalizing m with
  | empty =>
    cases m with
    | zero => simp [chernSeries, Multiset.esymm]
    | succ m =>
      rw [chernSeries, Multiset.map_zero, Multiset.prod_zero, coeff_one, if_neg m.succ_ne_zero,
        Multiset.esymm, Multiset.powersetCard_zero_right, Multiset.map_zero, Multiset.sum_zero]
  | cons x s h =>
    have h1 : chernSeries (x ::ₘ s) = chernSeries s + C x * (chernSeries s * X) := by
      rw [chernSeries, Multiset.map_cons, Multiset.prod_cons, ← chernSeries]
      ring
    cases m with
    | zero => simpa [h1, Multiset.esymm] using h 0
    | succ m =>
      rw [h1, map_add, coeff_C_mul, coeff_succ_mul_X, h, h, Multiset.esymm, Multiset.esymm,
        Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, ← Multiset.sum_map_mul_left]
      simp

/-- Property. The total Chern class of a Whitney sum is the product. -/
theorem chernSeries_add (s t : Multiset R) :
    chernSeries (s + t) = chernSeries s * chernSeries t := by
  simp [chernSeries]

/-- Link. The total Chern class is a formal sum of classes of the degrees `0`, `1`, `2`, … if the
roots have degree one. -/
theorem chernSeries_mem_formalSums {A : Type*} [CommRing A] [Algebra A R] (𝒜 : ℕ → Submodule A R)
    [SetLike.GradedMonoid 𝒜] {s : Multiset R} (hs : ∀ x ∈ s, x ∈ 𝒜 1) :
    chernSeries s ∈ GradedAlgebra.formalSums 𝒜 := by
  refine Subalgebra.multiset_prod_mem _ fun f hf => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hf
  refine add_mem (one_mem _) fun n => ?_
  rw [coeff_C_mul, coeff_X]
  split_ifs with h
  · rw [mul_one, h]
    exact hs x hx
  · rw [mul_zero]
    exact zero_mem _

/-- Property. The Segre class is the inverse of the Chern class. -/
theorem chernSeries_mul_segreSeries (s : Multiset R) : chernSeries s * segreSeries s = 1 :=
  mul_invOfUnit _ 1 (by simpa [Multiset.esymm] using coeff_chernSeries s 0)

/-- Value. The Segre classes of a line bundle are the powers of minus its Chern class. -/
theorem coeff_segreSeries_singleton (x : R) (m : ℕ) : coeff m (segreSeries {x}) = (-x) ^ m := by
  have h : chernSeries {x} * (mk fun m => (-x) ^ m) = 1 := by
    ext m
    rw [chernSeries, Multiset.map_singleton, Multiset.prod_singleton, add_mul, one_mul, mul_assoc,
      map_add, coeff_C_mul]
    cases m with
    | zero => simp
    | succ m =>
      rw [mul_comm X, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one, if_neg m.succ_ne_zero]
      ring
  rw [← coeff_mk m fun m => (-x) ^ m]
  exact congrArg _ (left_inv_eq_right_inv ((mul_comm _ _).trans (chernSeries_mul_segreSeries _)) h)

/-- Property. If `F` is a subbundle of `E`, the classes of `E - F` are those of the quotient. -/
theorem chernClassOfDifference_add (s t : Multiset R) (m : ℕ) :
    chernClassOfDifference (s + t) t m = s.esymm m := by
  rw [chernClassOfDifference, chernSeries_add, mul_assoc, chernSeries_mul_segreSeries, mul_one,
    coeff_chernSeries]

/-- Value. For a trivial bundle `E` and the tautological line bundle `F`, with the Chern class `-h`,
the classes of `E - F` are the powers of the hyperplane class `h`. -/
theorem chernClassOfDifference_line (n m : ℕ) (h : R) :
    chernClassOfDifference (Multiset.replicate n 0) {-h} m = h ^ m := by
  simp [chernClassOfDifference, chernSeries, coeff_segreSeries_singleton]

end Published3.ChernRootsSanity

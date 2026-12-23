/-
Tests of the natural representation of a Frobenius kernel of the general linear group.
-/
import Canon.Published3.AlgebraicGroup.NaturalComodule
import Mathlib.Data.Matrix.Basic

/-!
# The natural representation of a Frobenius kernel, tested

* A point of the group scheme acts on the column vectors by its matrix.
* The representation is faithful: its matrix elements generate the coordinate algebra.
* For `r = 0`, where the group scheme is trivial, every vector is invariant.
-/

namespace Published3.NaturalComoduleSanity

open GLFrobeniusKernel TensorProduct

/-- A point acts by the product of its matrix with a column vector. -/
theorem lTensor_coact (k : Type*) [CommRing k] (n : Type*) [DecidableEq n] [Fintype n] (p r : ℕ)
    [CharP k p] [Fact p.Prime] (T : Type*) [CommRing T] [Algebra k T]
    (f : GLFrobeniusKernel k n p r →ₐ[k] T) (v : n → k) :
    f.toLinearMap.lTensor (n → k) ((naturalComodule k n p r).coact v) =
      ∑ i, Pi.single i 1 ⊗ₜ ((entry k n p r).map f).mulVec (fun j => algebraMap k T (v j)) i := by
  simp only [naturalComodule, Fintype.linearCombination_apply, Finset.smul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec, dotProduct, tmul_sum, mul_comm, ← Algebra.smul_def]

/-- The matrix elements generate the coordinate algebra. -/
theorem adjoin_matrixElement (k : Type*) [CommRing k] (n : Type*) [DecidableEq n] [Fintype n]
    (p r : ℕ) [CharP k p] [Fact p.Prime] :
    Algebra.adjoin k {x | ∃ f v, (naturalComodule k n p r).matrixElement f v = x} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
  induction q using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ a
  | add q q' h h' => exact add_mem h h'
  | mul_X q a h =>
    rw [map_mul]
    refine mul_mem h (Algebra.subset_adjoin ⟨LinearMap.proj a.1, Pi.single a.2 1, ?_⟩)
    refine Eq.trans ?_ (show entry k n p r a.1 a.2 = _ from rfl)
    simp [naturalComodule, RightComodule.matrixElement, Pi.single_apply]

/-- The trivial group scheme fixes every vector. -/
theorem coact_zero (k : Type*) [CommRing k] (n : Type*) [DecidableEq n] [Fintype n] (p : ℕ)
    [CharP k p] [Fact p.Prime] (v : n → k) : (naturalComodule k n p 0).coact v = v ⊗ₜ 1 := by
  have h : entry k n p 0 = 1 := by
    refine Eq.trans (Matrix.ext fun i j => ?_) entry_map
    exact ((congrArg (entry k n p 0 i j ^ ·) (pow_zero p)).trans (pow_one _)).symm
  refine LinearMap.congr_fun (g := (TensorProduct.mk k (n → k) _).flip 1)
    (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_) v
  simp [naturalComodule, h, Matrix.one_apply, tmul_ite]

end Published3.NaturalComoduleSanity

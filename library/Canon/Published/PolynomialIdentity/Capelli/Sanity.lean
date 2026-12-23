import Canon.Published.PolynomialIdentity.Capelli
import Canon.RingTheory.PolynomialIdentity.Basic
import Mathlib.Algebra.FreeMonoid.Count
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the Capelli polynomials

The polynomials of order at most two are written out, every Capelli polynomial is multilinear, and
its values on any algebra are those of the alternating map. With `1` for every `y` the map of order
two is the commutator. On matrices, with matrix units for the `y`, the value is a determinant times a
matrix unit. A Capelli polynomial of order greater than the dimension of an algebra is an identity of
that algebra, and the Capelli polynomial of order `n` is an identity of the `k × k` matrices over a
field exactly when `k ^ 2 < n`.
-/

namespace Published.PolynomialIdentity

namespace CapelliSanity

open Equiv FreeAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The value of the alternating map, written as a signed sum of products. -/
theorem capelliMap_apply {n : ℕ} (y : Fin (n + 1) → A) (x : Fin n → A) :
    capelliMap R y x = ∑ σ : Perm (Fin n),
      Perm.sign σ • (y 0 * (List.ofFn fun i => x (σ i) * y i.succ).prod) := by
  simp [capelliMap, MultilinearMap.alternatization_apply]

/-- The values of the Capelli polynomial on an algebra are those of the alternating map. -/
theorem lift_capelli {n : ℕ} (y : Fin (n + 1) → A) (x : Fin n → A) :
    FreeAlgebra.lift ℤ (Sum.elim x y) (capelli n) = capelliMap R y x := by
  simp [capelli, capelliMap_apply, map_list_prod, List.map_ofFn, Function.comp_def, Units.smul_def]

/-- The Capelli polynomial of order zero is `y₀`. -/
theorem capelli_zero : capelli 0 = ι ℤ (Sum.inr 0) := by
  simp [capelli, capelliMap_apply]

/-- The Capelli polynomial of order one is `y₀ * x₀ * y₁`. -/
theorem capelli_one :
    capelli 1 = ι ℤ (Sum.inr 0) * ι ℤ (Sum.inl 0) * ι ℤ (Sum.inr 1) := by
  simp [capelli, capelliMap_apply, mul_assoc]

/-- The values of order two are `y₀ * x₀ * y₁ * x₁ * y₂ - y₀ * x₁ * y₁ * x₀ * y₂`. -/
theorem capelliMap_two (y : Fin 3 → A) (x : Fin 2 → A) :
    capelliMap R y x = y 0 * x 0 * y 1 * x 1 * y 2 - y 0 * x 1 * y 1 * x 0 * y 2 := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [capelliMap_apply, h, Finset.sum_pair (by decide), Perm.sign_one,
    Perm.sign_swap (by decide), sub_eq_add_neg]
  simp [mul_assoc, Units.smul_def]

/-- For `y₀ = y₁ = y₂ = 1` the map of order two is the commutator. -/
theorem capelliMap_one_two (a b : A) :
    capelliMap R (1 : Fin 3 → A) ![a, b] = a * b - b * a := by
  simp [capelliMap_two]

/-- Each variable occurs once in the word `y₀ * x_{σ 0} * y₁ * ⋯ * x_{σ (n - 1)} * yₙ`. -/
theorem count_word {n : ℕ} (σ : Perm (Fin n)) (v : Fin n ⊕ Fin (n + 1)) :
    FreeMonoid.count v (FreeMonoid.of (Sum.inr 0) * (List.ofFn fun i =>
      FreeMonoid.of (Sum.inl (σ i)) * FreeMonoid.of (Sum.inr i.succ)).prod) =
      Multiplicative.ofAdd 1 := by
  rw [map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn]
  obtain j | j := v
  · simp [FreeMonoid.count_of, Pi.mulSingle_apply, ← Equiv.eq_symm_apply]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [FreeMonoid.count_of]
    · simp [FreeMonoid.count_of, Pi.mulSingle_apply, (Fin.succ_ne_zero j).symm]

/-- Every Capelli polynomial is multilinear: each variable occurs once in each of its monomials. -/
theorem isMultilinear_capelli (n : ℕ) : IsMultilinear (capelli n) := by
  intro v w hw
  have h : equivMonoidAlgebraFreeMonoid (capelli n) = ∑ σ : Perm (Fin n), Perm.sign σ •
      MonoidAlgebra.of ℤ (FreeMonoid (Fin n ⊕ Fin (n + 1))) (FreeMonoid.of (Sum.inr 0) *
        (List.ofFn fun i =>
          FreeMonoid.of (Sum.inl (σ i)) * FreeMonoid.of (Sum.inr i.succ)).prod) := by
    simp only [capelli, capelliMap_apply, map_sum, map_mul, map_list_prod, List.map_ofFn,
      Units.smul_def, map_zsmul]
    simp [equivMonoidAlgebraFreeMonoid, Function.comp_def]
  rw [h, Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain rfl : FreeMonoid.of (Sum.inr 0) * (List.ofFn fun i =>
      FreeMonoid.of (Sum.inl (σ i)) * FreeMonoid.of (Sum.inr i.succ)).prod = w := by
    by_contra hne
    simp [Units.smul_def, hne] at hσ
  exact Multiplicative.ofAdd.injective (count_word σ v)

section Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A product of matrices with matrix units between them is a product of entries times a matrix
unit. -/
theorem single_mul_prod_ofFn : ∀ {n : ℕ} (l r : Fin (n + 1) → m) (x : Fin n → Matrix m m R),
    Matrix.single (l 0) (r 0) (1 : R) *
        (List.ofFn fun i => x i * Matrix.single (l i.succ) (r i.succ) (1 : R)).prod =
      (∏ i, x i (r i.castSucc) (l i.succ)) • Matrix.single (l 0) (r (Fin.last n)) (1 : R)
  | 0, l, r, x => by simp
  | n + 1, l, r, x => by
    have h := single_mul_prod_ofFn (fun i => l i.succ) (fun i => r i.succ) fun i => x i.succ
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, h, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      Matrix.single_mul_mul_single, Fin.prod_univ_succ]
    simp [Matrix.smul_single, mul_comm]

/-- On matrices over a commutative ring, with the matrix units at `(lᵢ, rᵢ)` for the `yᵢ`, the value
is the determinant of the entries of the `xᵢ` at `(rⱼ, lⱼ₊₁)` times a matrix unit. -/
theorem capelliMap_single {n : ℕ} (l r : Fin (n + 1) → m) (x : Fin n → Matrix m m R) :
    capelliMap R (fun i => Matrix.single (l i) (r i) (1 : R)) x =
      (Matrix.of fun i j : Fin n => x i (r j.castSucc) (l j.succ)).det •
        Matrix.single (l 0) (r (Fin.last n)) (1 : R) := by
  rw [capelliMap_apply, Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_assoc]
  exact congrArg _ (single_mul_prod_ofFn l r fun i => x (σ i))

end Matrix

/-- The Capelli polynomial of order `n` is an identity of every algebra of dimension less than `n`
over a field. -/
theorem isPolynomialIdentity_capelli {K : Type*} [Field K] [Algebra K A] [Module.Finite K A] {n : ℕ}
    (h : Module.finrank K A < n) : IsPolynomialIdentity A (capelli n) := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨Set.range_nonempty _, ?_⟩
  rintro _ ⟨r, rfl⟩
  have hr : r = Sum.elim (fun i => r (Sum.inl i)) (fun i => r (Sum.inr i)) := by
    ext (i | i) <;> rfl
  have hd : ¬ LinearIndependent K fun i => r (Sum.inl i) := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact absurd this (not_le.2 h)
  rw [hr]
  exact (lift_capelli (R := K) _ _).trans (AlternatingMap.map_linearDependent _ _ hd)

/-- The Capelli polynomial of order `n` is an identity of the `k × k` matrices over a field, for
positive `k`, exactly when `n` is greater than `k ^ 2`. -/
theorem isPolynomialIdentity_capelli_matrix_iff (K : Type*) [Field K] (k n : ℕ) [NeZero k] :
    IsPolynomialIdentity (Matrix (Fin k) (Fin k) K) (capelli n) ↔ k ^ 2 < n := by
  refine ⟨fun h => ?_, fun h => isPolynomialIdentity_capelli (K := K) ?_⟩
  · by_contra hn
    obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin k × Fin k) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simpa [← sq] using not_lt.1 hn
    set l : Fin (n + 1) → Fin k := Fin.cons 0 fun i => (e i).2
    set r : Fin (n + 1) → Fin k := Fin.snoc (fun i => (e i).1) 0
    set x : Fin n → Matrix (Fin k) (Fin k) K := fun i => Matrix.single (e i).1 (e i).2 1
    have h0 : capelliMap K (fun i => Matrix.single (l i) (r i) (1 : K)) x = 0 := by
      rw [← lift_capelli]
      exact h.subset ⟨_, rfl⟩
    have h1 : (Matrix.of fun i j : Fin n => x i (r j.castSucc) (l j.succ)) = 1 := by
      ext i j
      simp [x, l, r, Matrix.single_apply, Matrix.one_apply, ← Prod.ext_iff]
    rw [capelliMap_single, h1, Matrix.det_one, one_smul] at h0
    simpa using congrFun (congrFun h0 (l 0)) (r (Fin.last n))
  · simpa [Module.finrank_matrix, ← sq] using h

end CapelliSanity

end Published.PolynomialIdentity

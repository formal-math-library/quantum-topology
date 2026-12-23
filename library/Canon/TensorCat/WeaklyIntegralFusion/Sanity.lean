/-
Tests for `TensorCat.IsWeaklyIntegralFusion`.
-/
import Canon.TensorCat.WeaklyIntegralFusion
import Canon.TensorCat.Integral
import Canon.CategoryTheory.Monoidal.Fusion.TensorFunctor
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.Grothendieck.WeaklyIntegral
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for weakly integral fusion categories

* The link with `TensorCat.IsWeaklyIntegral`, which carries the fusion hypothesis inside, and
  with `MonoidalCategory.frobeniusPerronDimCat`, which reads the dimensions off the matrices of
  multiplicities: on fusion categories the readings agree.
* Examples: vector spaces (dimension `1`); the Tambara–Yamagami categories of a finite abelian
  group `A` (dimension `2 |A|`), among them the Ising categories, of dimension `4`, in which a
  simple object has the irrational dimension `√2`.
* A fusion category that fails: a Fibonacci category, of dimension `(5 + √5) / 2`.
* Properties: the integer is a positive natural number; a fusion category in which every
  object has an integer as dimension is weakly integral; in a weakly integral fusion category
  the dimension of a simple object is the square root of a natural number; the property
  passes along tensor equivalences.
-/

namespace TensorCat.IsWeaklyIntegralFusion.Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat.FrobeniusPerron

universe w v u v' u'

/-! ### The link with the predicate on linear monoidal categories -/

section Link

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- A linear monoidal category is weakly integral in the sense of `TensorCat.IsWeaklyIntegral`
exactly when it is a fusion category that is weakly integral in the present sense. -/
theorem isWeaklyIntegral_iff_exists_isFusion :
    IsWeaklyIntegral k C ↔ ∃ _ : IsFusion k C, IsWeaklyIntegralFusion k C :=
  Iff.rfl

/-- For a fusion category the two predicates agree. -/
theorem isWeaklyIntegralFusion_iff_isWeaklyIntegral [IsFusion k C] :
    IsWeaklyIntegralFusion k C ↔ IsWeaklyIntegral k C :=
  ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

/-- For a fusion category the present predicate says that
`MonoidalCategory.frobeniusPerronDimCat` is an integer: the dimension of the category computed
from the largest eigenvalues of the matrices of multiplicities, which is defined for all linear
monoidal categories. -/
theorem isWeaklyIntegralFusion_iff_exists_frobeniusPerronDimCat_eq [IsFusion k C] :
    IsWeaklyIntegralFusion k C ↔ ∃ n : ℤ, MonoidalCategory.frobeniusPerronDimCat k C = n := by
  unfold IsWeaklyIntegralFusion
  rw [frobeniusPerronDimCat_eq_FPdimCat k]

end Link

/-! ### Properties -/

section Properties

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of a weakly integral fusion category is a natural number,
and it is at least `1`: the unit object contributes `1` to the sum of squares. -/
theorem exists_nat_of_isWeaklyIntegralFusion (h : IsWeaklyIntegralFusion k C) :
    ∃ n : ℕ, 1 ≤ n ∧ FPdimCat k C = n := by
  obtain ⟨n, hn⟩ := h
  have h0 : (1 : ℝ) ≤ n := hn ▸ one_le_FPdimCat_of_isFusion k C
  have h1 : 1 ≤ n := by exact_mod_cast h0
  refine ⟨n.toNat, by omega, ?_⟩
  rw [hn]
  exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm

/-- A fusion category whose dimension is a natural number is weakly integral. -/
theorem isWeaklyIntegralFusion_of_natCast (n : ℕ) (h : FPdimCat k C = n) :
    IsWeaklyIntegralFusion k C :=
  ⟨n, by rw [h]; simp⟩

/-- A fusion category in which the Frobenius–Perron dimension of every object is an integer is
weakly integral: a finite sum of squares of integers is an integer. -/
theorem isWeaklyIntegralFusion_of_forall_exists_int (h : ∀ X : C, ∃ n : ℤ, FPdim X = n) :
    IsWeaklyIntegralFusion k C :=
  GrothendieckRing.exists_int_finsum_simpleClass_sq k h

/-- In a weakly integral fusion category the Frobenius–Perron dimension of a simple object is
the square root of a natural number. -/
theorem exists_nat_FPdim_eq_sqrt (h : IsWeaklyIntegralFusion k C) (X : C) [Simple X] :
    ∃ n : ℕ, FPdim X = √n := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨n, hn⟩ := GrothendieckRing.exists_int_perronEigenvalue_mk_sq k N hN X
  have h0 : (0 : ℝ) ≤ n := hn ▸ sq_nonneg _
  have h1 : 0 ≤ n := by exact_mod_cast h0
  refine ⟨n.toNat, ?_⟩
  have h2 : ((n.toNat : ℕ) : ℝ) = FPdim X ^ 2 := by
    rw [show FPdim X ^ 2 = (n : ℝ) from hn]
    exact_mod_cast Int.toNat_of_nonneg h1
  rw [h2, Real.sqrt_sq (FPdim_nonneg X)]

/-- Weak integrality passes along tensor equivalences of fusion categories. -/
theorem isWeaklyIntegralFusion_of_isTensorEquivalent {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (e : IsTensorEquivalent k C D) (h : IsWeaklyIntegralFusion k C) :
    IsWeaklyIntegralFusion k D := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← FPdimCat_eq_of_isTensorEquivalent k e, hn]⟩

end Properties

/-! ### Examples -/

section Vec

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- Finite-dimensional vector spaces form a weakly integral fusion category, of
dimension `1`. -/
theorem isWeaklyIntegralFusion_fgModuleCat :
    @IsWeaklyIntegralFusion k _ _ (FGModuleCat.{w} k) _ _ _ _ fgModuleCat_isFusion :=
  ⟨1, by rw [FPdimCat_fgModuleCat]; simp⟩

end Vec

section TambaraYamagami

open TambaraYamagami

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type u} [CommGroup A] [Fintype A]
  [DecidableEq A]

/-- A Tambara–Yamagami category of the finite abelian group `A` is a weakly integral fusion
category: its dimension is `2 |A|`. -/
theorem isWeaklyIntegralFusion_TY (d : Datum k A) :
    @IsWeaklyIntegralFusion k _ _ (TY d).1 _ _ _ _ (isFusion d) :=
  ⟨2 * Fintype.card A, by rw [FPdimCat_TY]; simp⟩

/-- The Ising categories, the Tambara–Yamagami categories of the group of order two over the
complex numbers, are weakly integral fusion categories, and they exist. -/
theorem exists_isWeaklyIntegralFusion_ising :
    ∃ d : Datum ℂ (Multiplicative (ZMod 2)),
      @IsWeaklyIntegralFusion ℂ _ _ (TY d).1 _ _ _ _ (isFusion d) := by
  obtain ⟨d⟩ := nonempty_datum_of_isAlgClosed ℂ (Multiplicative (ZMod 2))
  exact ⟨d, isWeaklyIntegralFusion_TY d⟩

/-- In an Ising category the dimension of the non-invertible simple object is not an integer:
weak integrality does not make the dimensions of the objects integers. -/
theorem not_exists_int_FPdim_ising (d : Datum ℂ (Multiplicative (ZMod 2))) :
    ¬ ∃ n : ℤ, FPdim ((realization d).X none) = n :=
  not_exists_int_FPdim_X_none d (by
    rw [Fintype.card_multiplicative, ZMod.card]
    norm_num)

/-- The values in an Ising category: it is weakly integral of dimension `4`, while its
non-invertible simple object has dimension `√2`. -/
theorem isWeaklyIntegralFusion_ising_and_FPdim (d : Datum ℂ (Multiplicative (ZMod 2))) :
    @IsWeaklyIntegralFusion ℂ _ _ (TY d).1 _ _ _ _ (isFusion d) ∧
      @FPdimCat ℂ _ _ (TY d).1 _ _ _ _ (isFusion d) = 4 ∧
      FPdim ((realization d).X none) = √2 := by
  refine ⟨isWeaklyIntegralFusion_TY d, ?_, ?_⟩
  · rw [FPdimCat_TY, Fintype.card_multiplicative, ZMod.card]
    norm_num
  · rw [FPdim_X_none, Fintype.card_multiplicative, ZMod.card]
    norm_num

end TambaraYamagami

/-! ### A fusion category that is not weakly integral -/

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k] [IsAlgClosed k]

/-- A Fibonacci category, with simple objects `𝟙` and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is a fusion
category that is not weakly integral: its dimension is `(5 + √5) / 2`. -/
theorem not_isWeaklyIntegralFusion_fib (d : FSymbol.Fibonacci.Datum k) :
    ¬ @IsWeaklyIntegralFusion k _ _ (Fib d) _ _ _ _ (Fib.isFusion d) :=
  not_exists_int_FPdimCat_Fib d

/-- The complex Fibonacci category is not weakly integral. -/
theorem not_isWeaklyIntegralFusion_fib_complex :
    ¬ @IsWeaklyIntegralFusion ℂ _ _ (Fib complexDatum) _ _ _ _ (Fib.isFusion complexDatum) :=
  not_isWeaklyIntegralFusion_fib complexDatum

end Fibonacci

end TensorCat.IsWeaklyIntegralFusion.Sanity

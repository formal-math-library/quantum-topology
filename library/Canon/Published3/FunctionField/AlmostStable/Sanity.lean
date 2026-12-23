/-
Tests of almost stable subspaces.
-/
import Canon.Published3.FunctionField.AlmostStable
import Canon.Published3.FunctionField.AlmostStableCriteria
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Expand

/-!
# Almost stable subspaces, tested

A subspace `A` is almost stable when every `f A` lies in the sum of `A` with a space of finite
dimension.  The power series are almost stable under the Laurent series, but not stable.  The even
polynomials are not almost stable under the polynomials.
-/

namespace Published3.IsAlmostStableSanity

open Submodule

attribute [local instance 2000] HahnSeries.instAlgebra

/-- Tate's condition: the subspace `A` is almost stable exactly when each `f A` is contained in the
sum of `A` with a space of finite dimension. -/
theorem iff_exists_finiteDimensional {k R V : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] {A : Submodule k V} :
    IsAlmostStable R A ↔
      ∀ f : R, ∃ F : Submodule k V, FiniteDimensional k F ∧ ∀ a ∈ A, f • a ∈ A ⊔ F :=
  isAlmostStable_iff

/-- The power series with rational coefficients are almost stable under the Laurent series. -/
theorem powerSeries : IsAlmostStable (LaurentSeries ℚ)
    (HahnSeries.ofPowerSeriesAlg ℤ ℚ (A := ℚ)).toLinearMap.range :=
  isAlmostStable_powerSeries

/-- The even polynomials are not almost stable under the multiplications by polynomials. -/
theorem not_even : ¬ IsAlmostStable (Polynomial ℚ)
    (Polynomial.expand ℚ 2).toLinearMap.range := fun h => by
  obtain ⟨F, hF, h⟩ := isAlmostStable_iff.1 h Polynomial.X
  let L : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ :=
    LinearMap.id - (Polynomial.aeval (-Polynomial.X)).toLinearMap
  have hL (n : ℕ) : (Polynomial.X ^ (2 * n + 1) : Polynomial ℚ) ∈ F.map L := by
    obtain ⟨_, ⟨a, rfl⟩, c, hc, h'⟩ := mem_sup.1 (h _ ⟨Polynomial.X ^ n, rfl⟩)
    have h1 : L (Polynomial.expand ℚ 2 a) = 0 := by
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        Polynomial.expand_aeval, neg_sq]
      exact sub_self _
    have h2 : L c = (2 : ℚ) • Polynomial.X ^ (2 * n + 1) := by
      rw [← zero_add (L c), ← h1, ← map_add]
      refine (congrArg L h').trans ?_
      simp [L, two_smul, pow_succ', pow_mul]
    refine ⟨(2 : ℚ)⁻¹ • c, F.smul_mem _ hc, ?_⟩
    rw [map_smul, h2, inv_smul_smul₀ two_ne_zero]
  have h1 : LinearIndependent ℚ fun n : ℕ => (⟨_, hL n⟩ : F.map L) := by
    refine LinearIndependent.of_comp (F.map L).subtype ?_
    convert (Polynomial.basisMonomials ℚ).linearIndependent.comp (fun n : ℕ => 2 * n + 1)
      fun a b h => by simpa using h
    simp [Polynomial.X_pow_eq_monomial]
    rfl
  have := h1.finite_of_isNoetherian
  exact not_finite ℕ

end Published3.IsAlmostStableSanity

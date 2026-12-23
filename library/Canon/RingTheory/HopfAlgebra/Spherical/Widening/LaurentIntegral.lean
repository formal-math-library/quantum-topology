import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open Coalgebra HopfAlgebra

namespace HopfAlgebra.LaurentIntegral

/-- The Laurent polynomial Hopf algebra `ℚ[ℤ]`: the group algebra of the multiplicative copy of
`ℤ`, with `Δ [n] = [n] ⊗ [n]`, `ε [n] = 1`, `S [n] = [-n]`.

See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
abbrev Laurent : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The source's standing assumption fails at `ℚ[ℤ]`: it is not finite-dimensional over `ℚ`
(its basis of group elements is indexed by the infinite group `ℤ`).
See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
theorem laurent_not_finite : ¬ Module.Finite ℚ Laurent := by
  intro h
  have hfin : Finite (Multiplicative ℤ) :=
    Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) ℚ)
  have : Finite ℤ := Finite.of_equiv _ Multiplicative.toAdd
  exact not_finite ℤ

/-- The coefficient of the unit, `Σ cₙ [n] ↦ c₀`, as a functional on `ℚ[ℤ]`.

See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
noncomputable def unitCoeff : Module.Dual ℚ Laurent :=
  Finsupp.lapply (1 : Multiplicative ℤ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The declaration holds of the instance, not degenerately: the coefficient of the unit is a
left integral on `ℚ[ℤ]` (`x₍₁₎ λ(x₍₂₎) = λ(x) 1`: on `[n]` both sides are `[n]` if `n = 0` and `0`
otherwise), and it is not the zero functional.
See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
theorem unitCoeff_mem_leftIntegrals_ne_zero :
    unitCoeff ∈ leftIntegrals ℚ Laurent ∧ unitCoeff ≠ 0 := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
    | single g c =>
      rw [MonoidAlgebra.comul_single]
      by_cases hg : g = 1
      · subst hg
        simp [firstLegs, unitCoeff, MonoidAlgebra.coeff_single, MonoidAlgebra.one_def]
      · simp [firstLegs, unitCoeff, MonoidAlgebra.coeff_single, hg]
  · have h1 := LinearMap.congr_fun h (MonoidAlgebra.single 1 1)
    simp [unitCoeff, MonoidAlgebra.coeff_single] at h1

/-- The antipode of `ℚ[ℤ]` is bijective: it is an involution, `S [n] = [-n]`.

See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
theorem laurent_antipode_bijective :
    Function.Bijective (antipode ℚ : Laurent →ₗ[ℚ] Laurent) := by
  refine Function.Involutive.bijective fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g c => simp [MonoidAlgebra.antipode_single]

/-- The declaration is evaluated at the instance: the trace co-integral of `ℚ[ℤ]` is the zero
functional. This is degenerate: it is the junk value `0` that Mathlib's trace takes on an
infinite-dimensional space, and the source assigns the functional no value there.
See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
theorem traceCointegral_laurent_eq_zero :
    traceCointegral laurent_antipode_bijective = 0 := by
  have htr : LinearMap.trace ℚ Laurent = 0 := by
    rw [LinearMap.trace, dif_neg]
    rintro ⟨s, ⟨b⟩⟩
    exact laurent_not_finite (Module.Finite.of_basis b)
  ext a
  simp [traceCointegral, htr]

/-- The printed regime back: on `ℚ[G]`, `G` a finite group (a finite-dimensional Hopf algebra
with involutive, hence bijective, antipode), the trace co-integral takes the value `|G|` at `1`
(`tr γ⁻² = tr id`).
See more: barrett-westbury-pl-invariants, p. 26-27, prose (proof of proposition 6.10).
Catalogue: qt-def-integral-on-a-hopf-algebra-cointegral. -/
theorem traceCointegral_one_finite_group {G : Type} [Group G] [Fintype G]
    (hS : Function.Bijective (antipode ℚ : MonoidAlgebra ℚ G →ₗ[ℚ] MonoidAlgebra ℚ G)) :
    traceCointegral hS 1 = Fintype.card G := by
  have hinv (y : MonoidAlgebra ℚ G) : antipode ℚ (antipode ℚ y) = y := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g c => simp [MonoidAlgebra.antipode_single]
  have key (y : MonoidAlgebra ℚ G) :
      (LinearEquiv.ofBijective _ hS).symm ((LinearEquiv.ofBijective _ hS).symm y) = y := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
    exact (hinv y).symm
  have hop : LinearMap.llcomp ℚ _ _ _ ((LinearEquiv.ofBijective _ hS).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofBijective _ hS).symm.toLinearMap) ((LinearMap.mul ℚ _).flip 1) =
      LinearMap.id := LinearMap.ext fun y => by simp [key]
  simp only [traceCointegral, LinearMap.coe_comp, Function.comp_apply, hop, LinearMap.trace_id,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℚ)]

end HopfAlgebra.LaurentIntegral

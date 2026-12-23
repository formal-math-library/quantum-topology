import Canon.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Sqrt

noncomputable section

namespace KillingFormWidening

open PowerSeries

variable (k : Type*) [Field k]

theorem isTopologicalBasis_monomial :
    Module.IsTopologicalBasis (k := k)
      (fun n : ℕ => PowerSeriesModule.const (k := k) (Polynomial.X ^ n : Polynomial k)) :=
  ⟨Polynomial k, inferInstance, inferInstance, Polynomial.basisMonomials k, LinearEquiv.refl _ _,
    fun n => by simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]⟩

theorem isZeroConvergent_C_mul_X_pow (b : k) :
    PowerSeries.IsZeroConvergent k (fun n : ℕ => C b * (X : PowerSeries k) ^ n) := by
  intro N
  refine (Set.finite_lt_nat N).subset fun n hn => ?_
  by_contra h
  apply hn
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.2 (dvd_mul_of_dvd_right (pow_dvd_pow X (not_lt.1 h)) _)

def scaledTriple (c : k) (hc : c ≠ 0) :
    TopologicalDilatationTriple k (PowerSeriesModule k (Polynomial k)) ℕ where
  basis n := PowerSeriesModule.const (Polynomial.X ^ n)
  isTopologicalBasis := isTopologicalBasis_monomial k
  dil n := C (c ^ 2) * X ^ n
  dil_ne_zero n := by simp [hc, X_ne_zero]
  dil_zeroConvergent := isZeroConvergent_C_mul_X_pow k (c ^ 2)
  sqrtDil n := (C c * X ^ n : PowerSeries k)
  sqrtDil_sq n := by
    have h : (C c * X ^ n : PowerSeries k) ^ 2 = expand 2 two_ne_zero (C (c ^ 2) * X ^ n) := by
      simp only [map_mul, map_pow, expand_C, expand_X]
      ring
    exact h

def ratTriple : TopologicalDilatationTriple ℚ (PowerSeriesModule ℚ (Polynomial ℚ)) ℕ :=
  scaledTriple ℚ 2 two_ne_zero

theorem ratTriple_dil_three_and_mem :
    ratTriple.dil 3 = C 4 * X ^ 3 ∧
      ratTriple.sqrtDil 1 • SqrtHExtension.incl ℚ (ratTriple.basis 1) ∈
        ratTriple.sqrtDilatation := by
  refine ⟨?_, AdicCompletion.of _ _ ⟨_, Submodule.subset_span ⟨1, rfl⟩⟩,
    AdicCompletion.map_of _ _ _⟩
  change C ((2 : ℚ) ^ 2) * X ^ 3 = C 4 * X ^ 3
  norm_num

theorem not_exists_rat_sq_eq_two : ¬ ∃ q : ℚ, q * q = 2 := by
  rw [Rat.exists_mul_self, Rat.sqrt_ofNat]
  have h : Nat.sqrt 2 = 1 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  rw [h]
  norm_num

theorem not_exists_sqrt_C_two :
    ¬ ∃ s : SqrtPowerSeries ℚ, s ^ 2 = algebraMap (PowerSeries ℚ) (SqrtPowerSeries ℚ) (C 2) := by
  rintro ⟨s, hs⟩
  have h2 : algebraMap (PowerSeries ℚ) (SqrtPowerSeries ℚ) (C 2) = (C 2 : PowerSeries ℚ) :=
    expand_C 2 two_ne_zero 2
  have key : ∀ t : PowerSeries ℚ, t ^ 2 = C 2 → False := by
    intro t ht
    have h0 := congrArg constantCoeff ht
    rw [map_pow, constantCoeff_C, sq] at h0
    exact not_exists_rat_sq_eq_two ⟨_, h0⟩
  exact key s (hs.trans h2)

theorem not_forall_exists_sqrt :
    ¬ ∀ a : PowerSeries ℚ, a ≠ 0 →
      ∃ s : SqrtPowerSeries ℚ, s ^ 2 = algebraMap (PowerSeries ℚ) (SqrtPowerSeries ℚ) a :=
  fun h => not_exists_sqrt_C_two (h (C 2) (by simp))

theorem not_exists_triple_two :
    ¬ ∃ D : TopologicalDilatationTriple ℚ (PowerSeriesModule ℚ (Polynomial ℚ)) ℕ,
      D.basis = ratTriple.basis ∧ D.dil = fun n => C 2 * X ^ n := by
  rintro ⟨D, -, hD⟩
  have h := D.sqrtDil_sq 0
  simp only [hD, pow_zero, mul_one] at h
  exact not_exists_sqrt_C_two ⟨_, h⟩

theorem exists_triple_two_complex :
    ∃ D : TopologicalDilatationTriple ℂ (PowerSeriesModule ℂ (Polynomial ℂ)) ℕ,
      D.dil = fun n => C 2 * X ^ n := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) two_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  exact ⟨scaledTriple ℂ c hc0, by funext n; change C (c ^ 2) * X ^ n = _; rw [hc]⟩

theorem widening :
    Nonempty (TopologicalDilatationTriple ℚ (PowerSeriesModule ℚ (Polynomial ℚ)) ℕ) ∧
      ¬ ∀ a : PowerSeries ℚ, a ≠ 0 →
        ∃ s : SqrtPowerSeries ℚ, s ^ 2 = algebraMap (PowerSeries ℚ) (SqrtPowerSeries ℚ) a :=
  ⟨⟨ratTriple⟩, not_forall_exists_sqrt⟩

end KillingFormWidening

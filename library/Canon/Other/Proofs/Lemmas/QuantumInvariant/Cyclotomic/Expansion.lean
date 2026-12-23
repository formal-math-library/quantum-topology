import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Series
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Cyclotomic expansions

An element of the Habiro ring that interpolates the WRT invariants of a manifold gives their
cyclotomic expansion.
-/

open Polynomial Finset

namespace Canon

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {hM : IsIntegralHomologySphere M.carrier}
  {J : HabiroRing ℤ}

/-- The expansion at `q = 1` of a unified invariant is an Ohtsuki series. -/
theorem IsUnifiedWRTInvariant.exists_cyclotomicExpansion (hJ : M.IsUnifiedWRTInvariant hM J)
    (hs : M.IsOhtsukiSeries hM (PowerSeries.map (Int.castRingHom ℚ) (HabiroRing.taylorOne J))) :
    ∃ s : PowerSeries ℚ, M.IsOhtsukiSeries hM s ∧
      ∃ c c' : ℕ → LaurentPolynomial ℤ, c ≠ c' ∧ ∀ d ∈ ({c, c'} : Set (ℕ → LaurentPolynomial ℤ)),
        (∀ N k : ℕ, k < N → PowerSeries.coeff k s =
          PowerSeries.coeff k (PowerSeries.map (Int.castRingHom ℚ)
            (∑ n ∈ Finset.range N, LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ))
              (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
                IsUnit (1 + PowerSeries.X : PowerSeries ℤ)).unit (d n) *
              ((-1) ^ n * qPochhammer (1 + PowerSeries.X) n)))) ∧
        ∀ (r : ℕ), 0 < r → ∀ (ζ₄ : ℂˣ), IsPrimitiveRoot (ζ₄ : ℂ) (4 * r) →
          ∀ x : ℂ, M.IsWRTInvariant r ζ₄ x ↔
            x = ∑ n ∈ Finset.range r,
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (ζ₄ ^ 4) (d n) *
                ((-1) ^ n * qPochhammer ((ζ₄ : ℂ) ^ 4) n) := by
  obtain ⟨a, ha⟩ := HabiroRing.exists_eq_series J
  let δ : ℕ → ℤ[X] := fun i => if i = 0 then 1 - X else if i = 1 then -1 else 0
  have hsign : ∀ n : ℕ, ((-1 : LaurentPolynomial ℤ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  refine ⟨_, hs, fun n => (-1) ^ n * toLaurent (a n),
    fun n => (-1) ^ n * toLaurent (a n + δ n), fun h => ?_, ?_⟩
  · have h0 : a 0 = a 0 + (1 - X) := toLaurent_injective (by simpa [δ] using congrFun h 0)
    simpa using congrArg (Polynomial.eval 0) h0
  intro d hd
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℕ → ℤ[X], J = HabiroRing.series (fun i => HabiroRing.ofPolynomial (b i)) ∧
      d = fun n => (-1) ^ n * toLaurent (b n) := by
    rcases hd with rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨fun n => a n + δ n, ha.trans (HabiroRing.series_shift a).symm, rfl⟩
  refine ⟨fun N k hk => ?_, fun r hr ζ₄ h x => ?_⟩
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, hb, HabiroRing.coeff_taylorOne_series b hk]
    refine congrArg _ (congrArg _ (sum_congr rfl fun n _ => ?_))
    simp only [map_mul, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_toLaurent,
      IsUnit.unit_spec]
    rw [mul_mul_mul_comm, ← mul_pow]
    simp
  · rw [hJ r hr ζ₄ h x, hb, HabiroRing.eval_series]
    have hord : orderOf ((ζ₄ : ℂ) ^ 4) = r := (h.pow (by omega) rfl).eq_orderOf.symm
    rw [hord]
    refine Iff.of_eq (congrArg _ (sum_congr rfl fun n _ => ?_))
    simp only [map_mul, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_toLaurent,
      Units.val_pow_eq_pow_val, Polynomial.aeval_def, algebraMap_int_eq]
    rw [mul_mul_mul_comm, ← mul_pow]
    simp

end ClosedOrientedManifold

end Canon

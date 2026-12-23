import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# Product to sum for threaded curves of the punctured torus

For `A⁴` a primitive `N`-th root of unity, the product of `T_N` of the longitude and of the
meridian of the punctured torus is `A ^ (N²)` times `T_N` of one smoothing of their crossing plus
`A ^ (-N²)` times `T_N` of the other.
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {N : ℕ} (A : ℂˣ)

/-- The longitude, the meridian and the first diagonal form a skew commuting triple. -/
theorem isSkewCommTriple_puncturedClass :
    IsSkewCommTriple A (puncturedClass A x₁) (puncturedClass A x₂) (puncturedClass A x₃) :=
  ⟨(commutator_relations A).1, (commutator_relations A).2.1, (commutator_relations A).2.2⟩

/-- The other resolution is a combination of the product and of the first diagonal. -/
theorem otherResolution_eq :
    puncturedClass A otherResolution =
      (A : ℂ) • (puncturedClass A x₁ * puncturedClass A x₂) -
        (A : ℂ) ^ 2 • puncturedClass A x₃ := by
  rw [x₁_mul_x₂, smul_add, smul_smul, smul_smul, Units.mul_inv, one_smul, ← sq, ← otherResolution]
  abel

/-- The product of the threaded longitude and meridian resolves like a single crossing, with
`A ^ (N²)` in place of `A`. -/
theorem aeval_chebyshev_x₁_mul_x₂ (hN : 0 < N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    aeval (puncturedClass A x₁) (Chebyshev.C ℂ (N : ℤ)) *
        aeval (puncturedClass A x₂) (Chebyshev.C ℂ (N : ℤ)) =
      ((A ^ N ^ 2 : ℂˣ) : ℂ) • aeval (puncturedClass A x₃) (Chebyshev.C ℂ (N : ℤ)) +
        (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) •
          aeval (puncturedClass A otherResolution) (Chebyshev.C ℂ (N : ℤ)) := by
  rw [otherResolution_eq, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact (isSkewCommTriple_puncturedClass A).aeval_chebyshev_mul_aeval_chebyshev hN hA

/-- The product of the meridian and the longitude resolves with the opposite exponents. -/
theorem aeval_chebyshev_x₂_mul_x₁ (hN : 0 < N) (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    aeval (puncturedClass A x₂) (Chebyshev.C ℂ (N : ℤ)) *
        aeval (puncturedClass A x₁) (Chebyshev.C ℂ (N : ℤ)) =
      ((A ^ N ^ 2 : ℂˣ) : ℂ) • aeval (puncturedClass A otherResolution) (Chebyshev.C ℂ (N : ℤ)) +
        (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) • aeval (puncturedClass A x₃) (Chebyshev.C ℂ (N : ℤ)) := by
  have h := congrArg (quarterTurnSymmetry A) (aeval_chebyshev_x₁_mul_x₂ A hN hA)
  simpa only [map_mul, map_add, map_smul, ← aeval_algHom_apply, quarterTurnSymmetry_x₁,
    quarterTurnSymmetry_x₂, quarterTurnSymmetry_x₃, quarterTurnSymmetry_otherResolution] using h

end Canon.Skein.Torus

end

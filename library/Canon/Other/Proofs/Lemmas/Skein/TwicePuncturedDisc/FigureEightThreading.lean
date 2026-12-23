import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.TorusIdentity
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.TwistThreading

/-!
# Threading along the two figure eights

For `A⁴` a primitive `N`-th root of unity the product of the threaded longitude and meridian of
the punctured torus, plumbed into the disc in the two orders, gives the threaded figure eights: in
each formula the other smoothing is a circle with one twist, whose twist factor cancels.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Polynomial

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The twist factor cancels the square of a crossing factor, up to sign. -/
lemma twist_mul_pow {x y : ℂ} (hxy : x * y = 1) {N : ℕ} (hN : 0 < N)
    (hy : IsPrimitiveRoot (y ^ 4) N) :
    y ^ (2 * N ^ 2) * ChebyshevTwist.twist x N = -x ^ N ^ 2 := by
  have h4 : y ^ (4 * N) = 1 := by rw [pow_mul]; exact hy.pow_eq_one
  suffices h : (-1 : ℂ) ^ N * (y ^ (2 * N ^ 2) * x ^ (2 * N)) = -1 by
    simp only [ChebyshevTwist.twist, pow_add]
    linear_combination x ^ N ^ 2 * h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [show y ^ (2 * (n + 1) ^ 2) * x ^ (2 * (n + 1)) = (y ^ (2 * (n + 1))) ^ n by
    rw [show 2 * (n + 1) ^ 2 = 2 * (n + 1) * n + 2 * (n + 1) by ring, pow_add, mul_assoc,
      ← mul_pow, mul_comm y, hxy, one_pow, mul_one, pow_mul]]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul k] at h4 ⊢
    rw [pow_mul (y ^ _) 2 k, ← pow_mul y, show 2 * (2 * k + 1) * 2 = 4 * (2 * k + 1) by
      ring, h4, one_pow, mul_one, Odd.neg_one_pow ⟨k, rfl⟩]
  · have hs : y ^ (2 * (2 * k + 1 + 1)) = -1 := by
      refine (sq_eq_one_iff.1 ?_).resolve_left fun h => ?_
      · rw [← pow_mul, show 2 * (2 * k + 1 + 1) * 2 = 4 * (2 * k + 1 + 1) by ring, h4]
      · have := Nat.le_of_dvd (by omega) (hy.dvd_of_pow_eq_one (k + 1)
          (by rw [← pow_mul, show 4 * (k + 1) = 2 * (2 * k + 1 + 1) by ring, h]))
        omega
    rw [hs, Odd.neg_one_pow (n := 2 * k + 1) ⟨k, rfl⟩,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul]

variable {N : ℕ} (A : ℂˣ)

/-- Threading an embedded combination of curves. -/
lemma isThreading_map_flatLift {R : Type*} [CommRing R] (A : Rˣ) (P : R[X])
    {Φ : punctured × openUnitInterval → twicePuncturedDisc × openUnitInterval}
    (hΦ : ContMDiff torusModel discModel ∞ Φ) (hinj : Injective Φ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (thickeningOrientation orientation) Φ)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    {L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (h : (γ.flatLift.map hΦ hinj ho.injective_mfderiv).IsIsotopic L) :
    SkeinModule.IsThreading (thickeningOrientation orientation) A P L
      (SkeinModule.map R A hΦ hinj ho (aeval (puncturedClass A γ) P)) :=
  (SkeinModule.isThreading_congr h).1 ((SkeinAlgebra.isThreading_flatLift γ).map hΦ hinj ho)

/-- **Threading `T_N` along the figure eights.** -/
theorem isThreading_chebyshev_figureEights (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    let T : FramedLink discModel (twicePuncturedDisc × openUnitInterval) →
        SkeinAlgebra orientation ℂ A := fun L =>
      aeval (SkeinAlgebra.mk orientation ℂ A L) (Chebyshev.C ℂ (N : ℤ))
    let p := ((A ^ N ^ 2 : ℂˣ) : ℂ)
    let q := (((A ^ N ^ 2)⁻¹ : ℂˣ) : ℂ)
    SkeinModule.IsThreading (thickeningOrientation orientation) A (Chebyshev.C ℂ (N : ℤ))
        figureEight
        (p • (T loopLeft.flatLift * T loopRight.flatLift) + q • T loopOuter.flatLift :
          SkeinAlgebra orientation ℂ A) ∧
      SkeinModule.IsThreading (thickeningOrientation orientation) A (Chebyshev.C ℂ (N : ℤ))
        figureEightBar
        (p • T loopOuter.flatLift + q • (T loopLeft.flatLift * T loopRight.flatLift) :
          SkeinAlgebra orientation ℂ A) := by
  intro T p q
  set P := Chebyshev.C ℂ (N : ℤ)
  have hpq : p * q = 1 := Units.mul_inv _
  have h4 : (A : ℂ) ^ (4 * N) = 1 := by rw [pow_mul]; exact hA.pow_eq_one
  have hA' : IsPrimitiveRoot (((A⁻¹ : ℂˣ) : ℂ) ^ 4) N := by
    rw [Units.val_inv_eq_inv_val, inv_pow]; exact hA.inv
  have hp : p = (A : ℂ) ^ N ^ 2 := Units.val_pow_eq_pow_val _ _
  have hq : q = ((A⁻¹ : ℂˣ) : ℂ) ^ N ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
  have stack := SkeinAlgebra.isThreading_stack (oF := orientation) (A := A) (P := P)
    (SkeinAlgebra.isThreading_flatLift loopLeft) (SkeinAlgebra.isThreading_flatLift loopRight)
  constructor
  · obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_upper
    let m : SkeinAlgebra puncturedOrientation ℂ A →ₗ[ℂ] SkeinAlgebra orientation ℂ A :=
      SkeinModule.map ℂ A hΦ hinj ho
    have hS := ((SkeinModule.isThreading_congr h1).1 ((SkeinAlgebra.isThreading_stack
      (SkeinAlgebra.isThreading_flatLift x₁) (SkeinAlgebra.isThreading_flatLift x₂)).map hΦ hinj
        ho)).unique stack
    have hK := (isThreading_map_flatLift A P hΦ hinj ho x₃ h2).unique
      (isThreading_twistedCircle_one A h4)
    have hX := isThreading_map_flatLift A P hΦ hinj ho otherResolution h3
    have hid := congrArg m (aeval_chebyshev_x₁_mul_x₂ A hN hA)
    have hid' : (T loopLeft.flatLift * T loopRight.flatLift : SkeinAlgebra orientation ℂ A) =
        p • (ChebyshevTwist.twist ((A⁻¹ : ℂˣ) : ℂ) N • T loopOuter.flatLift) +
          q • m (aeval (puncturedClass A otherResolution) P) :=
      hS.symm.trans (hid.trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) ((map_smul _ _ _).trans (congrArg _ hK)) (map_smul _ _ _))))
    set X : SkeinAlgebra orientation ℂ A :=
      m (aeval (puncturedClass A otherResolution) P)
    suffices h : p • (T loopLeft.flatLift * T loopRight.flatLift) + q • T loopOuter.flatLift = X
        from h ▸ hX
    have key : X = p • (T loopLeft.flatLift * T loopRight.flatLift) -
        (p * p * ChebyshevTwist.twist ((A⁻¹ : ℂˣ) : ℂ) N) • T loopOuter.flatLift := by
      rw [hid', smul_add, smul_smul, smul_smul, smul_smul, hpq, one_smul]
      abel
    rw [key, sub_eq_add_neg, ← neg_smul]
    congr 2
    have := twist_mul_pow (x := ((A⁻¹ : ℂˣ) : ℂ)) (y := A) A.inv_mul hN hA
    rw [hp, hq, ← pow_add, ← two_mul, this, neg_neg]
  · obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_lower
    let m : SkeinAlgebra puncturedOrientation ℂ A →ₗ[ℂ] SkeinAlgebra orientation ℂ A :=
      SkeinModule.map ℂ A hΦ hinj ho
    have hS := ((SkeinModule.isThreading_congr h1).1 ((SkeinAlgebra.isThreading_stack
      (SkeinAlgebra.isThreading_flatLift x₂) (SkeinAlgebra.isThreading_flatLift x₁)).map hΦ hinj
        ho)).unique stack
    have hK := (isThreading_map_flatLift A P hΦ hinj ho x₃ h2).unique
      (isThreading_twistedCircle_neg_one A h4)
    have hX := isThreading_map_flatLift A P hΦ hinj ho otherResolution h3
    have hid := congrArg m (aeval_chebyshev_x₂_mul_x₁ A hN hA)
    have hid' : (T loopLeft.flatLift * T loopRight.flatLift : SkeinAlgebra orientation ℂ A) =
        p • m (aeval (puncturedClass A otherResolution) P) +
          q • (ChebyshevTwist.twist (A : ℂ) N • T loopOuter.flatLift) :=
      hS.symm.trans (hid.trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (map_smul _ _ _) ((map_smul _ _ _).trans (congrArg _ hK)))))
    set X : SkeinAlgebra orientation ℂ A :=
      m (aeval (puncturedClass A otherResolution) P)
    suffices h : p • T loopOuter.flatLift + q • (T loopLeft.flatLift * T loopRight.flatLift) = X
        from h ▸ hX
    have key : X = q • (T loopLeft.flatLift * T loopRight.flatLift) -
        (q * q * ChebyshevTwist.twist (A : ℂ) N) • T loopOuter.flatLift := by
      rw [hid', smul_add, smul_smul, smul_smul, smul_smul, mul_comm q p, hpq, one_smul]
      abel
    rw [key, sub_eq_add_neg, ← neg_smul, add_comm]
    congr 2
    have := twist_mul_pow (x := (A : ℂ)) (y := ((A⁻¹ : ℂˣ) : ℂ)) A.mul_inv hN hA'
    rw [hp, hq, ← pow_add, ← two_mul, this, neg_neg]

end Canon.Skein.TwicePuncturedDisc

end

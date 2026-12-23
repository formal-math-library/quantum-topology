import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CombRow
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.UpperMove
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TwistedKirbyColour
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceMonodromy

/-!
# The upper letters on the vectors of a coloured point

Let `C` insert an innermost strand in the petal over hole `i`, and let `T₁`, `T₂` have the sectors
of the bundles up to the left one of that petal with and without the handle. Then the commutator
of the twist along `C` with the twist along `T₁` times the opposite twist along `T₂` carries the
handle along the upper loop round the hole, up to the twist of its colour, in both directions.

## Main results

* `Canon.BHMVPlanar.twist_upper_sliceVector`: the two commutators;
* `Canon.BHMVPlanar.twist_upper_comb`: their values on the combs.
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon

open Skein (twistPolynomial eval_twistPolynomial aeval_eq_zero_of_eval_loopEigen)
open Skein.Encircling (loopEigen)
open Skein.Slide (twistValue)
open ProductToSum (circleWeight)

namespace Skein

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ} {B : Type*} [Ring B] [Algebra K B] {x : B}

/-- On what `S_(r-1)` kills, the twist polynomials of opposite parameters are inverse. -/
theorem aeval_twistPolynomial_inv_mul (hA : IsPrimitiveRoot A (4 * r)) (hr : 1 ≤ r)
    (hx : aeval x (Chebyshev.S K ((r : ℤ) - 1)) = 0) :
    aeval x (twistPolynomial A⁻¹ r) * aeval x (twistPolynomial A r) = 1 ∧
      aeval x (twistPolynomial A r) * aeval x (twistPolynomial A⁻¹ r) = 1 := by
  have h : aeval x (twistPolynomial A r * twistPolynomial A⁻¹ r - 1) = 0 := by
    refine aeval_eq_zero_of_eval_loopEigen hA hr (fun c hc => ?_) hx
    rw [eval_sub, eval_mul, eval_one, eval_twistPolynomial hA hc, ← BHMVPlanar.loopEigen_inv,
      eval_twistPolynomial (A := A⁻¹) hA.inv hc, twistValue, twistValue, mul_mul_mul_comm,
      ← mul_pow, ← mul_pow, Units.mul_inv, one_pow, mul_one, neg_one_mul, neg_neg, one_pow,
      sub_self]
  rw [map_sub, map_one, sub_eq_zero] at h
  exact ⟨(map_mul _ _ _).symm.trans ((congrArg _ (mul_comm _ _)).trans h),
    (map_mul _ _ _).symm.trans h⟩

/-- On what `S_(r-1)` kills, the twist polynomial is a multiple of the twisted Kirby colour. -/
theorem exists_aeval_twistPolynomial_eq_sum (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (hx : aeval x (Chebyshev.S K ((r : ℤ) - 1)) = 0) {n : ℕ}
    (hn : n = r - 1) :
    ∃ η : K, aeval x (twistPolynomial A r) = η • ∑ m ∈ Finset.range n,
      StrandShift.twistWeight A⁻¹ m • aeval x (Chebyshev.S K (m : ℕ)) := by
  obtain ⟨_, κ, -, hκ, h⟩ := exists_twistedKirbyColour hA hr hrr
  have hw : ∀ m : ℕ, circleWeight A (m : ℤ) * (twistValue A m)⁻¹ =
      StrandShift.twistWeight A⁻¹ m := fun m => by
    have e : -((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) =
        -(((A ^ 2 : Kˣ) : K) + (((A ^ 2 : Kˣ)⁻¹ : Kˣ) : K)) := by
      simp [zpow_ofNat, sub_eq_add_neg, add_comm]
    rw [circleWeight, e, chebyshevS_eval_neg_eq_qInt, StrandShift.twistWeight, inv_pow, qInt_inv,
      twistValue, mul_inv, ← inv_pow, Units.val_inv_eq_inv_val, inv_pow]
    simp only [← inv_pow, inv_neg, inv_one]
    rw [mul_mul_mul_comm, ← mul_assoc, ← mul_pow]
    simp
  refine ⟨κ⁻¹, ?_⟩
  subst hn
  have h0 : aeval x ((∑ m ∈ Finset.range (r - 1),
      C (circleWeight A (m : ℤ) * (twistValue A m)⁻¹) * Chebyshev.S K (m : ℤ)) -
        C κ * twistPolynomial A r) = 0 := by
    refine aeval_eq_zero_of_eval_loopEigen hA (by omega) (fun c hc => ?_) hx
    rw [eval_sub, (h c hc).2, sub_self]
  simp only [map_sub, map_sum, map_mul, aeval_C, hw, ← Algebra.smul_def, sub_eq_zero] at h0
  rw [h0, smul_smul, inv_mul_cancel₀ hκ, one_smul]

end Skein

namespace BHMVPlanar

open StrandShift (rowOffset bundleEnd petalColours IsInterior HandleLetter)

private theorem smul_mul_mul_smul_mul {K B : Type*} [Field K] [Ring B] [Algebra K B] {c c' : K}
    (h : c * c' = 1) (x y z w : B) : (c' • x) * y * (c • z) * w = x * y * z * w := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h, one_smul]

private theorem mul_smul_mul_mul_smul {K B : Type*} [Field K] [Ring B] [Algebra K B] {c c' : K}
    (h : c * c' = 1) (x y z w : B) : x * (c' • y) * z * (c • w) = x * y * z * w := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h, one_smul]

variable {K : Type} [Field K] {A : Kˣ} {δ : K} {g r j : ℕ}
  (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0) (hA4 : orderOf (A ^ 4) = r)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hj : Even j) (hjr : j < r - 1)
  (i : Fin g) {C T₁ T₂ : Module.End K (bhmvStateSpace K A [g + 1])}
  (hC : ∀ (a : Fin g → ℕ) (x : TL.StableTangle δ),
    (TL.stableStrands δ).IsHom 0 (j + rowOffset a g) x →
    C (sliceVector A hδ j a x) = sliceVector A hδ j (Function.update a i (a i + 1))
      ((TL.stableStrands δ).sh (j + rowOffset a i + a i) (TL.stableStrands δ).cup * x))
  (hT₁ : ∀ a : Fin g → ℕ,
    HasBunchSectors δ T₁ (Fin.cons (j / 2) a) 0 (j + bundleEnd a (2 * i + 1)))
  (hT₂ : ∀ a : Fin g → ℕ,
    HasBunchSectors δ T₂ (Fin.cons (j / 2) a) j (bundleEnd a (2 * i + 1)))
  (hC₀ : aeval C (Chebyshev.S K ((r : ℤ) - 1)) = 0)
  (hT₁₀ : aeval T₁ (Chebyshev.S K ((r : ℤ) - 1)) = 0)
  (hT₂₀ : aeval T₂ (Chebyshev.S K ((r : ℤ) - 1)) = 0)
include hA hr hrr hA4 hδA hj hjr hC hT₁ hT₂ hC₀ hT₁₀ hT₂₀


/-- **The upper letters.** The commutators of the twist along the circle round a hole with the
twist along the bunch of the handle and the bundles before the hole times the opposite twist along
the bunch of these bundles carry the handle along the upper loop round the hole. -/
theorem twist_upper_sliceVector {a : Fin g → ℕ} {x : TL.StableTangle δ}
    (hx : (TL.stableStrands δ).IsHom 0 (j + rowOffset a g) x)
    (hP : (TL.stableStrands δ).projection (A ^ 2) j * x = x) :
    (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r) *
        aeval C (twistPolynomial A⁻¹ r) *
        (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r)) *
        aeval C (twistPolynomial A r)) (sliceVector A hδ j a x) =
      ((A⁻¹ : Kˣ) : K) ^ (j ^ 2 + 2 * j) •
        sliceVector A hδ j ((HandleLetter.upper i true).colours j a)
          ((TL.stableStrands δ).letterMove A j a (.upper i true) * x) ∧
    (aeval C (twistPolynomial A⁻¹ r) *
        (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r)) *
        aeval C (twistPolynomial A r) *
        (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r)))
          (sliceVector A hδ j a x) =
      (A : K) ^ (j ^ 2 + 2 * j) •
        sliceVector A hδ j ((HandleLetter.upper i false).colours j a)
          ((TL.stableStrands δ).letterMove A j a (.upper i false) * x) := by
  set S := TL.stableStrands δ
  have hδq := loop_eq_neg_qInt_two hδA
  have hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0 := fun d => qInt_sq_ne_zero hA hr
  let P := slicePetalModel (A := A) (g := g) hδA hδ hj
  have hkill : ∀ a k x y, P.v a (x * S.sh k (S.projection (A ^ 2) (r - 2 + 1)) * y) = 0 :=
    fun a k x y => sliceVector_negligible_projection_eq_zero hr
      (show r - 2 + 1 + 1 = r by omega) hA4 hrr hδA hδ a k x y
  have hkill' : ∀ (a : Fin g → ℕ) (k : ℕ) (x y : TL.StableTangle δ), sliceVector A hδ j a
      (x * S.sh k (S.projection (A ^ 2) (r - 1)) * y) = 0 :=
    fun a k x y => sliceVector_negligible_projection_eq_zero hr
      (show r - 1 + 1 = r by omega) hA4 hrr hδA hδ a k x y
  obtain ⟨η, hη⟩ := Skein.exists_aeval_twistPolynomial_eq_sum hA hr hrr hC₀
    (n := r - 2 + 1) (by omega)
  let U := twistValue A⁻¹ j •
    (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r))
  let U' := twistValue A j •
    (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r))
  have hU : ∀ a x, S.IsHom 0 (j + rowOffset a g) x →
      U (P.v a x) = P.v a (S.letterMove A j a (.lower ⟨2 * i, by omega⟩ true) * x) ∧
        U' (P.v a x) = P.v a (S.letterMove A j a (.lower ⟨2 * i, by omega⟩ false) * x) := by
    intro a x _
    refine monodromy_sliceVector hA hr hδq hδ hkill' hjr ?_ (hT₁ a) (hT₂ a) x
    rw [petalSize_cons_half hj, StrandShift.bundleEnd_two_mul_add_one]
    have := StrandShift.rowOffset_add_two_mul_le a i
    omega
  have hTT := Skein.aeval_twistPolynomial_inv_mul hA (by omega) hC₀
  have hUU := monodromy_mul_monodromy (T₁ := T₁) (T₂ := T₂) hA hr j hT₁₀ hT₂₀
  have hc : twistValue A j * twistValue A⁻¹ j = 1 := by
    rw [twistValue, twistValue, mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.mul_inv, one_pow,
      mul_one, neg_one_mul, neg_neg, one_pow]
  have hc' : twistValue A⁻¹ j * twistValue A j = 1 := (mul_comm _ _).trans hc
  have h1 : ∀ y : K, (-1) ^ j * y = y := fun y => by rw [hj.neg_one_pow, one_mul]
  refine ⟨?_, ?_⟩
  · have h := P.twist_upper_true hδq hq (show r - 2 + 1 < r by omega) (show j < r by omega) hkill
      i hC hU hη hTT.1 hTT.2 hUU.1 hUU.2 hx hP
    exact (LinearMap.congr_fun (smul_mul_mul_smul_mul hc' _ _ _ _).symm _).trans
      (h.trans (congrArg (· • _) (h1 _)))
  · have h := P.twist_upper_false hδq hq (show r - 2 + 1 < r by omega) (show j < r by omega) hkill
      i hC hU hη hTT.1 hx hP
    exact (LinearMap.congr_fun (mul_smul_mul_mul_smul hc' _ _ _ _).symm _).trans
      (h.trans (congrArg (· • _) (h1 _)))

/-- **The upper letters on the combs.** The same on the vector of the comb at a point well
inside the colours, the scalar as a power of the parameter with an even exponent. -/
theorem twist_upper_comb (hg : 2 ≤ g) {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ}
    (hσ : IsInterior j r 0 σ) (l : Fin (j + 1)) :
    (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r) *
        aeval C (twistPolynomial A⁻¹ r) *
        (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r)) *
        aeval C (twistPolynomial A r))
          (sliceVector A hδ j (petalColours σ)
            ((TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) =
      ((A ^ (-((j ^ 2 + 2 * j : ℕ) : ℤ)) : Kˣ) : K) •
        sliceVector A hδ j ((HandleLetter.upper i true).colours j (petalColours σ))
          ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i true) *
            (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) ∧
    (aeval C (twistPolynomial A⁻¹ r) *
        (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r)) *
        aeval C (twistPolynomial A r) *
        (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r)))
          (sliceVector A hδ j (petalColours σ)
            ((TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g))) =
      ((A ^ ((j ^ 2 + 2 * j : ℕ) : ℤ) : Kˣ) : K) •
        sliceVector A hδ j ((HandleLetter.upper i false).colours j (petalColours σ))
          ((TL.stableStrands δ).letterMove A j (petalColours σ) (.upper i false) *
            (TL.stableStrands δ).comb (A ^ 2) j σ l (2 * g)) := by
  have hδq := loop_eq_neg_qInt_two hδA
  have hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0 := fun d => qInt_sq_ne_zero hA hr
  have h := twist_upper_sliceVector hA hr hrr hA4 hδA hδ hj hjr i hC hT₁ hT₂ hC₀ hT₁₀ hT₂₀
    ((TL.stableStrands δ).isHom_comb hj hg hδq hq hσ l)
    (StrandShift.projection_mul_comb _ hδq hq (show j < r by omega) σ l _)
  refine ⟨h.1.trans (congrArg (· • _) ?_), h.2.trans (congrArg (· • _) ?_)⟩
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]

end BHMVPlanar

end Canon

end

/-
Tests for the generators of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.UnrolledSl2.Generator
import Canon.Lemmas.QuantumSl2Unrolled.FundamentalRep
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector

/-!
# Tests for the generators of the restricted unrolled quantum group of `sl(2)`

* The printed relations of the five generators, with `q ^ x = exp (π i x / r)`.
* The five generators generate the algebra, and for `r ≥ 2` they are distinct.
* Their matrices in the two-dimensional representation.
-/

namespace Published3

namespace UnrolledSl2

open QuantumSl2 QuantumSl2.Restricted QuantumSl2.WeightModule

variable {r : ℕ}

/-- `K⁻¹` is the inverse of `K`. -/
theorem generator_K_mul_generator_Kinv : generator r .K * generator r .Kinv = 1 :=
  KKinv

/-- `H` and `K` commute. -/
theorem commute_generator_H_generator_K : Commute (generator r .H) (generator r .K) :=
  HK

/-- `[H, E] = 2 E`. -/
theorem generator_H_E :
    generator r .H * generator r .E - generator r .E * generator r .H =
      (2 : ℂ) • generator r .E :=
  HE_sub

/-- `[H, F] = -2 F`. -/
theorem generator_H_F :
    generator r .H * generator r .F - generator r .F * generator r .H =
      -((2 : ℂ) • generator r .F) :=
  HF_sub

/-- `K E K⁻¹ = q² E`. -/
theorem generator_K_E :
    generator r .K * generator r .E * generator r .Kinv = qPow r 2 • generator r .E :=
  KEKinv.trans (congrArg (· • _) ((qPow_natCast_mul r 2 1).symm.trans (by norm_num)))

/-- `K F K⁻¹ = q⁻² F`. -/
theorem generator_K_F :
    generator r .K * generator r .F * generator r .Kinv = qPow r (-2) • generator r .F := by
  refine KFKinv.trans (congrArg (· • _) ?_)
  rw [Units.val_inv_eq_inv_val]
  change (qPow r 1)⁻¹ ^ 2 = _
  rw [← qPow_neg, ← qPow_natCast_mul]
  norm_num

/-- `[E, F] = (K - K⁻¹) / (q - q⁻¹)`. -/
theorem generator_E_F :
    generator r .E * generator r .F - generator r .F * generator r .E =
      (qPow r 1 - qPow r (-1))⁻¹ • (generator r .K - generator r .Kinv) := by
  refine EF_sub.trans (congrArg (fun c : ℂ => c⁻¹ • _) ?_)
  rw [Units.val_inv_eq_inv_val, qPow_neg]
  rfl

/-- `E ^ r = 0` and `F ^ r = 0`. -/
theorem generator_pow : generator r .E ^ r = 0 ∧ generator r .F ^ r = 0 :=
  ⟨E_pow, F_pow⟩

/-- The five generators generate the algebra. -/
theorem adjoin_range_generator : Algebra.adjoin ℂ (Set.range (generator r)) = ⊤ := by
  have h : Set.range (generator r) =
      RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (qRootUnit r) r) '' Set.range (FreeAlgebra.ι ℂ) := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
    AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective ℂ _

/-- For `r ≥ 2` the square of `q = exp (π i / r)` is not `1`. -/
theorem qRootUnit_sq_ne_one [r.AtLeastTwo] : ((qRootUnit r : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
  intro h
  refine qBracket_one_ne_zero r ?_
  have h0 : qPow r 1 * qPow r 1 = 1 := (pow_two _).symm.trans h
  rw [qBracket, qPow_neg, sub_eq_zero]
  exact eq_inv_of_mul_eq_one_left h0

/-- For `r ≥ 2` the five generators are distinct: their matrices on `ℂ ^ 2` are. -/
theorem generator_injective [r.AtLeastTwo] : Function.Injective (generator r) := by
  intro a b h
  have h2 := qRootUnit_sq_ne_one (r := r)
  have h' : fundamentalMatrix (qRootUnit r) a = fundamentalMatrix (qRootUnit r) b := by
    have hr : 2 ≤ r := Nat.AtLeastTwo.prop
    rw [← fundamentalRep_gen hr h2, ← fundamentalRep_gen hr h2]
    exact congrArg _ h
  have hne : ((qRootUnit r : ℂˣ) : ℂ) ≠ ((qRootUnit r : ℂˣ) : ℂ)⁻¹ := fun h => h2 <| by
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (qRootUnit r).ne_zero
  have hne1 : ((qRootUnit r : ℂˣ) : ℂ) ≠ 1 := fun h => h2 (by rw [h, one_pow])
  have h00 := congrFun (congrFun h' 0) 0
  have h01 := congrFun (congrFun h' 0) 1
  have h10 := congrFun (congrFun h' 1) 0
  have hq : (0 : ℂ) ≠ ((qRootUnit r : ℂˣ) : ℂ) := (qRootUnit r).ne_zero.symm
  revert h00 h01 h10
  cases a <;> cases b <;> simp [fundamentalMatrix, hne, hne.symm, hne1, hne1.symm, hq]

end UnrolledSl2

end Published3

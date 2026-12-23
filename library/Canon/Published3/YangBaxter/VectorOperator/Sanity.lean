import Canon.BMW.RootOfUnity
import Canon.Lemmas.Links3.YangBaxter.VectorOperator
import Canon.Lemmas.YangBaxter.Values
import Canon.Published3.YangBaxter.VectorOperator

/-!
# Tests for the operators of the vector representations

* The kink value is the parameter of the groups `O(m)` and `Sp(m)` in Wenzl's tower.
* The crossing has the matrix `YangBaxter.vectorBraiding`, and the cap followed by the cup is
  `vectorCupCap`; values of the crossing for `so_3` and of the cup and the cap for `sp_2`.
* The loop value is `1 + (r - r⁻¹) / (q - q⁻¹)`.
* The link invariant of the orthogonal series is `YangBaxter.orthogonalInvariant`.
* For `sp_2` the operator gives the Jones polynomial: the circle has the value `q ^ 2 + q ^ (-2)`.
-/

namespace Published3.VectorOperatorSanity

open TensorProduct

section Twist

variable (q : ℂˣ)

/-- The kink value of the orthogonal series is the parameter `q ^ (m - 1)` of `O(m)`. -/
theorem vectorTwist_orthogonal (m : ℕ) (hm : 1 ≤ m) :
    vectorTwist 1 m q = (BWMAlgebra.ClassicalGroup.orthogonal m).parameter q := by
  change signUnit ℂ 1 * q ^ ((m : ℤ) - 1) = q ^ (m - 1)
  rw [← zpow_natCast, Nat.cast_sub hm, Nat.cast_one, signUnit, map_one, one_mul]

/-- The kink value of the symplectic series is the parameter `-q ^ (m + 1)` of `Sp(m)`. -/
theorem vectorTwist_symplectic (m : ℕ) [Fact (Even m)] :
    vectorTwist (-1) m q = (BWMAlgebra.ClassicalGroup.symplectic m).parameter q := by
  have h : signUnit ℂ (-1) = -1 := Units.ext (by simp [signUnit])
  change signUnit ℂ (-1) * q ^ ((m : ℤ) - -1) = -q ^ (m + 1)
  rw [h, sub_neg_eq_add, neg_one_mul, ← zpow_natCast, Nat.cast_add, Nat.cast_one]

/-- The kink value of `sp_2` at `q = 2`. -/
theorem vectorTwist_sp_two : (vectorTwist (-1) 2 (Units.mk0 (2 : ℚ) two_ne_zero) : ℚ) = -8 := by
  simp [vectorTwist, signUnit]
  norm_num

end Twist

section Kauffman

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : Kˣ) (h : ε = 1 ∨ Even N)

/-- The crossing has the matrix of the braiding. -/
theorem toMatrix_crossing : LinearMap.toMatrix
    ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
    ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
    (vectorKauffman ε N q h).crossing.toLinearMap = YangBaxter.vectorBraiding ε N (q : K) :=
  LinearMap.toMatrix_toLin _ _ _

/-- The crossing of `so_3` at `q = 2` on `e_0 ⊗ e_1`. -/
theorem crossing_so_three :
    (vectorKauffman 1 3 (Units.mk0 (2 : ℚ) two_ne_zero) (Or.inl rfl)).crossing
    (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
      Pi.single 1 1 ⊗ₜ Pi.single 0 1 + (3 / 2 : ℚ) • (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) := by
  refine (vectorCrossing_single (Units.ne_zero _) (Or.inl rfl) 0 1).trans ?_
  rw [Finset.sum_eq_add (1, 0) (0, 1) (by decide) _ (by simp) (by simp)]
  · simp [YangBaxter.vectorBraiding]
    norm_num
  · rintro ⟨c, d⟩ - hp
    fin_cases c <;> fin_cases d <;> simp [YangBaxter.vectorBraiding] at hp ⊢

/-- The cap of `sp_2` on `e_0 ⊗ e_1`. -/
theorem cap_sp_two :
    (vectorKauffman (-1) 2 (Units.mk0 (2 : ℚ) two_ne_zero) (Or.inr even_two)).cap
      (Pi.single 0 1 ⊗ₜ Pi.single 1 1) = 1 := by
  refine (vectorCap_single 0 1).trans ?_
  simp [YangBaxter.vectorWeight]

/-- The cup of `sp_2` at `q = 2`. -/
theorem cup_sp_two :
    (vectorKauffman (-1) 2 (Units.mk0 (2 : ℚ) two_ne_zero) (Or.inr even_two)).cup =
      Pi.single 1 1 ⊗ₜ Pi.single 0 1 - (1 / 4 : ℚ) • (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) := by
  change vectorCup (-1) 2 (2 : ℚ) = _
  have h0 : YangBaxter.vectorWeight (-1) 2 (2 : ℚ) 0 = 1 := by simp [YangBaxter.vectorWeight]
  have h1 : YangBaxter.vectorWeight (-1) 2 (2 : ℚ) 1 = -(1 / 4) := by
    norm_num [YangBaxter.vectorWeight, YangBaxter.vectorRho]
  rw [vectorCup, Fin.sum_univ_two, h0, h1]
  change (1 : ℚ) • (Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1) +
    (-(1 / 4) : ℚ) • (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) = _
  module

/-- The cap followed by the cup is `vectorCupCap`. -/
theorem cap_smulRight_cup : (vectorKauffman ε N q h).cap.smulRight (vectorKauffman ε N q h).cup =
    vectorCupCap ε N (q : K) := rfl

end Kauffman

section Operator

/-- The invariant of the operator of `so_N` is the quantum `(so_N, V)` invariant. -/
theorem invariant_eq (N : ℕ) (q : ℂˣ) (hz : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    (vectorOperator 1 N q (Or.inl rfl)).invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) =
      YangBaxter.orthogonalInvariant N (q : ℂ) m w := by
  rw [YangBaxter.orthogonalInvariant_eq_invariant N (q : ℂ) q.ne_zero hz,
    ← vectorOperator_eq 1 N q hz (Or.inl rfl)]

/-- The operator of a vector representation is that of its Kauffman braiding. -/
theorem eq_enhanced (ε : ℤˣ) (N : ℕ) (q : ℂˣ) (h : ε = 1 ∨ Even N) :
    vectorOperator ε N q h = (vectorKauffman ε N q h).enhanced ε :=
  vectorOperator_eq_enhanced ε N q h

/-- The value of the circle is the loop value, up to the sign of the series. -/
theorem invariant_one (ε : ℤˣ) (N : ℕ) (q : ℂˣ) (h : ε = 1 ∨ Even N) :
    (vectorOperator ε N q h).invariant (1 : Braid.BraidGroup 1) =
      ((ε : ℤ) : ℂ) * vectorCap ε N (q : ℂ) (vectorCup ε N (q : ℂ)) := by
  rw [eq_enhanced, YangBaxter.EnhancedYangBaxterOperator.invariant_one, pow_one]
  change (1 : ℂ)⁻¹ * LinearMap.trace ℂ (Fin N → ℂ)
    (((ε : ℤ) : ℂ) • (vectorKauffman ε N q h).charge.toLinearMap) = _
  rw [map_smul, KauffmanBraiding.trace_charge, inv_one, one_mul]
  rfl

/-- The value of the circle for `so_3` at `q = 2`. -/
theorem invariant_so_three : (vectorOperator 1 3 (Units.mk0 2 two_ne_zero) (Or.inl rfl)).invariant
    (1 : Braid.BraidGroup 1) = 7 / 2 := by
  rw [invariant_one, Units.val_mk0]
  simp only [vectorCup, Fin.sum_univ_three, map_add, map_smul, vectorCap_single]
  simp [YangBaxter.vectorWeight, YangBaxter.vectorRho, Fin.rev]
  norm_num

/-- The value of the circle for `sp_2` at `q = 2`. -/
theorem invariant_sp_two :
    (vectorOperator (-1) 2 (Units.mk0 2 two_ne_zero) (Or.inr even_two)).invariant
      (1 : Braid.BraidGroup 1) = 17 / 4 := by
  rw [invariant_one, Units.val_mk0]
  simp only [vectorCup, Fin.sum_univ_two, map_add, map_smul, vectorCap_single]
  simp [YangBaxter.vectorWeight, YangBaxter.vectorRho]
  norm_num

end Operator

end Published3.VectorOperatorSanity

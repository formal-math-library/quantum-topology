/-
The values of the knots with six crossings at all rational numbers.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Value
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Sum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Sum
import Canon.VolumeConjecture.Modularity.Proofs.SixOneData

/-!
# The values of `6₁`, `6₂` and `6₃` at the rational numbers

Each of the sums for the value at `exp (2πi/N)` is a rational expression in the root, so the same
sum, at `exp (± 2πix)`, is the value at every rational number `x`.

## Main results

* `VolumeConjecture.ModularityAux.value_sixOne`, `value_sixTwo`, `value_sixThree`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.ModularityAux

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The phase of the sum of `6₂` is integral. -/
theorem hasRootPhase_sixTwo : HasRootPhase Expansion.SixTwo.sumData := fun k => by
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, Expansion.SixTwo.sumData.quad i j * k i * k j +
        ∑ i, Expansion.SixTwo.sumData.lin i * k i = ((-(k 1 * k 2) - k 2 : ℤ) : ℚ) := by
      simp [Expansion.SixTwo.sumData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, Expansion.SixTwo.sumData.linN i * k i = ((2 * k 2 : ℤ) : ℚ) := by
      simp [Expansion.SixTwo.sumData, Fin.sum_univ_three]
    rw [h, Int.floor_intCast]

/-- The phase of the sum of `6₃` is integral, for `c (c + 1)` is even. -/
theorem hasRootPhase_sixThree : HasRootPhase Expansion.SixThree.sumData := fun k => by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 2)
  have ht' : (k 2 : ℚ) * ((k 2 : ℚ) + 1) = t + t := mod_cast ht
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, Expansion.SixThree.sumData.quad i j * k i * k j +
        ∑ i, Expansion.SixThree.sumData.lin i * k i =
          ((t - k 0 * k 1 - k 1 * k 2 - k 1 : ℤ) : ℚ) := by
      simp [Expansion.SixThree.sumData, Fin.sum_univ_three]
      linear_combination (1 / 2 : ℚ) * ht'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, Expansion.SixThree.sumData.linN i * k i =
        ((2 * k 1 - k 2 : ℤ) : ℚ) := by
      simp [Expansion.SixThree.sumData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]

/-- **The values of a closure of the word of `6₁` at the rational numbers.** -/
theorem value_sixOne
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk Canon.SixOne.word)) L₀) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      sumAt sixOneData x.den (exp (2 * π * I * x)) := by
  refine (eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => sumAt sixOneData N z⁻¹)
    (fun N hN => sumAt_inv_mem_rootAlgebra _ hN) (fun N hN => ?_) x).trans ?_
  · change kashaevValue L₀.toSphere N = _
    rw [Expansion.SixOne.kashaevValue_of_isClosure hw hN, ← sum_sixOneData N,
      ← sumAt_root _ hasRootPhase_sixOne (by omega), conj_sumAt, conj_root]
  · simp only [← exp_neg, neg_neg]

/-- **The values of a closure of the word of `6₂` at the rational numbers.** -/
theorem value_sixTwo
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SixTwo.word)) L₀)
    (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      exp (-(2 * π * I * x)) * sumAt Expansion.SixTwo.sumData x.den (exp (2 * π * I * x)) := by
  refine (eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => z * sumAt Expansion.SixTwo.sumData N z⁻¹)
    (fun N hN => mul_mem self_mem_rootAlgebra (sumAt_inv_mem_rootAlgebra _ hN))
    (fun N hN => ?_) x).trans ?_
  · have : NeZero N := ⟨by omega⟩
    change kashaevValue L₀.toSphere N = _
    rw [Expansion.SixTwo.kashaevValue_eq_sum hw, ← sumAt_root _ hasRootPhase_sixTwo (NeZero.ne N),
      conj_sumAt, conj_root]
  · simp only [← exp_neg, neg_neg]

/-- **The values of a closure of the word of `6₃` at the rational numbers.** -/
theorem value_sixThree
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Expansion.SixThree.braidWord)) L₀)
    (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L₀.toSphere x.den) =
      sumAt Expansion.SixThree.sumData x.den (exp (-(2 * π * I * x))) := by
  refine eval₂_ofLink_exp_eq (Knot.Link.IsotopicB.refl _)
    (G := fun N z => sumAt Expansion.SixThree.sumData N z)
    (fun N hN => sumAt_mem_rootAlgebra _ hN self_mem_rootAlgebra) (fun N hN => ?_) x
  have : NeZero N := ⟨by omega⟩
  change kashaevValue L₀.toSphere N = _
  rw [Expansion.SixThree.kashaevValue_of_isClosure hw,
    sumAt_root _ hasRootPhase_sixThree (NeZero.ne N)]

end VolumeConjecture.ModularityAux

end

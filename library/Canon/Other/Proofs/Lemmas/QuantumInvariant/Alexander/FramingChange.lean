import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWeight
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledPlainInvariance

/-!
# The value at `r = 2` over the power of `i` of the linking matrix

On plain isotopic numbered diagrams of one link with any two framings, the renormalised value at
`r = 2` over the power of `i` given by the linking matrix is the same: the twist scalar of `V_α`
is that power for the framing.

## Main result

* `Canon.UnrolledWeightModule.alexanderQuotient_eq_of_plainIsotopic`
-/

noncomputable section

open Complex CategoryTheory

namespace Canon.UnrolledWeightModule

open SlicedTangle RenormalizedInvariant

/-- The linking phases of two matrices that agree off the diagonal differ by the twist scalars to
the differences on the diagonal. -/
theorem exp_linkingPhase_mul {m : ℕ} {M M' : Matrix (Fin m) (Fin m) ℤ}
    (h : ∀ j k, j ≠ k → M' j k = M j k) (α : Fin m → ℂ) :
    exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 * (M' j k : ℂ)) =
      (((∏ j, twistUnits 2 α j ^ M' j j) / ∏ j, twistUnits 2 α j ^ M j j : ℂˣ) : ℂ) *
        exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 * (M j k : ℂ)) := by
  have hdiff : ∀ j k : Fin m, (M' j k : ℂ) =
      M j k + if j = k then (M' j j : ℂ) - M j j else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [h j k hjk, hjk]
  have hθ : ∀ (j : Fin m) (e : ℤ), ((twistUnits 2 α j ^ e : ℂˣ) : ℂ) =
      exp (e * (Real.pi * I / 2 * ((α j * α j - 1) / 2))) := fun j e => by
    rw [Units.val_zpow_eq_zpow_val, twistUnits, Units.val_mk0, twistScalar, qPow, ← exp_int_mul]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [hdiff j k, mul_add, mul_ite, mul_zero]]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_add]
  rw [exp_add, mul_comm, ← Finset.prod_div_distrib, Units.coe_prod, Finset.mul_sum, exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Units.val_div_eq_div_val, hθ, hθ, ← exp_sub]
  congr 1
  ring

/-- **Independence of the framing.** If numbered diagrams of one link with two framings are plain
isotopic, their values over the linking phases agree. -/
theorem alexanderQuotient_eq_of_plainIsotopic {L : Link}
    {φ φ' : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (L.curve i) (φ i)} {hφ' : ∀ i, IsFraming (L.curve i) (φ' i)}
    {d d' : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := ⟨L, φ, hφ⟩) d) (hd' : IsNumberedDiagram (F := ⟨L, φ', hφ'⟩) d')
    (hiso : PlainIsotopic [] [] d.slices d'.slices) {α : Fin L.numComponents → ℂ} {Q Q' : ℂ}
    (hQ : IsTypicalRenormalizedValue 2 (d.colourStrands fun j => highestWeightModule 2 (α j))
      (exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 *
        ((⟨L, φ, hφ⟩ : SpatialFramedLink).linkingMatrix j k : ℂ)) * Q))
    (hQ' : IsTypicalRenormalizedValue 2 (d'.colourStrands fun j => highestWeightModule 2 (α j))
      (exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 *
        ((⟨L, φ', hφ'⟩ : SpatialFramedLink).linkingMatrix j k : ℂ)) * Q')) :
    Q = Q' := by
  have h := isLevelValue_unique isModifiedTrace_typicalTrace (isLevelValue_of_typical hQ')
    ((isLevelValue_of_labelledPlainIsotopic α hiso _).1 (isLevelValue_of_typical hQ))
  rw [hd.selfWeight_eq, hd'.selfWeight_eq, ← mul_assoc] at h
  have hphase := exp_linkingPhase_mul (M := (⟨L, φ, hφ⟩ : SpatialFramedLink).linkingMatrix)
    (M' := (⟨L, φ', hφ'⟩ : SpatialFramedLink).linkingMatrix)
    (fun j k hjk => (dif_neg hjk).trans (dif_neg hjk).symm) α
  simp only [SpatialFramedLink.linkingMatrix, dite_true] at hphase h
  rw [← hphase] at h
  exact (mul_left_cancel₀ (exp_ne_zero _) h).symm

end Canon.UnrolledWeightModule

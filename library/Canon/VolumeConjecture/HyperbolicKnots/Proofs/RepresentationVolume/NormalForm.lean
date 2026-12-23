import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap

/-!
# Two conjugate parabolic elements in normal form

Two conjugate parabolic elements of the group of a hyperbolic manifold that do not commute are
carried to the translation by `1` and to the matrix `!![1, 0; t, 1]` by a change of coordinates.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.exists_conj_normalForm`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint ComplexConjugate

namespace KashaevVolumeConjecture.RepresentationVolume

/-- Matrices with the same isometry and the same trace are equal if the trace is not zero. -/
theorem eq_of_moebius_eq {A B : SL(2, ℂ)} (h : moebius A = moebius B)
    (ht : A.1.trace = B.1.trace) (h0 : B.1.trace ≠ 0) : A = B := by
  rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
  · exact Subtype.ext e
  · rw [e, trace_neg] at ht
    exact (h0 (self_eq_neg.1 ht.symm)).elim

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Two conjugate parabolic elements that do not commute have a normal form.** -/
theorem exists_conj_normalForm (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p) {x y : S.Γ} :
    letI := infinityAction hΓ
    x • p = p → IsConj x y → x * y ≠ y * x → ∃ (K : SL(2, ℂ)) (t : ℂ), t ≠ 0 ∧
      moebius K * x.1 * (moebius K)⁻¹ = moebius (translationMatrix 1) ∧
      moebius K * y.1 * (moebius K)⁻¹ = moebius (parabolicMatrix 0 t) := by
  let _ := infinityAction hΓ
  intro hx hy hxy
  obtain ⟨P, hP⟩ := exists_eq_conj_translation hΓ h hp
  obtain ⟨w, hw⟩ := hP x hx
  obtain ⟨γ, rfl⟩ := isConj_iff.1 hy
  have hw0 : w ≠ 0 := by
    rintro rfl
    refine hxy ?_
    rw [show x = 1 from Subtype.ext (by rw [hw, translation_zero, mul_one, mul_inv_cancel]; rfl)]
    group
  obtain ⟨k, t, ht, hk, hk'⟩ := exists_conj_eq_translation_and_eq_moebius_parabolicMatrix hw0 hw0 hw
    (b := (γ * x * γ⁻¹ : S.Γ)) (h₂ := γ.1 * moebius P)
    (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hw, Subgroup.coe_inv]
      group)
    (fun h => hxy (Subtype.ext h))
  obtain ⟨K, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection k
  · exact ⟨K, t, ht, by rw [hk, moebius_translationMatrix], hk'⟩
  · have key : ∀ z : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        moebius (SpecialLinearGroup.map (starRingEnd ℂ) K) * z *
          (moebius (SpecialLinearGroup.map (starRingEnd ℂ) K))⁻¹ =
        reflection * (moebius K * reflection * z * (moebius K * reflection)⁻¹) * reflection := by
      intro z
      rw [← reflection_mul_moebius_mul_reflection, _root_.mul_inv_rev, _root_.mul_inv_rev,
        _root_.mul_inv_rev, reflection_inv]
      simp only [mul_assoc]
    refine ⟨SpecialLinearGroup.map (starRingEnd ℂ) K, conj t, (map_ne_zero _).2 ht, ?_, ?_⟩
    · rw [key, hk, reflection_mul_translation_mul_reflection, map_one, moebius_translationMatrix]
    · rw [key, hk', reflection_mul_moebius_mul_reflection, map_conj_parabolicMatrix, map_zero]

end KashaevVolumeConjecture.RepresentationVolume

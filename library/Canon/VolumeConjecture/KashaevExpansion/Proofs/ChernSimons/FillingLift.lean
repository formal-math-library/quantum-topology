/-
Lifts to `SL(2, ℂ)` of conjugate groups of isometries, as the fillings need them.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.ParabolicPair

/-!
# Transport of lifts between the two models

A lift to `SL(2, ℂ)` of a group of isometries gives one of every group conjugate into it by an
isometry, orientation reversing or not: a reflection conjugates the entries.

## Main results

* `VolumeConjecture.Expansion.exists_lift_of_conj`: the lift of a conjugate group.
-/

noncomputable section

open Matrix Set
open scoped MatrixGroups ComplexConjugate

namespace VolumeConjecture.Expansion

open Canon.UpperHalfSpace3

open Hyperbolic Hyperbolic.UpperHalfSpace in
/-- **Transport of a lift.**  A group of isometries conjugate, by any isometry of the other model,
to a lifted group lifts to `SL(2, ℂ)`. -/
theorem exists_lift_of_conj
    {G : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} (L : G →* SL(2, ℂ))
    (hL : ∀ e, toIsometryEquiv (L e) = e.1)
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (f : Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)
    (hG : ∀ γ : Γ, f⁻¹ * isometryGroupEquiv γ.1 * f ∈ G) :
    ∃ L' : Γ →* SL(2, ℂ), ∀ γ, moebius (L' γ) = γ.1 := by
  obtain ⟨f, rfl⟩ := isometryGroupEquiv.surjective f
  let φ : Γ →* G := MonoidHom.mk'
    (fun γ => ⟨(isometryGroupEquiv f)⁻¹ * isometryGroupEquiv γ.1 * isometryGroupEquiv f, hG γ⟩)
    fun γ δ => Subtype.ext (by simp [mul_assoc])
  obtain ⟨σ, hσ⟩ : ∃ σ : SL(2, ℂ) →* SL(2, ℂ), ∀ M, f * moebius M * f⁻¹ = moebius (σ M) := by
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
    · exact ⟨(MulAut.conj A).toMonoidHom, fun M => by simp⟩
    · refine ⟨(MulAut.conj A).toMonoidHom.comp (SpecialLinearGroup.map (starRingEnd ℂ)),
        fun M => ?_⟩
      rw [_root_.mul_inv_rev, reflection_inv]
      simp [← reflection_mul_moebius_mul_reflection, mul_assoc]
  refine ⟨σ.comp (L.comp φ), fun γ => isometryGroupEquiv.injective ?_⟩
  rw [MonoidHom.comp_apply, ← hσ, map_mul, map_mul, map_inv, isometryGroupEquiv_moebius,
    MonoidHom.comp_apply, hL]
  simp [φ, mul_assoc]

end VolumeConjecture.Expansion

end

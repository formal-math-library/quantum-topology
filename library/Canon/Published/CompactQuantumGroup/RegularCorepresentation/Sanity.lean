import Canon.Lemmas.Links.CompactQuantumGroup.RegularComul
import Canon.Published.CompactQuantumGroup.RegularCorepresentation
import Canon.StandardForms.CompactQuantumGroup.Slice

/-!
# Tests of the right regular corepresentation

* It is a unitary corepresentation, on every Hilbert space of a GNS map of the Haar state, and its
  coefficients are matrix coefficients in the sense of that notion.
* The coefficient at `Λ y` and `Λ x` is `(h ⊗ id) ((y* ⊗ 1) Δ x)`.  The image of the unit is an
  invariant vector.
* For the functions on a finite group it is the representation by right translations.
-/

noncomputable section

open scoped InnerProductSpace
open CStarMinTensor StandardForms.CompactQuantumGroup CompactMatrixQuantumGroup

universe u

namespace Published.CompactQuantumGroup.RegularCorepresentationSanity

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}
  (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ)

/-- The right regular corepresentation is a unitary corepresentation. -/
theorem isUnitaryCorepresentation :
    IsUnitaryCorepresentation Δ (regularCorepresentation hΔ hΛ) :=
  IsHaarGNSMap.isUnitaryCorepresentation hΔ hΛ

/-- The coefficients are matrix coefficients. -/
theorem isMatrixCoefficient (ξ η : H) :
    IsMatrixCoefficient (regularCorepresentation hΔ hΛ) ξ η (regularCoeff hΔ hΛ ξ η) :=
  IsHaarGNSMap.isMatrixCoefficient_regularCoeff hΔ hΛ ξ η

/-- The image of the unit is an invariant vector. -/
theorem regularCoeff_map_one (ξ : H) :
    regularCoeff hΔ hΛ ξ (Λ 1) = ⟪ξ, Λ 1⟫_ℂ • (1 : A) := by
  rw [IsHaarGNSMap.regularCoeff_map]
  change sliceLeft _ (Δ 1) = _
  rw [map_one, ← tmul_one_one, sliceLeft_tmul]
  rfl

/-- In terms of any slice maps of the Haar state the coefficient at `Λ y` and `Λ x` is
`(h ⊗ id) ((y* ⊗ 1) Δ x)`. -/
theorem regularCoeff_of_isSlicePair {L R : CStarMinTensor A A →L[ℂ] A} (hS : IsSlicePair h L R)
    (x y : A) : regularCoeff hΔ hΛ (Λ y) (Λ x) = R (tmul (star y) 1 * Δ x) := by
  let h' : StrongDual ℂ A := (innerSL ℂ (Λ 1)).comp Λ
  obtain rfl : h'.toLinearMap = h := LinearMap.ext fun a => by
    change ⟪Λ 1, Λ a⟫_ℂ = h a
    rw [hΛ.inner_apply, star_one, one_mul]
  rw [IsHaarGNSMap.regularCoeff_map_map, show R = sliceLeft h' from clm_ext fun a b =>
    (hS.applyLeft a b).trans (sliceLeft_tmul h' a b).symm]

/-! ### Finite groups -/

section Group

open FinitePoints Published.Links.GNSMap

/-- For a finite group the coefficients are those of the representation by right translations. -/
theorem regularCoeff_group {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (hΔ : IsCompactQuantumGroup (comul fun x y : G => x * y))
    (hΛ : IsHaarGNSMap (comul fun x y : G => x * y) (average G).toLinearMap (toL2 G))
    (ξ η : EuclideanSpace ℂ G) (g : G) :
    regularCoeff hΔ hΛ ξ η g = ∑ x, (starRingEnd ℂ) (ξ x) * η (x * g) := by
  obtain ⟨r, -, hr⟩ := exists_toL2_inverse G
  rw [← hr η, IsHaarGNSMap.regularCoeff_map]
  refine (sliceLeft_comul_apply _ _ _ g).trans (Finset.sum_congr rfl fun x _ => ?_)
  change r η (x * g) * ⟪ξ, toL2 G (e x)⟫_ℂ = _
  have h1 : ⟪ξ, toL2 G (e x)⟫_ℂ =
      (starRingEnd ℂ) (ξ x) * ((√(Fintype.card G) : ℝ) : ℂ)⁻¹ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single x]
    · rw [toL2_apply, RCLike.inner_apply]
      simp [e, mul_comm]
    · intro y _ hy
      rw [toL2_apply, RCLike.inner_apply]
      simp [e, hy]
    · simp
  rw [h1, toL2_apply]
  ring

end Group

end Published.CompactQuantumGroup.RegularCorepresentationSanity

end

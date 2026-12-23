import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaDual
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# Normalised values of dual presentations

If a link `T` made of `L'` and the duals of the components of `L` presents the sphere, the
surgery formula of `T` and the deletion of the duals compare the values of `L` and `L'`. The
indices of inertia turn this into the equality of the normalised values, also when the two
linking matrices are singular.

## Main results

* `Canon.SpatialFramedLink.normalizedValue_eq_of_dual`
-/

noncomputable section

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The linking data of a dual presentation turn a value `y'` of `L'` that becomes, times `Δ₊ Δ₋`
for each component of `L`, the normalisation of `T` times a value `y` of `L` into equal normalised
values. -/
theorem SpatialFramedLink.normalizedValue_eq_of_dual (hr : ¬ 4 ∣ r) {L L' T : SpatialFramedLink}
    (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin T.numComponents)
    (hdet : IsUnit T.linkingMatrix.det)
    (h₂ : ∀ i j, T.linkingMatrix (e (.inl i)) (e (.inl j)) = L'.linkingMatrix i j)
    (s : Fin L.numComponents → ℤˣ) (hs : ∀ i j, L.linkingMatrix i j =
      -(s i * s j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j)))
    {y y' : ℂ}
    (h : (deltaPlus r * deltaMinus r) ^ L.numComponents * y' =
      deltaPlus r ^ T.sigmaPos * deltaMinus r ^ T.sigmaNeg * y) :
    L'.normalizedValue r y' = L.normalizedValue r y := by
  obtain ⟨k, -, hL, hp, hn⟩ :=
    IntegralForm.sigPos_sigNeg_eq_add_of_dual T.isSymm_linkingMatrix hdet e h₂ s hs
  rw [Fintype.card_fin] at hL
  change L.sigmaPos + L.sigmaNeg + k = _ at hL
  change T.sigmaPos = L'.sigmaPos + L.sigmaNeg + k at hp
  change T.sigmaNeg = L'.sigmaNeg + L.sigmaPos + k at hn
  have hpos := deltaPlus_ne_zero (r := r) hr
  have hneg := deltaMinus_ne_zero (r := r) hr
  rw [hp, hn, ← hL, mul_pow] at h
  simp only [pow_add] at h
  rw [normalizedValue, normalizedValue, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hpos)
    (pow_ne_zero _ hneg)) (mul_ne_zero (pow_ne_zero _ hpos) (pow_ne_zero _ hneg))]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (L.sigmaNeg + k) hpos)
    (pow_ne_zero (L.sigmaPos + k) hneg)) ?_
  simp only [pow_add]
  linear_combination h

end Canon

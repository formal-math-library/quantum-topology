import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSmoothingTurns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Product
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.SmoothedValue

/-!
# The skein relation of the values of slab bands

Slab bands that are the same outside a chart of the slab and a crossing and its two smoothings
inside have values in the skein relation.

## Main results

* `Canon.QuantumTrace.slabValue_kauffman_of_straight`
-/

noncomputable section

open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {p : E} {ε : ℝ} {K : Set (E × E)} {S : Set E}

/-- The tangle of a straight band with a model in a straight box has the points outside and those
of the model in the box. -/
lemma IsStraightBand.image_tangle_of_isSlabModel (h : IsStraightBand e γ W)
    (hm : IsSlabModel (slabBoxPoint p ε) S K γ W) :
    h.tangle.image = Prod.fst '' K ∪ slabBoxPoint p ε '' (S ∩ Skein.modelBox) := by
  rw [h.image_tangle, hm.framedPoints_eq, image_union, image_image]

namespace QuantumTrace

variable {a₁ l₁ a₂ l₂ : ℕ} {e₁ : Fin a₁ × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E} {e₂ : Fin a₂ × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ₂ W₂ : Fin a₂ ⊕ Fin l₂ → ℝ → E} {R : Type*} [CommRing R] (ω : Rˣ)

/-- **The skein relation of straight bands in one clear box.** -/
theorem slabValue_kauffman_of_straight (h : IsStraightBand e γ W)
    (h₁ : IsStraightBand e₁ γ₁ W₁) (h₂ : IsStraightBand e₂ γ₂ W₂) (hg : h.tangle.IsGeneric)
    (hg₁ : h₁.tangle.IsGeneric) (hg₂ : h₂.tangle.IsGeneric) (hε : 0 < ε) (hK : IsClearBox p ε K)
    (hX : IsSlabModel (slabBoxPoint p ε) Skein.crossingModel K γ W)
    (hA : IsSlabModel (slabBoxPoint p ε) Skein.smoothingModelA K γ₁ W₁)
    (hB : IsSlabModel (slabBoxPoint p ε) Skein.smoothingModelB K γ₂ W₂) :
    slabValue ω e (γ, W) = (smoothingWeight ω true : R) • slabValue ω e₁ (γ₁, W₁) +
      (smoothingWeight ω false : R) • slabValue ω e₂ (γ₂, W₂) := by
  obtain ⟨D, F, hD, hF, hx⟩ := h.exists_code hg
  obtain ⟨D₁, F₁, hD₁, hF₁, hx₁⟩ := h₁.exists_code hg₁
  obtain ⟨D₂, F₂, hD₂, hF₂, hx₂⟩ := h₂.exists_code hg₂
  obtain rfl := turns_eq_of_smoothing h h₁ hg hg₁ hε hK false hX hA hF hF₁
  obtain rfl := turns_eq_of_smoothing h h₂ hg hg₂ hε hK true hX hB hF hF₂
  rw [hx.slabValue_eq ω, hx₁.slabValue_eq ω, hx₂.slabValue_eq ω,
    biangleMatrix_eq_add_of_isProjectionOf ω hD hD₁ hD₂ hε (h.image_tangle_of_isSlabModel hX)
      (h₁.image_tangle_of_isSlabModel hA) (h₂.image_tangle_of_isSlabModel hB)
      (by rintro _ ⟨x, hx, rfl⟩; exact hK x hx),
    smul_add, smul_comm, smul_comm (smoothingWeight ω false : R)]

end QuantumTrace

end Canon

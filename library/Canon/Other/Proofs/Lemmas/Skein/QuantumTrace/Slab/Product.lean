import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeReidemeister
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStackGeneric
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.FramedValue

/-!
# The value of a slab band cut at the middle level

The value of a straight band that consists of the framed points of one band in the lower half of
the slab and of another in the upper half is the product of their values, the lower first.

## Main results

* `Canon.QuantumTrace.slabValue_eq_mul`
-/

noncomputable section

open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m k a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- The points of the tangle of a straight band are those of the band. -/
lemma IsStraightBand.image_tangle (h : IsStraightBand e γ W) :
    h.tangle.image = Prod.fst '' slabFramedPoints γ W := by
  refine subset_antisymm (iUnion_subset fun c => ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨(γ c t, W c t), mem_iUnion.2 ⟨c, t, ?_, rfl⟩, by cases c <;> rfl⟩
    cases c
    exacts [ht, mem_univ t]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c, s, hs, rfl⟩ := h.exists_mem_Icc hq
    obtain ⟨j, hj, e⟩ := Tangle.exists_reduce_eq_add (T := h.tangle) c s
    refine mem_iUnion.2 ⟨c, Tangle.reduce (T := h.tangle) c s, Tangle.reduce_mem_domain
      (by cases c; exacts [hs, mem_univ s]), ?_⟩
    rw [e, h.tangle.curve_add_period hj]
    cases c <;> rfl

namespace QuantumTrace

open Tangle UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- **The value of a cut band.** If a straight band consists of the framed points of `(γ₀, W₀)` in
the lower half of the slab and of `(γ₁, W₁)` in the upper half, its value is the product of their
values. -/
theorem slabValue_eq_mul {a₀ l₀ a₁ l₁ : ℕ} {e₀ : Fin a₀ × Fin 2 ≃ Fin n ⊕ Fin k}
    {γ₀ W₀ : Fin a₀ ⊕ Fin l₀ → ℝ → E} {e₁ : Fin a₁ × Fin 2 ≃ Fin k ⊕ Fin m}
    {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E} (h₀ : IsStraightBand e₀ γ₀ W₀)
    (h₁ : IsStraightBand e₁ γ₁ W₁) (h : IsStraightBand e γ W) (hg₀ : h₀.tangle.IsGeneric)
    (hg₁ : h₁.tangle.IsGeneric)
    (hpts : slabFramedPoints γ W =
      slabHalfPoint 0 '' slabFramedPoints γ₀ W₀ ∪ slabHalfPoint 1 '' slabFramedPoints γ₁ W₁) :
    slabValue ω e (γ, W) = slabValue ω e₀ (γ₀, W₀) * slabValue ω e₁ (γ₁, W₁) := by
  have code : ∀ {p q a l : ℕ} {e : Fin a × Fin 2 ≃ Fin p ⊕ Fin q} {γ W : Fin a ⊕ Fin l → ℝ → E}
      (h : IsStraightBand e γ W), h.tangle.IsGeneric →
      ∃ (D : VirtualTangleDiagram (p + q)) (F : ℤ), D.IsProjectionOf h.tangle ∧
        HasTurns (T := h.tangle) γ W F ∧ slabValue ω e (γ, W) =
          ((curlFactor ω ^ F : Rˣ) : R) • biangleMatrix ω D.toUnorientedVirtualTangleDiagram := by
    intro p q a l e γ W h hg
    obtain ⟨D, F, hD, hF, hx⟩ := h.exists_code hg
    exact ⟨D, F, hD, hF, hx.slabValue_eq ω⟩
  have hg := IsStraightBand.isGeneric_of_halves h₀ h₁ h hg₀ hg₁ hpts
  obtain ⟨D₀, F₀, hD₀, hF₀, e₀'⟩ := code h₀ hg₀
  obtain ⟨D₁, F₁, hD₁, hF₁, e₁'⟩ := code h₁ hg₁
  obtain ⟨D, F, hD, hF, e'⟩ := code h hg
  obtain rfl : F = F₀ + F₁ := hF.unique (hasTurns_of_halves h₀ h₁ h hg₀ hg₁ hg hpts hF₀ hF₁)
  have himage : h.tangle.image = slabHalf 0 '' h₀.tangle.image ∪ slabHalf 1 '' h₁.tangle.image := by
    simp only [h.image_tangle, h₀.image_tangle, h₁.image_tangle, hpts, image_union, image_image]
    rfl
  obtain ⟨X, hX, _, hstack⟩ := hD₀.exists_isStack hD₁ hD himage
  rw [e', e₀', e₁', ← biangleMatrix_eq_of_isIso ω hX,
    biangleMatrix_eq_mul ω hstack hD₀.isPlanar hD₁.isPlanar (hX.isPlanar_iff.2 hD.isPlanar),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, zpow_add, Units.val_mul]

end QuantumTrace

end Canon

import Canon.Lemmas.Links2.PuncturedStrip.Morrey

/-!
# Continuity of Sobolev sections on a strip with boundary punctures

A section of class `W^{1,p}`, `p > 2`, on the strip with boundary punctures is continuous, and its
supremum is at most a constant times its norm, since the geometry of the ends is bounded.

## Main definitions

* `Published2.PuncturedStrip.continuousRepresentative hp`: the continuous representatives, as a
  continuous linear map from the sections of class `W^{1,p}` to the bounded continuous maps.
-/

open scoped BoundedContinuousFunction ENNReal
open MeasureTheory

noncomputable section

namespace Published2.PuncturedStrip

open Morrey

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {P₀ P₁ : Finset ℝ}
  {ρ : ℝ × ℝ → ℝ} {hρ : HasStripLikeEnds P₀ P₁ ρ} {F₀ F₁ : ℝ → Submodule ℝ V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- The **continuous representative** of a section of class `W^{1,p}`, `p > 2`, on the strip with
boundary punctures: the bounded continuous map that agrees with the section almost everywhere.  It
depends linearly and continuously on the section (the Sobolev embedding of Morrey).

See more: standard textbooks -/
def continuousRepresentative (hp : 2 < p) : sections hρ 0 F₀ F₁ p →L[ℝ] domain P₀ P₁ →ᵇ V :=
  LinearMap.mkContinuousOfExistsBound
    { toFun ξ := (exists_representative hp ξ).choose
      map_add' ξ η := by
        refine representative_unique (exists_representative hp (ξ + η)).choose_spec ?_
        filter_upwards [(exists_representative hp ξ).choose_spec,
          (exists_representative hp η).choose_spec, (ae_restrict_iff' measurableSet_domain).1
            (hρ.absolutelyContinuous_area.ae_le (Lp.coeFn_add ξ.1 η.1))]
          with x h₁ h₂ h hx
        rw [BoundedContinuousFunction.add_apply, h₁ hx, h₂ hx]
        exact congrArg Prod.fst (h hx).symm
      map_smul' c ξ := by
        refine representative_unique (exists_representative hp (c • ξ)).choose_spec ?_
        filter_upwards [(exists_representative hp ξ).choose_spec,
          (ae_restrict_iff' measurableSet_domain).1
            (hρ.absolutelyContinuous_area.ae_le (Lp.coeFn_smul c ξ.1))]
          with x h₁ h hx
        rw [RingHom.id_apply, BoundedContinuousFunction.smul_apply, h₁ hx]
        exact congrArg Prod.fst (h hx).symm }
    (by
      obtain ⟨C, h⟩ := exists_boundedContinuousFunction hρ F₀ F₁ hp
      refine ⟨C, fun ξ => ?_⟩
      obtain ⟨u, hu, hC⟩ := h ξ
      exact (congrArg norm (representative_unique (exists_representative hp ξ).choose_spec
        hu)).trans_le hC)

end Published2.PuncturedStrip

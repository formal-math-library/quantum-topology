import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsCobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# Pants exist for all degrees

The round pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_(k+l)` are pants.

## Main results

* `Canon.RoundPants.isPants_cobordism`, `Canon.DecoratedCobordism.exists_isPants_degrees`.
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff

namespace Canon

open DecoratedSurface (gradingSphere)

namespace RoundPants

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The list of the present arcs begins with the three arcs between spheres. -/
theorem three_le_length_slots : 3 ≤ (slots k l).length := by
  rw [length_slots]; omega

/-- The round pants are pants. -/
theorem isPants_cobordism :
    DecoratedCobordism.IsPants k l (cobordism k l r) := by
  have h3 := three_le_length_slots k l
  refine ⟨rfl, rfl, rfl, rfl, length_slots k l, ⟨sum_line_indices k l r, fun _ ↦ rfl⟩,
    fun _ _ _ h ↦ exists_endpoint_swap k l r h, domain.val,
    ⟨domain.contMDiff_val, domain.val_injective,
      fun x ↦ (domain.bijective_differential_val x).1,
      domain.isOrientationPreserving_val, domain.range_val,
      fun _ hx ↦ val_image k l r hx, band_planar k l r,
      pathValue_eq_zero k l r⟩,
    val_inFace_inl, val_inFace_inr, val_outFace, ?_, ?_, ?_⟩
  all_goals obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, c₀, c₁⟩ := core_endpoints (offset k l)
  · exact ⟨⟨0, lt_of_lt_of_le (by norm_num) h3⟩, (val_band (offset_mem k l) (by simp)).trans a₀,
      (val_band (offset_mem k l) (by simp)).trans a₁⟩
  · exact ⟨⟨1, lt_of_lt_of_le (by norm_num) h3⟩, (val_band (offset_mem k l) (by simp)).trans b₀,
      (val_band (offset_mem k l) (by simp)).trans b₁⟩
  · exact ⟨⟨2, lt_of_lt_of_le (by norm_num) h3⟩, (val_band (offset_mem k l) (by simp)).trans c₀,
      (val_band (offset_mem k l) (by simp)).trans c₁⟩

end RoundPants

/-- There are pants from any two spheres to the sphere of the sum of their degrees. -/
theorem DecoratedCobordism.exists_isPants_degrees (r : ℕ) [r.AtLeastTwo] (k l n : ℤ)
    (h : n = k + l) :
    ∃ Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n), Q.IsPants k l := by
  subst h
  exact ⟨_, RoundPants.isPants_cobordism k l r⟩

end Canon

end

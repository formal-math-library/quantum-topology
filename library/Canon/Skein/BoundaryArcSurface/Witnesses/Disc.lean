/-
Arcs of the boundary circle of the closed disc as boundary arcs of marked surfaces.
-/
import Canon.Skein.BoundaryEdgeSurface.Witnesses.DiscCharts

/-!
# Arcs of the boundary circle of the closed disc

The boundary circle of the closed disc, less one point, is parametrised by the real line
(`Skein.MarkedDisc.bdPt`), counterclockwise, and `Skein.MarkedDisc.edgeParam u₀ u₁` is the affine
parametrisation by the unit interval of the arc from the parameter `u₀` to the parameter `u₁`.
This file collects what is needed to use these arcs as boundary arcs of marked surfaces.

## Main statements

* `Skein.MarkedDisc.exists_chart_edgeParam`: the arc `edgeParam u₀ u₁` in the chart of the disc
  given by the Möbius map.
* `Skein.MarkedDisc.isEmbedding_domRestrict_edgeParam`: its restriction to the open interval is
  an embedding.
* `Skein.MarkedDisc.edgeParam_eq_iff`: the arc determines its two parameters.
* `Skein.MarkedDisc.disjoint_image_Ioo_edgeParam`: the interiors of two arcs are disjoint when
  the first ends before the second begins.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace MarkedDisc

open Manifold HalfPlaneBoundary

/-- The arc `edgeParam u₀ u₁` of the boundary circle in the chart of the disc given by the
Möbius map: it is the curve `t ↦ ψ (0, -g t)` for the affine function `g` with the constant
derivative `u₁ - u₀`. -/
theorem exists_chart_edgeParam (u₀ u₁ : ℝ) :
    ∃ (ψ : EuclideanHalfSpace 2 → ClosedBall 2) (g : ℝ → ℝ),
      IsOrientedHalfDisc (ClosedBall.orientation 2) ψ ∧ ContDiff ℝ ∞ g ∧
        (∀ s, deriv g s = u₁ - u₀) ∧
          ∀ t : unitInterval, edgeParam u₀ u₁ t = ψ ⟨!₂[0, -g t], by simp⟩ := by
  refine ⟨moebius, fun s => u₀ + s * (u₁ - u₀), isOrientedHalfDisc_moebius, ?_, fun s => ?_,
    fun t => rfl⟩
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · have h : HasDerivAt (fun s : ℝ => u₀ + s * (u₁ - u₀)) (1 * (u₁ - u₀)) s :=
      ((hasDerivAt_id s).mul_const (u₁ - u₀)).const_add u₀
    rw [h.deriv, one_mul]

/-- The arc `edgeParam u₀ u₁` is continuous. -/
theorem continuous_edgeParam (u₀ u₁ : ℝ) : Continuous (edgeParam u₀ u₁) :=
  continuous_bdPt.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))

/-- For `u₀ ≠ u₁` the arc `edgeParam u₀ u₁` is injective. -/
theorem injective_edgeParam {u₀ u₁ : ℝ} (h : u₀ ≠ u₁) : Function.Injective (edgeParam u₀ u₁) := by
  intro t t' e
  have h1 : u₀ + t * (u₁ - u₀) = u₀ + t' * (u₁ - u₀) := injective_bdPt e
  have h2 : (t : ℝ) = t' := mul_right_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel h1)
  exact Subtype.ext h2

/-- For `u₀ ≠ u₁` the restriction of the arc `edgeParam u₀ u₁` to the open interval is an
embedding. -/
theorem isEmbedding_domRestrict_edgeParam {u₀ u₁ : ℝ} (h : u₀ ≠ u₁) :
    Topology.IsEmbedding ((Ioo (0 : unitInterval) 1).domRestrict (edgeParam u₀ u₁)) :=
  ((continuous_edgeParam u₀ u₁).isClosedEmbedding (injective_edgeParam h)).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal

/-- The arc `edgeParam u₀ u₁` determines its two parameters. -/
theorem edgeParam_eq_iff {u₀ u₁ v₀ v₁ : ℝ} :
    edgeParam u₀ u₁ = edgeParam v₀ v₁ ↔ u₀ = v₀ ∧ u₁ = v₁ := by
  constructor
  · intro e
    have h0 : u₀ + ((0 : unitInterval) : ℝ) * (u₁ - u₀) =
        v₀ + ((0 : unitInterval) : ℝ) * (v₁ - v₀) := injective_bdPt (congrFun e 0)
    have h1 : u₀ + ((1 : unitInterval) : ℝ) * (u₁ - u₀) =
        v₀ + ((1 : unitInterval) : ℝ) * (v₁ - v₀) := injective_bdPt (congrFun e 1)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, add_zero, one_mul] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The interior of the arc `edgeParam u₀ u₁`, for `u₀ < u₁`, consists of the points of the
circle with a parameter strictly between `u₀` and `u₁`. -/
theorem image_Ioo_edgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    edgeParam u₀ u₁ '' Ioo (0 : unitInterval) 1 = bdPt '' Ioo u₀ u₁ := by
  have hd : 0 < u₁ - u₀ := sub_pos.2 h
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : (0 : ℝ) < t := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have h0 : 0 < (u - u₀) / (u₁ - u₀) := div_pos (by linarith [hu.1]) hd
    have h1 : (u - u₀) / (u₁ - u₀) < 1 := (div_lt_one hd).2 (by linarith [hu.2])
    refine ⟨⟨(u - u₀) / (u₁ - u₀), h0.le, h1.le⟩, ⟨h0, h1⟩, ?_⟩
    change bdPt (u₀ + (u - u₀) / (u₁ - u₀) * (u₁ - u₀)) = bdPt u
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- The interiors of two arcs of the boundary circle are disjoint when the interval of
parameters of the first ends before that of the second begins; the two arcs may have an end
point in common. -/
theorem disjoint_image_Ioo_edgeParam {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (h : u₁ ≤ v₀) :
    Disjoint (edgeParam u₀ u₁ '' Ioo (0 : unitInterval) 1)
      (edgeParam v₀ v₁ '' Ioo (0 : unitInterval) 1) := by
  rw [image_Ioo_edgeParam hu, image_Ioo_edgeParam hv, Set.disjoint_left]
  rintro _ ⟨u, hu', rfl⟩ ⟨v, hv', e⟩
  have := injective_bdPt e
  linarith [hu'.2, hv'.1]

end MarkedDisc

end Skein

/-
Tests for the labels of levels of two sweepouts.
-/
import Canon.Lemmas.Links2.CylinderPlane
import Canon.Lemmas.Surface.IntersectionValues
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Published2.BoundingDiscs.Sanity
import Canon.Published2.SweepoutLabel

/-!
# Tests for the labels of levels of two sweepouts

* The round cylinder and a plane across it have the label of the inside of the cylinder, and not
  that of the outside; a plane beside it gives no label.
* A level that is a sphere has no label, and a level has no label with itself.
* For a level that is the boundary of the piece `{f ≤ s}`, the label `{f < s}` is given by the
  essential discs of the piece with boundary on the other level.
-/

namespace Published2.SweepoutLabelSanity

open BoundingDiscs HopfDiscs Manifold3 Manifold3.WeakReducibilityTest
open Set Metric Topology
open scoped Manifold ContDiff

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f g : M → ℝ} {s t : ℝ} {U : Set M}

/-- A curve that bounds a smooth disc is not empty. -/
theorem nonempty_of_boundsDiscIn {C : Set M} (h : BoundsDiscIn U C) : C.Nonempty := by
  obtain ⟨D, ⟨f, -, -, -, -, rfl⟩, -⟩ := h
  exact ⟨_, mem_image_of_mem f (mem_sphere_zero_iff_norm.2 norm_one)⟩

/-- Non-example: a level has no label with a level of the same function. -/
theorem not_hasSweepoutLabel_self : ¬ HasSweepoutLabel f f s t U := by
  rintro ⟨h, C, hC, hU, -⟩
  obtain ⟨x, hx⟩ := nonempty_of_boundsDiscIn hU
  obtain ⟨hd, hsurj⟩ := h x trivial (Prod.ext (hC hx).1 (hC hx).2)
  obtain ⟨v, hv⟩ := hsurj ((0, 1) : ℝ × ℝ)
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp x hd.hasMFDerivAt
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.comp x hd.hasMFDerivAt
  have h3 := congrArg (fun L => L v) (hasMFDerivAt_unique h1 h2)
  have h4 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, f x)) x v : ℝ × ℝ).1 =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, f x)) x v : ℝ × ℝ).2 := h3
  rw [hv] at h4
  exact zero_ne_one h4

/-- Link with essential discs: if the level `f = s` is the boundary of the piece `f ≤ s`, the label
`f < s` is given by the essential discs of the piece with boundary on the level `g = t`. -/
theorem hasSweepoutLabel_iff_isEssentialDiscIn (hf : frontier {x | f x ≤ s} = f ⁻¹' {s}) :
    HasSweepoutLabel f g s t {x | f x < s} ↔
      Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (f x, g x)) (s, t) univ ∧
        ∃ D, IsEssentialDiscIn {x | f x ≤ s} D ∧ ∀ x ∈ D, f x = s → g x = t := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨C, hC, ⟨D, hD, hDC⟩, hess⟩
    have hCD : D ∩ f ⁻¹' {s} = C := by
      refine subset_antisymm (fun x hx => by_contra fun h => ?_) fun x hx =>
        ⟨BoundingDiscsTests.subset_disc hD hx, (hC hx).1⟩
      exact (hDC ⟨hx.1, h⟩ : f x < s).ne hx.2
    refine ⟨D, ⟨by rwa [hf, hCD], fun x hx => ?_, ?_⟩, fun x hx hs => (hC (hCD.subset ⟨hx, hs⟩)).2⟩
    · by_cases h : x ∈ C
      · exact (hC h).1.le
      · exact le_of_lt (show f x < s from hDC ⟨hx, h⟩)
    · rw [hf]
      convert hess using 2
      ext x
      exact ⟨fun h => hCD.subset ⟨h, x.2⟩, fun h => BoundingDiscsTests.subset_disc hD h⟩
  · rintro ⟨D, ⟨hD, hDs, hess⟩, hg⟩
    rw [hf] at hD hess
    refine ⟨D ∩ f ⁻¹' {s}, fun x hx => ⟨hx.2, hg x hx.1 hx.2⟩, ⟨D, hD, fun x hx =>
      lt_of_le_of_ne (hDs hx.1) fun h => hx.2 ⟨hx.1, h⟩⟩, ?_⟩
    convert hess using 2
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

end General

/-- Non-example: a level that is a round sphere has no label, as its curves bound discs in it. -/
theorem not_hasSweepoutLabel_sphere (g : E3 → ℝ) (t : ℝ) (U : Set E3) :
    ¬ HasSweepoutLabel (fun q : E3 => ‖q‖ ^ 2) g 1 t U := by
  rintro ⟨-, C, hC, hU, hess⟩
  have hP : (fun q : E3 => ‖q‖ ^ 2) ⁻¹' {1} = sphere 0 1 := by
    ext q
    rw [mem_preimage, mem_sphere_zero_iff_norm]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero
  rw [hP] at hess
  have hs := isSimpleClosedCurve_of_boundsDiscIn hU fun x hx => hP.subset (hC hx).1
  exact hess hs.boundsDisk_sphere

/-- Example: the round cylinder and a horizontal plane have the label of the inside of the
cylinder. -/
theorem hasSweepoutLabel_cylinder : HasSweepoutLabel radial height 1 0 {q | radial q < 1} :=
  ⟨isRegularValueOn_radial_height 0, flat 0 0 '' sphere 0 1, flat_image_sphere.le,
    boundsDiscIn_inside, not_boundsDisk_cylinder⟩

/-- Non-example: the round cylinder and a horizontal plane do not have the label of the outside of
the cylinder. -/
theorem not_hasSweepoutLabel_outside : ¬ HasSweepoutLabel radial height 1 0 {q | 1 < radial q} := by
  rintro ⟨-, C, hC, hU, -⟩
  let e : ↥(radial ⁻¹' {1} ∩ height ⁻¹' {0}) ≃ₜ Circle :=
    { toFun x := ⟨shadow 0 x, (radial_preimage.trans (frontier_cylinder 0).2).subset x.2.1⟩
      invFun u := ⟨flat 0 0 u, flat_image_sphere.subset (mem_image_of_mem _ u.2)⟩
      left_inv x := by
        obtain ⟨z, -, hx⟩ := flat_image_sphere.superset x.2
        refine Subtype.ext ?_
        change flat 0 0 (shadow 0 (x : E3)) = x
        rw [← hx, shadow_flat]
      right_inv u := Circle.ext (shadow_flat u)
      continuous_toFun := ((continuous_shadow 0).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((flat_spec 0 0).1.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hu := ((isSimpleClosedCurve_of_boundsDiscIn hU hC).image e.isEmbedding).eq_univ_of_circle
  have hCK : C = flat 0 0 '' sphere 0 1 := by
    refine subset_antisymm (hC.trans flat_image_sphere.superset) fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := hu.superset (mem_univ (e ⟨x, flat_image_sphere.subset hx⟩))
    have h : (y : E3) = x := congrArg Subtype.val (e.injective hyx)
    exact h ▸ hy
  obtain ⟨D, hD, hDU⟩ := hCK ▸ hU
  refine BoundingDiscsTests.not_boundsDiscIn_outside 0 ⟨D, hD, fun q hq h => ?_⟩
  have h1 : 1 < q 0 ^ 2 + q 1 ^ 2 := hDU hq
  have h2 : (q 0 - 0) ^ 2 + q 1 ^ 2 ≤ 1 := h
  rw [sub_zero] at h2
  exact h1.not_ge h2

/-- Non-example: the round cylinder has no label with itself. -/
theorem not_hasSweepoutLabel_radial : ¬ HasSweepoutLabel radial radial 1 1 {q | radial q < 1} :=
  not_hasSweepoutLabel_self

/-- Non-example: the round cylinder has no label with a plane beside it, as they do not meet. -/
theorem not_hasSweepoutLabel_beside (U : Set E3) :
    ¬ HasSweepoutLabel radial (fun q : E3 => q 0) 1 2 U := by
  rintro ⟨-, C, hC, hU, -⟩
  obtain ⟨q, hq⟩ := nonempty_of_boundsDiscIn hU
  have h1 : q 0 ^ 2 + q 1 ^ 2 = 1 := (hC hq).1
  have h2 : q 0 = 2 := (hC hq).2
  rw [h2] at h1
  nlinarith [sq_nonneg (q 1)]

end Published2.SweepoutLabelSanity

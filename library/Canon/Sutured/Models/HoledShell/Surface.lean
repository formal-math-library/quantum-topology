/-
The equator of the holed shell, parametrised by the holed plane.
-/
import Canon.Sutured.Models.HoledShell.Flow
import Canon.Sutured.Models.HoledShell.Regions

/-!
# The equatorial surface of the holed shell

In the coordinates of the equatorial annulus of the shell the removed ball cuts the disc of radius
`1/8` about `1` out of the punctured plane.  The interior of the equator of the holed shell is so
the holed plane; it is oriented with the fields as positive normals, and going out of any of its
three ends one comes to one of the three spheres.

## Main definitions and results

* `Sutured.HoledShell.Plane`, `Sutured.HoledShell.inclusion`: the surface.
* `Sutured.HoledShell.range_inclusion`, `Sutured.HoledShell.positive_inclusion`.
* `Sutured.HoledShell.closure_meets_boundary`: sets that go out of an end reach the boundary.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial equatorPoint)

attribute [local instance] finrank_real_complex_fact'

/-- The holed plane, as an open set. -/
def planeOpens : TopologicalSpace.Opens ℂ := ⟨holedPlane, isOpen_holedPlane⟩

/-- The holed plane, as a Riemann surface. -/
abbrev Plane : Type := planeOpens

theorem Plane.ne_zero (w : Plane) : (w : ℂ) ≠ 0 := w.2.1

/-- A point of the holed plane as a point of the equatorial annulus of the shell. -/
def toEquator (w : Plane) : Shell.Equator := ⟨w, w.ne_zero⟩

/-- The coordinates of a point of the equator. -/
def planeLift (w : ℂ) : Space := !₂[4 * (w.re - 1), 4 * w.im, 0]

theorem norm_planeLift (w : ℂ) : ‖planeLift w‖ = 4 * ‖w - 1‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [planeLift]
  ring

theorem point_planeLift {w : ℂ} (hw : 0 < w.re) :
    planeLift w ∈ box ∧ point (planeLift w) = equatorPoint w := by
  have hp : planeOf (planeLift w) = w := by
    apply Complex.ext <;> simp [planeOf, planeLift]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show -4 < planeLift w 0
    simp [planeLift]
    linarith
  · simp [planeLift]
  · rw [point, hp]
    simp [planeLift]

theorem re_pos_of_mem_domain {w : ℂ} (hw : w ≠ 0) (h : equatorPoint w ∈ domain) : 0 < w.re := by
  have h0 : 0 < equatorPoint w 0 := h.1
  simp [Shell.equatorPoint, Shell.flat_apply] at h0
  exact pos_of_mul_pos_right h0 (Shell.stretch_pos (Complex.normSq_pos.2 hw)).le

theorem margin_equatorPoint_pos {w : ℂ} (hw : w ∈ holedPlane) :
    0 < margin (equatorPoint w) := by
  refine margin_of_far fun h => ?_
  obtain ⟨hb, he⟩ := point_planeLift (re_pos_of_mem_domain hw.1 h)
  rw [← he, coord_point hb, norm_planeLift]
  linarith [hw.2]

theorem equatorPoint_mem_carrier {w : ℂ} (hw : w ∈ holedPlane) : equatorPoint w ∈ carrier :=
  mem_carrier_iff.2 ⟨Shell.equatorPoint_mem hw.1, (margin_equatorPoint_pos hw).le⟩

/-- The equatorial surface in the holed shell. -/
def inclusion (w : Plane) : HoledShell := mk (equatorPoint w) (equatorPoint_mem_carrier w.2)

theorem val_inclusion (w : Plane) : (inclusion w).val = equatorPoint w := rfl

theorem inclusion_mem_interior (w : Plane) : inclusion w ∈ (𝓡∂ 3).interior HoledShell :=
  (mem_interior_iff _).2 ⟨(sq_lt_one_iff_abs_lt_one _).2
    (abs_lt.2 (Shell.level_equatorPoint_mem w.ne_zero)), margin_equatorPoint_pos w.2⟩

theorem axial_inclusion (w : Plane) : axial (inclusion w).val = 0 :=
  Shell.axial_equator (toEquator w)

theorem isEmbedding_inclusion : Topology.IsEmbedding inclusion := by
  have h : Topology.IsEmbedding toEquator :=
    Topology.IsEmbedding.inclusion (s := holedPlane) (t := {0}ᶜ) fun _ hw => hw.1
  have h' := (Shell.isEmbedding_val.comp (Shell.isEmbedding_equator.comp h))
  exact h'.codRestrict carrier fun w => equatorPoint_mem_carrier w.2

theorem contMDiff_inclusion : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ inclusion :=
  contMDiff_mk fun w => ((Shell.contDiffAt_equatorPoint w.ne_zero).contMDiffAt).comp w
    contMDiff_subtype_val.contMDiffAt

theorem mvfderiv_val_inclusion (w : Plane) (v : ℂ) :
    mvfderiv (𝓡∂ 3) val (inclusion w) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w v) =
      fderiv ℝ equatorPoint (w : ℂ) v := by
  have h1 := mvfderiv_comp_mfderiv ((contMDiff_val (inclusion w)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion w).mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (equatorPoint ∘ (Subtype.val : Plane → ℂ)) w =
      fderiv ℝ equatorPoint (w : ℂ) := by
    rw [mfderiv_comp w ((Shell.contDiffAt_equatorPoint w.ne_zero).differentiableAt
        (by simp)).mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_id _
  exact (congrArg (fun L => L v) h1).symm.trans (congrArg (fun L => L v) h2)

theorem injective_mfderiv_inclusion (w : Plane) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w) := by
  intro (u : ℂ) (v : ℂ) h
  refine Shell.injective_mfderiv_equator (toEquator w)
    ((Shell.bijective_mvfderiv_val _).1 ?_)
  rw [Shell.mvfderiv_val_equator, Shell.mvfderiv_val_equator]
  show fderiv ℝ equatorPoint (w : ℂ) u = fderiv ℝ equatorPoint (w : ℂ) v
  rw [← mvfderiv_val_inclusion, ← mvfderiv_val_inclusion]
  exact congrArg _ h

/-- At a point of the equatorial plane the derivative of the axial coordinate is the vertical
component, scaled. -/
theorem fderiv_axial_of_axial_eq_zero {x : Space} (hx : x ≠ 0) (hz : axial x = 0) (F : Space) :
    fderiv ℝ axial x F = F 2 / ‖x‖ := by
  have h2 : x 2 = 0 := by
    simpa [axial, Shell.dirCoord, hx] using hz
  have hp := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hn := ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx) (n := 1)).differentiableAt
    (by simp)
  have h : HasFDerivAt axial _ x := (hp.mul hn.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [axial, Shell.dirCoord, div_eq_mul_inv])
  rw [h.fderiv]
  simp [h2, div_eq_inv_mul]

/-- The fields are positive normals of the equator. -/
theorem positive_inclusion (P : Twists) (w : Plane) :
    IsPositiveFrame orientation (inclusion w)
      ![field P (inclusion w), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w Complex.I] := by
  refine isPositiveFrame_of_det_pos _ ?_
  set F := spaceField P (inclusion w).val
  have hF : 0 < F 2 := by
    have h := fderiv_axial_spaceField_pos P (axial_inclusion w)
    rw [fderiv_axial_of_axial_eq_zero (val_ne_zero _) (axial_inclusion w)] at h
    exact (div_pos_iff_of_pos_right (norm_pos_iff.2 (val_ne_zero _))).1 h
  have e : (fun i => mvfderiv (𝓡∂ 3) val (inclusion w)
      (![field P (inclusion w), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion w Complex.I] i)) =
      ![F, fderiv ℝ equatorPoint (w : ℂ) 1, fderiv ℝ equatorPoint (w : ℂ) Complex.I] := by
    funext i
    fin_cases i
    exacts [mvfderiv_vector _ _, mvfderiv_val_inclusion w 1, mvfderiv_val_inclusion w Complex.I]
  rw [e]
  exact Shell.det_equatorPoint_pos w.ne_zero hF

/-- The surface is the zero level of the height in the interior. -/
theorem range_inclusion :
    range inclusion = {q | q ∈ (𝓡∂ 3).interior HoledShell ∧ height q = 0} := by
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨inclusion_mem_interior w, (height_eq_zero_iff _).2 (axial_inclusion w)⟩
  obtain ⟨hi, hh⟩ := hp
  obtain ⟨hl, hm⟩ := (mem_interior_iff p).1 hi
  set q := Shell.mk p.val (val_mem_shell p)
  have hq : q ∈ range Shell.equator := by
    rw [Shell.range_equator]
    exact ⟨(Shell.mem_interior_iff q).2 (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hl)),
      (Shell.height_eq_zero_iff q).2 ((height_eq_zero_iff p).1 hh)⟩
  obtain ⟨w, hw⟩ := hq
  have he : equatorPoint (w : ℂ) = p.val := congrArg Shell.val hw
  have hfar : 1 / 8 < ‖(w : ℂ) - 1‖ := by
    by_contra hn
    rw [not_lt] at hn
    have hre : 0 < (w : ℂ).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm ((w : ℂ) - 1)).trans hn)).1
      simp at this
      linarith
    obtain ⟨hb, hpt⟩ := point_planeLift hre
    rw [← he, ← hpt, margin_point hb, chartMargin_of_le (by rw [norm_planeLift]; linarith),
      norm_planeLift] at hm
    nlinarith [norm_nonneg ((w : ℂ) - 1)]
  exact ⟨⟨w, w.ne_zero, hfar⟩, ext he⟩

/-- A limit in space of points of the surface, at level `± 1` or on the removed sphere, is a
point of the boundary in the closure of the surface. -/
theorem closure_meets_boundary_of_tendsto {A : Set Plane} {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → ℂ} {x : Space} (hx : Tendsto (fun t => equatorPoint (g t)) l (𝓝 x))
    (hA : ∀ᶠ t in l, ∃ w ∈ A, (w : ℂ) = g t) (hb : level x ^ 2 = 1 ∨ margin x = 0) :
    (closure (inclusion '' A) ∩ (𝓡∂ 3).boundary HoledShell).Nonempty := by
  have hc : x ∈ carrier := by
    refine (isClosed_le continuous_const contDiff_gauge.continuous).mem_of_tendsto hx
      (hA.mono ?_)
    rintro t ⟨w, -, hw⟩
    rw [← hw]
    exact equatorPoint_mem_carrier w.2
  refine ⟨mk x hc, ?_, (mem_boundary_iff _).2 hb⟩
  rw [isEmbedding_val.closure_eq_preimage_closure_image, mem_preimage, val_mk]
  exact mem_closure_of_tendsto hx (hA.mono fun t ⟨w, hw, he⟩ =>
    ⟨inclusion w, mem_image_of_mem _ hw, by rw [val_inclusion, he]⟩)

/-- A component, in a set containing the end zones, that meets an end zone reaches the
boundary. -/
theorem closure_meets_boundary {U : Set Plane} {p q : Plane}
    (hq : q ∈ connectedComponentIn U p) (he : (q : ℂ) ∈ endZone)
    (hU : ∀ w : Plane, (w : ℂ) ∈ endZone → w ∈ U) :
    (closure (inclusion '' connectedComponentIn U p) ∩ (𝓡∂ 3).boundary HoledShell).Nonempty := by
  -- a path from `q` within the zone lies in the component
  have key : ∀ {g : ℝ → ℂ} {s : Set ℝ}, IsPreconnected s → ContinuousOn g s →
      (∀ t ∈ s, g t ∈ holedPlane ∩ endZone) → (∃ t ∈ s, g t = q) →
        ∀ t ∈ s, ∃ w ∈ connectedComponentIn U p, (w : ℂ) = g t := by
    intro g s hs hg hgz hgq t ht
    obtain ⟨t₀, ht₀, hq₀⟩ := hgq
    set K : Set Plane := Subtype.val ⁻¹' (g '' s)
    have hK : IsPreconnected K := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have hrange : g '' s ⊆ range (Subtype.val : Plane → ℂ) := by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨⟨g r, (hgz r hr).1⟩, rfl⟩
      have he' := image_preimage_eq_of_subset hrange
      exact he'.symm ▸ hs.image g hg
    have hsub : K ⊆ connectedComponentIn U q := hK.subset_connectedComponentIn ⟨t₀, ht₀, hq₀⟩
      fun w ⟨r, hr, hw⟩ => hU w (hw ▸ (hgz r hr).2)
    rw [← connectedComponentIn_eq hq] at hsub
    exact ⟨⟨g t, (hgz t ht).1⟩, hsub ⟨t, ht, rfl⟩, rfl⟩
  have hq0 := norm_pos_iff.2 q.ne_zero
  -- the ray through `q`
  obtain ⟨u, hu⟩ : ∃ u : Circle, (q : ℂ) = Real.exp (Real.log ‖(q : ℂ)‖) • (u : ℂ) := by
    refine ⟨⟨(q : ℂ) / (‖(q : ℂ)‖ : ℂ), by
      simp [Submonoid.unitSphere, hq0.ne']⟩, ?_⟩
    rw [Real.exp_log hq0, Complex.real_smul]
    exact (mul_div_cancel₀ _ (by exact_mod_cast hq0.ne')).symm
  have hn : ∀ t : ℝ, ‖Real.exp t • (u : ℂ)‖ = Real.exp t := fun t => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
  have hc : ∀ s : Set ℝ, ContinuousOn (fun t : ℝ => Real.exp t • (u : ℂ)) s := fun s =>
    (Real.continuous_exp.smul continuous_const).continuousOn
  have hs : ∀ (j : Fin 2) (z : Circle), level (Shell.collar j (z, 0)).val ^ 2 = 1 := fun j z =>
    sq_eq_one_iff.2 ((Shell.mem_boundary_iff _).1 (Shell.collar_mem_boundary j (z, 0)))
  rcases he with h | h | h
  · refine closure_meets_boundary_of_tendsto (l := atBot) (g := fun t => Real.exp t • (u : ℂ))
      ((Shell.continuous_val.tendsto _).comp (Shell.tendsto_equatorRay_atBot u))
      ((eventually_le_atBot (Real.log ‖(q : ℂ)‖)).mono fun t ht =>
        key isPreconnected_Iic (hc _) (fun r hr => ?_) ⟨_, self_mem_Iic, hu.symm⟩ t ht)
      (Or.inl (hs 1 u⁻¹))
    have hr' : ‖Real.exp r • (u : ℂ)‖ < 1 / 8 := by
      rw [hn]
      exact ((Real.le_log_iff_exp_le hq0).1 hr).trans_lt h
    refine ⟨⟨smul_ne_zero (Real.exp_pos r).ne' (Circle.coe_ne_zero u), ?_⟩, Or.inl hr'⟩
    have := norm_sub_norm_le (1 : ℂ) (Real.exp r • (u : ℂ))
    rw [norm_one, norm_sub_rev] at this
    linarith
  · refine closure_meets_boundary_of_tendsto (l := atTop) (g := fun t => Real.exp t • (u : ℂ))
      ((Shell.continuous_val.tendsto _).comp (Shell.tendsto_equatorRay_atTop u))
      ((eventually_ge_atTop (Real.log ‖(q : ℂ)‖)).mono fun t ht =>
        key isPreconnected_Ici (hc _) (fun r hr => ?_) ⟨_, self_mem_Ici, hu.symm⟩ t ht)
      (Or.inl (hs 0 u))
    have hr' : 8 < ‖Real.exp r • (u : ℂ)‖ := by
      rw [hn]
      exact h.trans_le ((Real.log_le_iff_le_exp hq0).1 hr)
    refine ⟨⟨smul_ne_zero (Real.exp_pos r).ne' (Circle.coe_ne_zero u), ?_⟩, Or.inr (Or.inl hr')⟩
    have := norm_sub_norm_le (Real.exp r • (u : ℂ)) 1
    rw [norm_one] at this
    linarith
  · set d := ‖(q : ℂ) - 1‖
    have hd : 1 / 8 < d := q.2.2
    set g := fun r : ℝ => 1 + (r / d) • ((q : ℂ) - 1)
    have hg : ∀ r, 0 ≤ r → ‖g r - 1‖ = r := fun r hr => by
      rw [show g r - 1 = (r / d) • ((q : ℂ) - 1) by simp [g], norm_smul,
        Real.norm_of_nonneg (div_nonneg hr (norm_nonneg _)), div_mul_cancel₀ _ (by linarith)]
    have hgc : Continuous g := by fun_prop
    have hre : 0 < (g (1 / 8)).re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm (g (1 / 8) - 1)).trans_eq
        (hg _ (by norm_num)))).1
      simp at this
      linarith
    obtain ⟨hb, hpt⟩ := point_planeLift hre
    refine closure_meets_boundary_of_tendsto (l := 𝓝[>] (1 / 8 : ℝ)) (g := g)
      (((Shell.contDiffAt_equatorPoint (fun h0 => by rw [h0] at hre; exact lt_irrefl _ hre)).continuousAt.tendsto.comp
        (hgc.tendsto _)).mono_left nhdsWithin_le_nhds)
      (mem_of_superset (Ioc_mem_nhdsGT hd) fun r hr =>
        key isPreconnected_Ioc hgc.continuousOn (fun s hs' => ?_)
          ⟨d, right_mem_Ioc.2 hd, by simp only [g, div_self (show d ≠ 0 by linarith), one_smul, add_sub_cancel]⟩ r hr)
      (Or.inr ?_)
    · have h1 := hg s (by linarith [hs'.1])
      refine ⟨⟨fun h0 => ?_, h1.symm ▸ hs'.1⟩, Or.inr (Or.inr (h1.symm ▸ hs'.2.trans_lt h))⟩
      rw [h0] at h1
      norm_num at h1
      linarith [hs'.2]
    · rw [← hpt, margin_point hb, chartMargin_of_le, norm_planeLift, hg _ (by norm_num)]
      · norm_num
      · rw [norm_planeLift, hg _ (by norm_num)]
        norm_num

end Sutured.HoledShell

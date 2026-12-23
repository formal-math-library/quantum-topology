/-
The reflection of the holed shell in the horizontal plane.
-/
import Canon.Sutured.Models.HoledShell.Flow

/-!
# The descending discs of the zeros of the fields on the holed shell

The reflection in the horizontal plane keeps the holed shell and carries each field to the
reverse of the field with the twists exchanged and negated, so it carries ascending discs of
south poles to descending discs of north poles.

## Main results

* `Sutured.HoledShell.spaceField_flip`, `Sutured.HoledShell.exists_tendsto_upperPole_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial dirCoord flip equatorPoint)

theorem twistTerm_reverse (T : Twist) (x : Space) :
    twistTerm T.reverse (flip x) = -twistTerm T x := by
  simp only [twistTerm, Twist.reverse, Shell.dirCoord_zero_flip, Shell.axial_flip,
    flatSideTwist_neg, deriv_flatTurn_neg, neg_sq]
  ring

theorem levelSpeed_flip (P : Twists) (x : Space) :
    levelSpeed P.flip (flip x) = -levelSpeed P x := by
  rw [levelSpeed, levelSpeed, Shell.level_flip, Shell.axial_flip, Shell.push_neg]
  rcases eq_or_ne (axial x) 0 with h | h
  · rw [twistTerm_eq_zero (Or.inl (by rw [Shell.axial_flip, h]; norm_num)),
      twistTerm_eq_zero (Or.inl (by rw [h]; norm_num))]
    ring
  · rw [Twists.at_neg P h, twistTerm_reverse]
    ring

theorem meridian_flip (S : ℝ) (x : Space) : meridian (-S) (flip x) = -flip (meridian S x) := by
  ext i
  rw [meridian_apply, Shell.norm_flip, Shell.axial_flip, PiLp.neg_apply, Shell.flip_apply,
    Shell.flip_apply]
  fin_cases i <;> simp [meridian_apply] <;> ring

theorem flip_mem_domain {x : Space} (hx : x ∈ domain) : flip x ∈ domain :=
  ⟨by simpa [Shell.flip_apply] using hx.1, by rw [Shell.level_flip]; exact hx.2⟩

theorem mem_domain_of_flip {x : Space} (hx : flip x ∈ domain) : x ∈ domain := by
  have := flip_mem_domain hx
  rwa [Shell.flip_flip] at this

theorem flip_mem_box {y : Space} (hy : y ∈ box) : flip y ∈ box :=
  ⟨by simpa [Shell.flip_apply] using hy.1, by simpa [Shell.flip_apply] using hy.2⟩

theorem coord_flip (x : Space) : coord (flip x) = flip (coord x) := by
  have hw : planeProj (flip x) = planeProj x := by
    rw [planeProj, planeProj, Shell.level_flip]
    simp [Shell.flip_apply]
  rw [coord, hw, Shell.axial_flip]
  ext i
  fin_cases i <;> simp [coord, Shell.flip_apply]

theorem point_flip {y : Space} (hy : y ∈ box) : point (flip y) = flip (point y) := by
  have h := point_coord (flip_mem_domain (point_mem hy))
  rwa [coord_flip, coord_point hy] at h

theorem fderiv_point_flip {y : Space} (hy : y ∈ box) (v : Space) :
    fderiv ℝ point (flip y) (flip v) = flip (fderiv ℝ point y v) := by
  have h1 := ((contDiffAt_point (flip_mem_box hy)).differentiableAt (by simp)).hasFDerivAt.comp y
    flip.hasFDerivAt
  have h2 := flip.hasFDerivAt.comp y ((contDiffAt_point hy).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L => L v)
    (h1.unique (h2.congr_of_eventuallyEq ((isOpen_box.eventually_mem hy).mono fun z hz =>
      point_flip hz)))

theorem polar_flip (y : Space) : polar (flip y) = -polar y ∧ lateral (flip y) = lateral y := by
  rw [polar, polar, lateral, lateral, Shell.norm_flip]
  simp [Shell.flip_apply, neg_div]

theorem centralField_flip (P : Twists) (y : Space) :
    centralField P.flip (flip y) = -flip (centralField P y) := by
  obtain ⟨hpol, hlat⟩ := polar_flip y
  have hturn : turnSpeed (flip y) = turnSpeed y := by
    simp only [turnSpeed, verticalSpeed, Shell.norm_flip]
    simp [Shell.flip_apply, neg_div]
  have htwist : smallTwist (P.flip.at (-polar y)) (flip y) =
      -smallTwist (P.at (polar y)) y := by
    rw [smallTwist, smallTwist, hpol, hlat, flatSideTwist_neg]
    rcases eq_or_ne (polar y) 0 with h | h
    · simp [h, flatSideTwist_of_abs_lt]
    · rw [Twists.at_neg P h]
      simp [Twist.reverse]
  have hrad : radialSpeed P.flip (flip y) = -radialSpeed P y := by
    simp only [radialSpeed, logSpeed, Shell.norm_flip, hpol, htwist, Shell.push_neg,
      verticalSpeed]
    simp [Shell.flip_apply, neg_div]
    ring
  ext i
  rw [centralField, centralField, hturn, hrad, hpol, Shell.norm_flip]
  fin_cases i <;> simp [Shell.flip_apply] <;> ring

theorem chartChange_flip (P : Twists) (y : Space) :
    chartChange P.flip (flip y) = -flip (chartChange P y) := by
  rw [chartChange, chartChange, Shell.norm_flip, centralField_flip]
  ext i
  fin_cases i <;> simp [Shell.flip_apply, verticalSpeed] <;> ring

/-- The reflection carries the field to the reverse of the field with the flipped twists. -/
theorem spaceField_flip (P : Twists) (x : Space) :
    spaceField P.flip (flip x) = -flip (spaceField P x) := by
  rw [spaceField, spaceField, levelSpeed_flip, meridian_flip, map_add, neg_add]
  congr 1
  by_cases hx : x ∈ domain
  · rw [extend_of_mem (fun _ h => pushedChange_of_far P h) hx,
      extend_of_mem (fun _ h => pushedChange_of_far P.flip h) (flip_mem_domain hx), coord_flip,
      pushedChange, pushedChange, chartChange_flip, map_neg, fderiv_point_flip (coord_mem hx)]
  · rw [extend_eq_of_far (fun _ h => pushedChange_of_far P h) (fun h => absurd h hx),
      extend_eq_of_far (fun _ h => pushedChange_of_far P.flip h)
        (fun h => absurd (mem_domain_of_flip h) hx), map_zero, neg_zero]

theorem flip_mem_carrier {x : Space} (hx : x ∈ carrier) : flip x ∈ carrier := by
  obtain ⟨hs, hm⟩ := mem_carrier_iff.1 hx
  refine mem_carrier_iff.2 ⟨Shell.flip_mem hs, ?_⟩
  by_cases h : x ∈ domain
  · rw [margin, extend_of_mem (fun _ h => chartMargin_of_far h) h] at hm
    rw [margin, extend_of_mem (fun _ h => chartMargin_of_far h) (flip_mem_domain h), coord_flip]
    simpa [chartMargin, Shell.norm_flip] using hm
  · exact (margin_of_far fun h' => absurd (mem_domain_of_flip h') h).le

/-- The reflection of the holed shell. -/
def reflect (p : HoledShell) : HoledShell := mk (flip p.val) (flip_mem_carrier (val_mem p))

theorem continuous_reflect : Continuous reflect :=
  Continuous.subtype_mk (flip.continuous.comp continuous_val) _

theorem reflect_reflect (p : HoledShell) : reflect (reflect p) = p :=
  ext (Shell.flip_flip _)

theorem reflect_of_axial {p : HoledShell} (hz : axial p.val = 0) : reflect p = p := by
  have h2 : p.val 2 = 0 := by
    rw [axial, dirCoord, div_eq_zero_iff] at hz
    exact hz.resolve_right (norm_ne_zero_iff.2 (val_ne_zero p))
  refine ext ?_
  ext i
  fin_cases i <;> simp [reflect, Shell.flip_apply, h2]

theorem reflect_lowerPole (i : Fin 2) : reflect (lowerPole i) = upperPole i := by
  refine ext ?_
  fin_cases i
  · show flip (Shell.polePoint _) = Shell.polePoint _
    rw [Shell.flip_polePoint, neg_neg]
  · show flip (point _) = point _
    rw [← point_flip (single_mem_box (by norm_num))]
    congr 1
    ext j
    fin_cases j <;> simp [Shell.flip_apply]

/-- Reversing and reflecting a trajectory gives one of the flipped twists. -/
theorem isMIntegralCurveOn_reflect {P : Twists} {c : ℝ → HoledShell} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hs' : UniqueDiffOn ℝ (Neg.neg ⁻¹' s))
    (hc : IsMIntegralCurveOn c (field P) s) :
    IsMIntegralCurveOn (fun t => reflect (c (-t))) (field P.flip) (Neg.neg ⁻¹' s) := by
  refine (isMIntegralCurveOn_iff hs').2 fun t ht => ?_
  have h1 := ((isMIntegralCurveOn_iff hs).1 hc (-t) ht).scomp (x := t)
    ((hasDerivAt_neg t).hasDerivWithinAt (s := Neg.neg ⁻¹' s)) (mapsTo_preimage _ _)
  refine (flip.hasFDerivAt.comp_hasDerivWithinAt t h1).congr_deriv ?_
  rw [neg_one_smul, map_neg]
  show -flip (spaceField P (c (-t)).val) = spaceField P.flip (flip (c (-t)).val)
  rw [spaceField_flip]

/-- The descending discs of the north poles meet the equator in the upper circles. -/
theorem exists_tendsto_upperPole_iff (P : Twists) (hP : IsAdapted P.upper.reverse) (i : Fin 2)
    (p : HoledShell) (hz : axial p.val = 0) :
    (∃ c : ℝ → HoledShell, IsMIntegralCurveOn c (field P) (Ici 0) ∧ c 0 = p ∧
      Tendsto c atTop (𝓝 (upperPole i))) ↔
      ∃ u, p.val = equatorPoint (circleMap P.upper.reverse i u) := by
  refine Iff.trans ?_ (exists_tendsto_lowerPole_iff P.flip hP i p hz)
  constructor
  · rintro ⟨c, hc, h0, hl⟩
    refine ⟨fun t => reflect (c (-t)), ?_, ?_, ?_⟩
    · have h := isMIntegralCurveOn_reflect (uniqueDiffOn_Ici 0)
        (by rw [neg_preimage, neg_Ici, neg_zero]; exact uniqueDiffOn_Iic 0) hc
      rwa [neg_preimage, neg_Ici, neg_zero] at h
    · show reflect (c (-0)) = p
      rw [neg_zero, h0, reflect_of_axial hz]
    · have h := (continuous_reflect.tendsto _).comp (hl.comp tendsto_neg_atBot_atTop)
      rwa [← reflect_lowerPole, reflect_reflect] at h
  · rintro ⟨c, hc, h0, hl⟩
    refine ⟨fun t => reflect (c (-t)), ?_, ?_, ?_⟩
    · have h := isMIntegralCurveOn_reflect (uniqueDiffOn_Iic 0)
        (by rw [neg_preimage, neg_Iic, neg_zero]; exact uniqueDiffOn_Ici 0) hc
      rwa [neg_preimage, neg_Iic, neg_zero, Twists.flip_flip] at h
    · show reflect (c (-0)) = p
      rw [neg_zero, h0, reflect_of_axial hz]
    · have h := (continuous_reflect.tendsto _).comp (hl.comp tendsto_neg_atTop_atBot)
      rwa [reflect_lowerPole] at h

end Sutured.HoledShell

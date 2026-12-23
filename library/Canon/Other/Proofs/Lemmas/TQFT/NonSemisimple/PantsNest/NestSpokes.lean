import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestCoupons

/-!
# Off the cube the two nestings agree

Below and above the cube the moved bands are radii about the centres of the nest, with their
colours, directions and fields, and these are the same for both nestings.

## Main definitions

* `Canon.RoundPants.spokePoint`: the decorated point of a moved radius in the drawing.

## Main results

* `Canon.RoundPants.band_point_bottom`, `Canon.RoundPants.band_point_top`;
* `Canon.RoundPants.bottom_spoke_mem`, `Canon.RoundPants.top_spoke_mem`;
* `Canon.RoundPants.restrict_compl_box_eq`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint closedBox)
open Skein.RibbonExamples (framedPoint)
open DecoratedSurface (gradingColour)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (r : ℕ) [r.AtLeastTwo]

/-- The decorated point in the drawing of the radius of a marked point about `c` at the distance
`g`, its field that distance times the vector of the point and its direction of the length `a`. -/
def spokePoint (c : EuclideanSpace ℝ (Fin 3)) (d : ℤ) (m : Fin 3) (g a : ℝ) :
    RibbonPoint (UnrolledWeightModule r) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (framedPoint (boxView (c + g • markDir m))
      (fderiv ℝ boxView (c + g • markDir m) (g • markVector m)),
    framedPoint (boxView (c + g • markDir m))
      ((a * markSign m) • fderiv ℝ boxView (c + g • markDir m) (markDir m)), gradingColour r d m)

theorem continuous_innerStretch : Continuous innerStretch :=
  continuous_iff_continuousAt.2 fun ρ ↦ (exists_deriv_innerStretch ρ).choose_spec.2.continuousAt

theorem strictMono_innerStretch : StrictMono innerStretch :=
  strictMono_of_hasDerivAt_pos (fun ρ ↦ (exists_deriv_innerStretch ρ).choose_spec.2)
    fun ρ ↦ (exists_deriv_innerStretch ρ).choose_spec.1

theorem continuous_outerStretch : Continuous outerStretch :=
  continuous_iff_continuousAt.2 fun ρ ↦ (exists_deriv_outerStretch ρ).choose_spec.2.continuousAt

theorem strictMono_outerStretch : StrictMono outerStretch :=
  strictMono_of_hasDerivAt_pos (fun ρ ↦ (exists_deriv_outerStretch ρ).choose_spec.2)
    fun ρ ↦ (exists_deriv_outerStretch ρ).choose_spec.1

theorem innerStretch_ends :
    innerStretch (1 / 4) = 1 / 8 ∧ innerStretch (57 / 200) = 57 / 200 := by
  constructor
  · rw [innerStretch, nestScale_of_le (by norm_num)]
    norm_num
  · rw [innerStretch, nestScale_of_ge (by norm_num), one_mul]

theorem outerStretch_ends :
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 97 / 25 → outerStretch ρ = ρ) ∧ outerStretch 4 = 5 := by
  refine ⟨fun ρ h0 h1 ↦ ?_, ?_⟩
  · rw [outerStretch, outerScale_of_le (pow_le_pow_left₀ h0 h1 2), one_mul]
  · rw [outerStretch, outerScale_of_ge (by norm_num)]
    norm_num

variable {σ : Bool} {k l p : ℤ}

theorem fderiv_viewedMove (v u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (viewedMove σ) v u =
      fderiv ℝ boxView (nestMove σ v) (fderiv ℝ (nestMove σ) v u) := by
  rw [viewedMove, fderiv_comp v (contDiff_boxView.differentiable (by simp) _)
    ((nestMove σ).contMDiff.contDiff.differentiable (by simp) v)]
  rfl

/-- A band on a radius that a move scales is, in the drawing, a scaled radius. -/
private theorem point_of_spoke {q : NestBand} {t : ℝ} {c n : E3} {d : ℤ} {m : Fin 3} {ρ g b : ℝ}
    (hs : IsSpokeAt σ k l p q t c m ρ) (hb : 0 < b)
    (e : nestMove σ (c + ρ • markDir m) = n + g • markDir m)
    (hD : fderiv ℝ (nestMove σ) (c + ρ • markDir m) (markDir m) = b • markDir m)
    (hV : fderiv ℝ (nestMove σ) (c + ρ • markDir m) (ρ • markVector m) = g • markVector m)
    (hcol : bandColour σ k l p r q = gradingColour r d m) :
    ∃ f, 0 < f ∧ ∀ a : ℝ,
      ((framedPoint (viewedCurve σ k l p q t) (viewedField σ k l p q t),
        framedPoint (viewedCurve σ k l p q t) (a • viewedSpeed σ k l p q t),
        bandColour σ k l p r q) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) =
          spokePoint r n d m g (a * f) := by
  obtain ⟨f, hf, hv⟩ := hs.speed_eq
  refine ⟨f * b, mul_pos hf hb, fun a ↦ ?_⟩
  have hc : viewedCurve σ k l p q t = boxView (n + g • markDir m) := by
    rw [viewedCurve, movedCurve, hs.curve_eq, e]
  rw [hc, hcol, spokePoint, viewedField, viewedSpeed, fderiv_viewedMove, fderiv_viewedMove, hv,
    hs.field_eq, hs.curve_eq, e, hV]
  simp only [map_smul, hD, smul_smul]
  ring_nf

/-- Below the range of heights a point of a present band is that of a radius about a small
centre of the nest. -/
theorem band_point_bottom {q : NestBand} (hq : bandDegree σ k l p q ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (bandLo q) (bandHi q)) (hz : movedCurve σ k l p q t 2 ≤ 29 / 200) {a : ℝ}
    (ha : 0 < a) :
    ∃ i m, q = endBand σ i m ∧ (m = 1 → holeDegrees k l p i ≠ 0) ∧
      ∃ ρ ∈ Ico (1 / 4 : ℝ) (57 / 200), ∃ a', 0 < a' ∧
      movedCurve σ k l p q t 2 = innerStretch ρ * ![3 / 5, 1, 3 / 5] m ∧
      ((framedPoint (viewedCurve σ k l p q t) (viewedField σ k l p q t),
        framedPoint (viewedCurve σ k l p q t) (a • viewedSpeed σ k l p q t),
        bandColour σ k l p r q) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) =
          spokePoint r (nestCentre i) (holeDegrees k l p i) m (innerStretch ρ) a' := by
  obtain ⟨i, m, rfl, ρ, hρ, hs⟩ := band_bottom ht hz
  obtain ⟨e, b, hb, -, hD, hV⟩ :=
    nestMove_inner_spoke σ i m (le_trans (by norm_num) hρ.1) (by linarith [hρ.2])
  obtain ⟨f, hf, h⟩ := point_of_spoke r hs hb e hD hV (endBand_degree_colour σ k l p r i m).2
  refine ⟨i, m, rfl, (endBand_degree_colour σ k l p r i m).1.1 hq, ρ, hρ, _, mul_pos ha hf, ?_,
    h a⟩
  rw [movedCurve, hs.curve_eq, e, nestCentre, centre_add_markDir, planePoint_two]

/-- Above the range of heights a point of a present band is that of a radius about the origin. -/
theorem band_point_top {q : NestBand} (hq : bandDegree σ k l p q ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (bandLo q) (bandHi q)) (hz : 579 / 200 ≤ movedCurve σ k l p q t 2) {a : ℝ}
    (ha : 0 < a) :
    ∃ m, (m = 1 → k + l + p ≠ 0) ∧ ∃ ρ ∈ endRange 2 m, (77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) ∧
      ∃ a', 0 < a' ∧ movedCurve σ k l p q t 2 = outerStretch ρ * ![3 / 5, 1, 3 / 5] m ∧
      ((framedPoint (viewedCurve σ k l p q t) (viewedField σ k l p q t),
        framedPoint (viewedCurve σ k l p q t) (a • viewedSpeed σ k l p q t),
        bandColour σ k l p r q) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) =
          spokePoint r 0 (k + l + p) m (outerStretch ρ) a' := by
  obtain ⟨m, rfl, ρ, hρ, hor, hs⟩ := band_top ht hz
  obtain ⟨e, b, hb, -, hD, hV⟩ := nestMove_outer_spoke σ m hor
  obtain ⟨f, hf, h⟩ := point_of_spoke r (n := 0) (g := outerStretch ρ) hs hb
    (by rw [zero_add, zero_add, e])
    (by rwa [zero_add]) (by rwa [zero_add]) (outerEndBand_degree_colour σ k l p r m).2
  refine ⟨m, (outerEndBand_degree_colour σ k l p r m).1.1 hq, ρ, hρ, hor, _, mul_pos ha hf, ?_,
    h a⟩
  rw [movedCurve, hs.curve_eq, zero_add, e, markDir, smul_planePoint, planePoint_two]

variable (σ)

/-- On the band of each marked point of a small sphere the decorated points of the radius are
found. -/
theorem exists_endBand_spokePoint (i m : Fin 3) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (57 / 200))
    {a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Icc (bandLo (endBand σ i m)) (bandHi (endBand σ i m)), ∃ a' : ℝ, 0 < a' ∧
      spokePoint r (nestCentre i) (holeDegrees k l p i) m (innerStretch ρ) a =
        (framedPoint (viewedCurve σ k l p (endBand σ i m) t)
            (viewedField σ k l p (endBand σ i m) t),
          framedPoint (viewedCurve σ k l p (endBand σ i m) t)
            (a' • viewedSpeed σ k l p (endBand σ i m) t),
          bandColour σ k l p r (endBand σ i m)) := by
  obtain ⟨t, ht, hs⟩ := exists_endBand_spoke (σ := σ) (k := k) (l := l) (p := p) i m hρ
  obtain ⟨e, b, hb, -, hD, hV⟩ :=
    nestMove_inner_spoke σ i m (le_trans (by norm_num) hρ.1) (by linarith [hρ.2])
  obtain ⟨f, hf, h⟩ := point_of_spoke r hs hb e hD hV (endBand_degree_colour σ k l p r i m).2
  exact ⟨t, ht, a / f, div_pos ha hf, by rw [h, div_mul_cancel₀ _ hf.ne']⟩

/-- On the band of each marked point of the large sphere the decorated points of the radius are
found. -/
theorem exists_outerEndBand_spokePoint {m : Fin 3} {ρ : ℝ} (hρ : ρ ∈ endRange 2 m)
    (hor : 77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) {a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Icc (bandLo (outerEndBand m)) (bandHi (outerEndBand m)), ∃ a' : ℝ, 0 < a' ∧
      spokePoint r 0 (k + l + p) m (outerStretch ρ) a =
        (framedPoint (viewedCurve σ k l p (outerEndBand m) t)
            (viewedField σ k l p (outerEndBand m) t),
          framedPoint (viewedCurve σ k l p (outerEndBand m) t)
            (a' • viewedSpeed σ k l p (outerEndBand m) t),
          bandColour σ k l p r (outerEndBand m)) := by
  obtain ⟨t, ht, hs⟩ := exists_outerEndBand_spoke (σ := σ) (k := k) (l := l) (p := p) m hρ
  obtain ⟨e, b, hb, -, hD, hV⟩ := nestMove_outer_spoke σ m hor
  obtain ⟨f, hf, h⟩ := point_of_spoke r (n := 0) (g := outerStretch ρ) hs hb
    (by rw [zero_add, zero_add, e])
    (by rwa [zero_add]) (by rwa [zero_add]) (outerEndBand_degree_colour σ k l p r m).2
  exact ⟨t, ht, a / f, div_pos ha hf, by rw [h, div_mul_cancel₀ _ hf.ne']⟩

/-- In the drawing of either nesting the radius of each present marked point of a small sphere of
the nest is a ribbon. -/
theorem bottom_spoke_mem {i m : Fin 3} (hm : m = 1 → holeDegrees k l p i ≠ 0) {ρ : ℝ}
    (hρ : ρ ∈ Icc (1 / 4 : ℝ) (57 / 200)) {a : ℝ} (ha : 0 < a) :
    spokePoint r (nestCentre i) (holeDegrees k l p i) m (innerStretch ρ) a ∈
      (viewedPicture σ k l p r).ribbons := by
  obtain ⟨t, ht, a', ha', e⟩ :=
    exists_endBand_spokePoint r σ (k := k) (l := l) (p := p) i m hρ ha
  exact (mem_ribbons_viewedPicture σ k l p r).2
    ⟨_, (endBand_degree_colour σ k l p r i m).1.2 hm, t, ht, a', ha', e⟩

/-- In the drawing of either nesting the radius of each present marked point of the large sphere
is a ribbon. -/
theorem top_spoke_mem {m : Fin 3} (hm : m = 1 → k + l + p ≠ 0) {ρ : ℝ} (hρ : ρ ∈ endRange 2 m)
    (hor : 77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) {a : ℝ} (ha : 0 < a) :
    spokePoint r 0 (k + l + p) m (outerStretch ρ) a ∈ (viewedPicture σ k l p r).ribbons := by
  obtain ⟨t, ht, a', ha', e⟩ :=
    exists_outerEndBand_spokePoint r σ (k := k) (l := l) (p := p) hρ hor ha
  exact (mem_ribbons_viewedPicture σ k l p r).2
    ⟨_, (outerEndBand_degree_colour σ k l p r m).1.2 hm, t, ht, a', ha', e⟩

theorem ribbons_compl_box_subset (σ' : Bool) :
    ((viewedPicture σ k l p r).restrict closedBoxᶜ).ribbons ⊆
      (viewedPicture σ' k l p r).ribbons := by
  rintro d ⟨hd, hout⟩
  obtain ⟨q, hq, t, ht, a, ha, rfl⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
  have hz : movedCurve σ k l p q t 2 ∉ Icc (7 / 50 : ℝ) (29 / 10) := fun h ↦
    hout ((viewedCurve_mem_closedBox σ k l p ht).2 h)
  rcases not_and_or.1 hz with h | h <;> rw [not_le] at h
  · obtain ⟨i, m, -, hm, ρ, hρ, a', ha', -, e⟩ :=
      band_point_bottom r hq ht (le_trans h.le (by norm_num)) ha
    rw [e]
    exact bottom_spoke_mem r σ' hm (Ico_subset_Icc_self hρ) ha'
  · obtain ⟨m, hm, ρ, hρ, hor, a', ha', -, e⟩ :=
      band_point_top r hq ht (le_trans (by norm_num) h.le) ha
    rw [e]
    exact top_spoke_mem r σ' hm hρ hor ha'

/-- Off the cube the drawings of the two nestings are equal. -/
theorem restrict_compl_box_eq (σ σ' : Bool) :
    (viewedPicture σ k l p r).restrict closedBoxᶜ =
      (viewedPicture σ' k l p r).restrict closedBoxᶜ := by
  have hc : ∀ σ, ((viewedPicture σ k l p r).restrict closedBoxᶜ).coupons = ∅ := fun σ ↦
    eq_empty_of_forall_notMem fun c ⟨hc, q, hq⟩ ↦ hq (coupons_subset_box σ k l p r hc q)
  exact Prod.ext (Subset.antisymm (fun d hd ↦ ⟨ribbons_compl_box_subset r σ σ' hd, hd.2⟩)
    fun d hd ↦ ⟨ribbons_compl_box_subset r σ' σ hd, hd.2⟩) ((hc σ).trans (hc σ').symm)

end Canon.RoundPants

import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TurnedRow.Drawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Rescale
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# The cube chart of a bundle over the disc

A linear map of positive determinant takes the cylinder over the unit disc of a bundle onto the
cube of drawings, the height of the cylinder becoming that of the cube. With the framing scaled, a
bundle with unit framing then shows the lines over its places, and straight rows below and above
the cube. A map that turns the cylinder about its axis turns the lines.

## Main definitions

* `Canon.bundleChart`
* `Canon.ClosedEmbeddedRibbonGraph.bundleCharted`

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.isIsotopic_bundleCharted`
* `Canon.EmbeddedRibbonGraph.IsDiscBundle.restrict_chartPicture`
* `Canon.EmbeddedRibbonGraph.IsDiscBundle.isStraightRow_chartPicture`
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Encircled
open Skein.RibbonExamples (Space framedPoint)

universe u v

/-- The chart of the cylinder over the disc in the cube of drawings, as a map of space. -/
def bundleChart : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[3 / 4 * z 0, 2 / 3 * z 2, -(3 / 4 * z 1)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

lemma bundleChart_apply (z : Space) :
    bundleChart z = !₂[3 / 4 * z 0, 2 / 3 * z 2, -(3 / 4 * z 1)] := rfl

@[simp] lemma bundleChart_apply_zero (z : Space) : bundleChart z 0 = 3 / 4 * z 0 := by
  simp [bundleChart_apply]

@[simp] lemma bundleChart_apply_one (z : Space) : bundleChart z 1 = 2 / 3 * z 2 := by
  simp [bundleChart_apply]

@[simp] lemma bundleChart_apply_two (z : Space) : bundleChart z 2 = -(3 / 4 * z 1) := by
  simp [bundleChart_apply]

lemma bundleChart_injective : Injective bundleChart := fun x y h => by
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp only [bundleChart_apply_zero, bundleChart_apply_one, bundleChart_apply_two] at h0 h1 h2
  ext i
  fin_cases i
  · show x 0 = y 0; linarith
  · show x 1 = y 1; linarith
  · show x 2 = y 2; linarith

lemma mfderiv_bundleChart (p : Space) : mfderiv (𝓡 3) (𝓡 3) bundleChart p = bundleChart := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]

lemma injective_mfderiv_bundleChart (p : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) bundleChart p) := by
  rw [mfderiv_bundleChart]
  exact bundleChart_injective

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A point with framing and direction in the chart, the framing scaled. -/
def bundleChartPoint (d : RibbonPoint κ (𝓡 3) Space) : RibbonPoint κ (𝓡 3) Space :=
  (scaleVec (4 / 3) (tangentMap (𝓡 3) (𝓡 3) bundleChart d.framed),
    tangentMap (𝓡 3) (𝓡 3) bundleChart d.direction, d.colour)

/-- A picture in the chart. -/
def chartPicture (P : SpacePicture κ Coupon) : SpacePicture κ Coupon :=
  (bundleChartPoint '' P.ribbons, (P.map bundleChart : SpacePicture κ Coupon).coupons)

namespace ClosedEmbeddedRibbonGraph

variable (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)

/-- The graph in the chart, its framing scaled. -/
def bundleCharted : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  (T.map bundleChart.contDiff.contMDiff bundleChart_injective
    injective_mfderiv_bundleChart).rescale
    (f := fun _ _ => 4 / 3) ⟨fun _ => contDiffOn_const, fun _ _ => rfl, fun _ _ _ => by norm_num⟩

/-- The picture of the graph in the chart. -/
theorem ofGraph_bundleCharted :
    RibbonPicture.ofGraph T.bundleCharted.1 = chartPicture (RibbonPicture.ofGraph T.1) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    have ht' : t ∈ T.1.domain e := by rcases e with i | i <;> exact ht
    refine ⟨_, ⟨e, t, ht', r, hr, rfl⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rcases e with i | i <;> rfl
    · refine Bundle.TotalSpace.ext (by rcases e with i | i <;> rfl) (heq_of_eq ?_)
      refine (map_smul (mfderiv (𝓡 3) (𝓡 3) bundleChart (T.1.curve e t)) r _).trans ?_
      refine congrArg (fun v : Space => r • v) ?_
      refine Eq.symm ?_
      exact ((T.map bundleChart.contDiff.contMDiff bundleChart_injective
        injective_mfderiv_bundleChart).1.velocity_rescale _ e t).trans
        (T.1.velocity_map bundleChart.contDiff.contMDiff bundleChart_injective
          injective_mfderiv_bundleChart e ht')
    · rcases e with i | i <;> rfl
  · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
    refine ⟨e, t, by rcases e with i | i <;> exact ht, r, hr, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rcases e with i | i <;> rfl
    · refine Bundle.TotalSpace.ext (by rcases e with i | i <;> rfl) (heq_of_eq ?_)
      refine (map_smul (mfderiv (𝓡 3) (𝓡 3) bundleChart (T.1.curve e t)) r _).trans ?_
      refine congrArg (fun v : Space => r • v) ?_
      refine Eq.symm ?_
      exact ((T.map bundleChart.contDiff.contMDiff bundleChart_injective
        injective_mfderiv_bundleChart).1.velocity_rescale _ e t).trans
        (T.1.velocity_map bundleChart.contDiff.contMDiff bundleChart_injective
          injective_mfderiv_bundleChart e ht)
    · rcases e with i | i <;> rfl
  · refine (range_comp (fun c : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon =>
      ((bundleChart : Space → Space) ∘ c.1, c.2)) fun c : Fin T.1.numCoupons =>
        ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c p), T.1.label c))

/-- The chart is reached by a turn about the first axis and contractions along the axes. -/
theorem isIsotopic_bundleCharted : T.IsIsotopic T.bundleCharted := by
  set a : ℝ → ℝ := smoothTransition
  set g : ℝ → Space → Space := fun u z => !₂[(1 - a u / 4) * z 0,
    (1 - a u / 3) * (cos (π / 2 * a u) * z 1 + sin (π / 2 * a u) * z 2),
    (1 - a u / 4) * (-sin (π / 2 * a u) * z 1 + cos (π / 2 * a u) * z 2)] with hg
  have hlin : ∀ u x y, g u (x + y) = g u x + g u y := fun u x y => by
    ext i; fin_cases i <;> simp [g] <;> ring
  have hsmul : ∀ u (c : ℝ) x, g u (c • x) = c • g u x := fun u c x => by
    ext i; fin_cases i <;> simp [g] <;> ring
  have hinj : ∀ u, Injective (g u) := fun u x y h => by
    have h0 := congrArg (fun z : Space => z 0) h
    have h1 := congrArg (fun z : Space => z 1) h
    have h2 := congrArg (fun z : Space => z 2) h
    have hp : 0 < 1 - a u / 4 ∧ 0 < 1 - a u / 3 := by
      have := smoothTransition.le_one u
      constructor <;> simp only [a] <;> linarith
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_right_inj' hp.1.ne', mul_right_inj' hp.2.ne'] at h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · show x 1 = y 1
      linear_combination cos (π / 2 * a u) * h1 - sin (π / 2 * a u) * h2 -
        (x 1 - y 1) * sin_sq_add_cos_sq (π / 2 * a u)
    · show x 2 = y 2
      linear_combination sin (π / 2 * a u) * h1 + cos (π / 2 * a u) * h2 -
        (x 2 - y 2) * sin_sq_add_cos_sq (π / 2 * a u)
  let L : ℝ → Space →L[ℝ] Space := fun u => LinearMap.toContinuousLinearMap
    { toFun := g u, map_add' := hlin u, map_smul' := hsmul u }
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => g p.1 p.2 := by
    have h : ContDiff ℝ ∞ fun p : ℝ × Space => g p.1 p.2 := by
      refine contDiff_euclidean.2 fun i => ?_
      have ha : ContDiff ℝ ∞ fun p : ℝ × Space => a p.1 :=
        smoothTransition.contDiff.comp contDiff_fst
      fin_cases i <;> simp [g] <;> fun_prop
    have h2 := h.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  have himm : ∀ u x, Injective (mfderiv (𝓡 3) (𝓡 3) (g u) x) := fun u x => by
    rw [mfderiv_eq_fderiv, show g u = ⇑(L u) from rfl, ContinuousLinearMap.fderiv]
    exact hinj u
  have h0 : ∀ z, g 0 z = z := fun z => by
    ext i; fin_cases i <;> simp [g, a]
  have h1 : g 1 = bundleChart := funext fun z => by
    ext i; fin_cases i <;> simp [g, a, bundleChart_apply] <;> norm_num
  have h := T.isIsotopic_map hsm hinj himm h0
  refine Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
    (IsotopyStep.of_hasPieces ?_)) (isIsotopic_rescale _ _))
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun i q _ => ?_⟩
  · exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 3) f (T.1.loop i t)) h1.symm
  · exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 3) f (T.1.edge i t)) h1.symm
  · exact congrArg (fun f => f (T.1.coupon i q)) h1.symm

end ClosedEmbeddedRibbonGraph

/-- The part of space that the chart takes from the cylinder of radius two. -/
def chartRegion : Set Space := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 4 / 3 ∧ |z 2| ≤ 1}

lemma mem_bundleCylinder_of_chart {p : Space} (h : bundleChart p ∈ chartRegion) :
    p ∈ bundleCylinder 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  simp only [bundleChart_apply_zero, bundleChart_apply_one, bundleChart_apply_two, abs_le]
    at h0 h1 h2
  refine ⟨?_, abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
  nlinarith [h0.1, h0.2, h2.1, h2.2]

lemma closedBox_subset_chartRegion : closedBox ⊆ chartRegion :=
  fun z hz => ⟨hz 0, (hz 1).trans (by norm_num), hz 2⟩

/-- The decorated point of the line `j` at the height `y`. -/
abbrev lineRibbon (s : List (TangleEnd κ)) (j : Fin s.length) (y r : ℝ) :
    RibbonPoint κ (𝓡 3) Space :=
  (framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0],
    ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩, (s.get j).1)

namespace EmbeddedRibbonGraph.IsDiscBundle

variable {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {s : List (TangleEnd κ)}

/-- A point of the bundle in the cylinder becomes a point of a line. -/
lemma exists_chartPoint (h : T.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.domain a, T.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((T.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    {a : T.Strand} {u : ℝ} (hua : u ∈ T.domain a) (hm : T.curve a u ∈ bundleCylinder 2) :
    ∃ (j : Fin s.length) (c : ℝ), 0 < c ∧
      T.curve a u = !₂[lanePlace s.length j, 0, T.curve a u 2] ∧
      ∀ r : ℝ, bundleChartPoint ((T.band a u, ⟨T.curve a u, r • T.velocity a u⟩, T.strandColour a) :
        RibbonPoint κ (𝓡 3) Space) = lineRibbon s j (2 / 3 * T.curve a u 2) (c * r) := by
  obtain ⟨j, e0, e1, hcol, v, b, hvb, hv, hvel, hband⟩ := h.exists_place a u hua hm
  obtain ⟨b', hb', hband'⟩ := hu a u hua hm
  obtain rfl : b = b' := by
    have e : b • (EuclideanSpace.single 0 1 : Space) = b' • EuclideanSpace.single 0 1 :=
      hband.symm.trans hband'
    simpa using congrArg (fun z : Space => z 0) e
  have hcur : T.curve a u = !₂[lanePlace s.length j, 0, T.curve a u 2] := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hchart : bundleChart (T.curve a u) = !₂[lane s.length j, 2 / 3 * T.curve a u 2, 0] := by
    ext i; fin_cases i <;> simp [lane, e0, e1]
  have hsigns : 0 < side (s.get j).2 * v ∧ b = -side (s.get j).2 := by
    rcases (abs_eq zero_le_one).1 hb' with rfl | rfl <;>
      rcases Bool.eq_false_or_eq_true (s.get j).2 with hd | hd <;>
      simp only [hd, cond_true, cond_false] at hv <;>
      simp only [hd, side, cond_true, cond_false] <;>
      constructor <;> norm_num at hvb ⊢ <;> linarith
  obtain ⟨hsv, rfl⟩ := hsigns
  refine ⟨j, 2 / 3 * (side (s.get j).2 * v), by positivity, hcur, fun r => ?_⟩
  refine Prod.ext (Bundle.TotalSpace.ext hchart (heq_of_eq ?_))
    (Prod.ext (Bundle.TotalSpace.ext hchart (heq_of_eq ?_)) hcol)
  · show (4 / 3 : ℝ) • mfderiv (𝓡 3) (𝓡 3) bundleChart (T.curve a u) (T.band a u).2 = _
    rw [mfderiv_bundleChart]
    show (4 / 3 : ℝ) • bundleChart ((T.band a u).2 : Space) = !₂[-side (s.get j).2, 0, 0]
    refine (congrArg (fun w : Space => (4 / 3 : ℝ) • bundleChart w) hband).trans ?_
    show (4 / 3 : ℝ) • bundleChart ((-side (s.get j).2) • (EuclideanSpace.single 0 1 : Space)) = _
    ext i; fin_cases i <;> simp
    ring
  · show mfderiv (𝓡 3) (𝓡 3) bundleChart (T.curve a u) (r • T.velocity a u) = _
    rw [mfderiv_bundleChart]
    show bundleChart (r • T.velocity a u) =
      (2 / 3 * (side (s.get j).2 * v) * r) • (!₂[0, side (s.get j).2, 0] : Space)
    refine (congrArg (fun w : Space => bundleChart (r • w)) hvel).trans ?_
    show bundleChart (r • v • (EuclideanSpace.single 2 1 : Space)) = _
    ext i; fin_cases i <;> simp
    linear_combination -(2 / 3 * r * v) * side_mul_self (s.get j).2

variable (h : T.IsDiscBundle 2 s)
  (hu : ∀ a, ∀ u ∈ T.domain a, T.curve a u ∈ bundleCylinder 2 →
    ∃ b : ℝ, |b| = 1 ∧ ((T.band a u).2 : Space) = b • EuclideanSpace.single 0 1)

include h hu in
/-- What the bundle shows in the chart about the cube. -/
lemma mem_chartPicture_iff {d : RibbonPoint κ (𝓡 3) Space} (hd : d.framed.proj ∈ chartRegion) :
    d ∈ (chartPicture (RibbonPicture.ofGraph T)).ribbons ↔ ∃ (j : Fin s.length) (y r : ℝ),
      |y| ≤ 4 / 3 ∧ 0 < r ∧ d = lineRibbon s j y r := by
  constructor
  · rintro ⟨_, ⟨a, u, hua, r, hr, rfl⟩, rfl⟩
    have hm := mem_bundleCylinder_of_chart hd
    obtain ⟨j, c, hc, -, he⟩ := h.exists_chartPoint hu hua hm
    refine ⟨j, _, c * r, ?_, mul_pos hc hr, he r⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have hz : |T.curve a u 2| ≤ 2 := hm.2
    linarith
  · rintro ⟨j, y, r, hy, hr, rfl⟩
    obtain ⟨a, u, hua, he⟩ := h.exists_param j (3 / 2 * y) ⟨by linarith [(abs_le.1 hy).1],
      by linarith [(abs_le.1 hy).2]⟩
    have hm : T.curve a u ∈ bundleCylinder 2 := by
      have := abs_lt.1 (abs_lanePlace_lt s.length j)
      rw [he]
      refine ⟨by simp; nlinarith, ?_⟩
      simp [abs_mul]
      linarith
    obtain ⟨j', c, hc, hcur, hpt⟩ := h.exists_chartPoint hu hua hm
    rw [he] at hcur
    obtain rfl : j' = j := lane_injective _ (by
      simpa [lane] using (congrArg (fun p : Space => p 0) hcur).symm)
    refine ⟨_, ⟨a, u, hua, r / c, div_pos hr hc, rfl⟩, (hpt _).trans ?_⟩
    rw [show c * (r / c) = r by field_simp, he,
      show 2 / 3 * (!₂[lanePlace s.length j', 0, 3 / 2 * y] : Space) 2 = y by simp; ring]

include h in
/-- No coupon of the bundle comes near the cube in the chart. -/
lemma coupons_restrict_chartPicture {K : Set Space} (hK : K ⊆ chartRegion) :
    ((chartPicture (RibbonPicture.ofGraph T)).restrict K).coupons = ∅ := by
  refine subset_empty_iff.1 ?_
  rintro _ ⟨⟨_, ⟨c, rfl⟩, rfl⟩, p, hp⟩
  exact h.coupon_notMem c p.1 p.2 (mem_bundleCylinder_of_chart (hK hp))

include h hu in
/-- In the cube a bundle with unit framing shows the lines over its places. -/
theorem restrict_chartPicture :
    (chartPicture (RibbonPicture.ofGraph T)).restrict closedBox = linesPicture s := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩)
    ((h.coupons_restrict_chartPicture closedBox_subset_chartRegion).trans (by
      simp [linesPicture]))
  · rintro ⟨hd, hK⟩
    obtain ⟨j, y, r, -, hr, rfl⟩ :=
      (h.mem_chartPicture_iff hu (closedBox_subset_chartRegion hK)).1 hd
    exact mem_linesPicture_iff.2 ⟨j, y, r, hK 1, hr, rfl⟩
  · obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_linesPicture_iff.1 hd
    have hK : (!₂[lane s.length j, y, 0] : Space) ∈ closedBox := fun i => by
      fin_cases i
      · exact (abs_lane_lt j).le.trans (by norm_num)
      · exact hy
      · simp
    exact ⟨(h.mem_chartPicture_iff hu (closedBox_subset_chartRegion hK)).2
      ⟨j, y, r, hy.trans (by norm_num), hr, rfl⟩, hK⟩

include h hu in
/-- Below and above the cube a bundle with unit framing shows straight rows. -/
theorem isStraightRow_chartPicture {a b : ℝ} (ha : -(4 / 3) ≤ a) (hb : b ≤ 4 / 3) :
    IsStraightRow (chartPicture (RibbonPicture.ofGraph T)) s (lane s.length) a b := by
  have hK : columnBox a b ⊆ chartRegion := fun z hz =>
    ⟨hz.1, abs_le.2 ⟨ha.trans hz.2.2.1, hz.2.2.2.trans hb⟩, hz.2.1⟩
  refine ⟨fun i j hij => ?_, fun j => (abs_lane_lt j).trans (by norm_num),
    h.coupons_restrict_chartPicture hK, fun j y hy => ?_, fun d hd hm => ?_⟩
  · rw [lane_eq, lane_eq]
    linarith [gap_lt_gap (n := s.length) (show (i : ℕ) < j from hij)]
  · refine ⟨lineRibbon s j y 1, (h.mem_chartPicture_iff hu (hK ?_)).2
      ⟨j, y, 1, abs_le.2 ⟨ha.trans hy.1, hy.2.trans hb⟩, one_pos, rfl⟩, rfl⟩
    exact ⟨by simpa [RibbonPoint.framed, framedPoint] using ((abs_lane_lt j).le.trans
      (by norm_num : (3 / 8 : ℝ) ≤ 1)), by simp [RibbonPoint.framed, framedPoint],
      by simpa [RibbonPoint.framed, framedPoint] using hy⟩
  · obtain ⟨j, y, r, -, hr, rfl⟩ := (h.mem_chartPicture_iff hu (hK hm)).1 hd
    refine ⟨j, by simp [RibbonPoint.framed, framedPoint],
      by simp [RibbonPoint.framed, framedPoint],
      ⟨by simp [coord, RibbonPoint.framed, framedPoint], ?_⟩, ⟨rfl, ?_⟩,
      by simp [coord], by simp [coord]⟩
    · simp [coord, RibbonPoint.framed, framedPoint]
      rw [mul_assoc, side_mul_self, mul_one]
      exact hr
    · simp [coord]
      cases (s.get j).2 <;> simp [side, hr]

end EmbeddedRibbonGraph.IsDiscBundle

end Canon

end

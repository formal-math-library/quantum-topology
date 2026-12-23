import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture

/-!
# A bundle given a full twist, in the chart

In the chart a bundle with a full twist shows the lines over its places turned once, and off the
open cube what the bundle shows. So the bundle and the twisted bundle are isotopic to graphs that
agree off the open cube, one showing the identity inside and the other a full turn.

## Main results

* `Canon.EmbeddedRibbonGraph.IsDiscBundle.restrict_chartPicture_fullTwist`
* `Canon.ClosedEmbeddedRibbonGraph.exists_twist_drawing`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Encircled
open Skein.RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The share of the turn done at a height of the chart. -/
def twistProfile (h : ℝ) : ℝ := smoothTransition (3 / 2 * h - 1 / 4)

lemma isHeightPath_twistProfile : IsHeightPath twistProfile 0 1 :=
  ⟨smoothTransition.contDiff.comp (by fun_prop), 1 / 6, by norm_num,
    fun _ _ => smoothTransition.zero_of_nonpos (by linarith),
    fun _ _ => smoothTransition.one_of_one_le (by linarith)⟩

lemma monotone_twistProfile : Monotone twistProfile :=
  smoothTransition.monotone.comp fun a b (h : a ≤ b) => by linarith

/-- The angle of the turn at a height of the chart. -/
abbrev twistAngle (o : Bool) (y : ℝ) : ℝ :=
  (bif o then 2 * π else -(2 * π)) * twistProfile ((y + 1) / 2)

lemma contDiff_twistAngle (o : Bool) : ContDiff ℝ ∞ (twistAngle o) :=
  contDiff_const.mul (isHeightPath_twistProfile.smooth.comp (by fun_prop))

/-- Inside the cylinder the twist is the turn of the chart. -/
lemma bundleChart_fullTwist (o : Bool) {x : Space} (hx : x 0 ^ 2 + x 1 ^ 2 < 1) :
    bundleChart (fullTwist (bif o then 1 else -1) x) =
      turnAbout (twistAngle o) (bundleChart x) := by
  have he : 2 * π * ((bif o then 1 else -1 : ℤ) : ℝ) * smoothTransition ((x 2 + 1) / 2) =
      twistAngle o (2 / 3 * x 2) := by
    simp only [twistAngle, twistProfile]
    rw [show 3 / 2 * ((2 / 3 * x 2 + 1) / 2) - 1 / 4 = (x 2 + 1) / 2 by ring]
    cases o <;> simp
  rw [fullTwist, if_pos hx, he]
  ext i
  fin_cases i <;> simp [turnAbout, rotateVertical] <;> ring

/-- Off the wall outside the unit cylinder the twist is the identity. -/
lemma fullTwist_eventuallyEq_id_of_lt (k : ℤ) {x : Space}
    (hx : 1 < x 0 ^ 2 + x 1 ^ 2 ∨ 1 < |x 2|) : fullTwist k =ᶠ[𝓝 x] id := by
  rcases hx with hx | hx
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun p : Space => p 0 ^ 2 + p 1 ^ 2)).mem_nhds hx] with p hp
    exact fullTwist_of_one_le_radius k (le_of_lt hp)
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun p : Space => |p 2|)).mem_nhds hx] with p hp
    exact fullTwist_of_one_le_abs k (le_of_lt hp)

lemma outside_of_chart_notMem {x : Space} (hx : bundleChart x ∉ modelBox) :
    1 < x 0 ^ 2 + x 1 ^ 2 ∨ 1 < |x 2| := by
  by_contra! h
  obtain ⟨hr, hz⟩ := h
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  refine hx fun i => abs_lt.2 ?_
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith
  fin_cases i <;> simp <;> constructor <;> nlinarith

variable {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}

/-- The twist moves a decorated point as the identity where it is the identity nearby. -/
lemma bundleChartPoint_map_of_outside (k : ℤ) {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d.direction.proj = d.framed.proj)
    (hx : 1 < d.framed.proj 0 ^ 2 + d.framed.proj 1 ^ 2 ∨ 1 < |d.framed.proj 2|) :
    (tangentMap (𝓡 3) (𝓡 3) (fullTwist k) d.framed,
      tangentMap (𝓡 3) (𝓡 3) (fullTwist k) d.direction, d.colour) = d := by
  have key : ∀ b : TangentBundle (𝓡 3) Space, b.proj = d.framed.proj →
      tangentMap (𝓡 3) (𝓡 3) (fullTwist k) b = b := fun b hb => by
    have e := fullTwist_eventuallyEq_id_of_lt k (hb ▸ hx :
      1 < b.proj 0 ^ 2 + b.proj 1 ^ 2 ∨ 1 < |b.proj 2|)
    refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (fullTwist k) b.proj b.2 = b.2
    rw [e.mfderiv_eq, mfderiv_id]
    rfl
  exact Prod.ext (key _ rfl) (Prod.ext (key _ hd) rfl)

/-- Where a point lands outside the open cube the twist does nothing near it. -/
lemma outside_of_twisted_notMem (k : ℤ) {x : Space}
    (hx : bundleChart (fullTwist k x) ∉ modelBox) : 1 < x 0 ^ 2 + x 1 ^ 2 ∨ 1 < |x 2| := by
  simpa [fullTwist_radius, fullTwist_apply_two] using outside_of_chart_notMem hx

/-- Off the open cube the twisted graph shows in the chart what the graph shows. -/
theorem restrict_chartPicture_map_fullTwist {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {s : List (TangleEnd κ)} (h : T.IsDiscBundle 2 s) (k : ℤ) :
    (chartPicture ((RibbonPicture.ofGraph T).map (fullTwist k) :
        SpacePicture κ Coupon)).restrict modelBoxᶜ =
      (chartPicture (RibbonPicture.ofGraph T)).restrict modelBoxᶜ := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, hm⟩
    have e := bundleChartPoint_map_of_outside k (RibbonPicture.direction_proj T d hd)
      (outside_of_twisted_notMem k hm)
    simp only at hm ⊢
    rw [e] at hm ⊢
    exact ⟨⟨d, hd, rfl⟩, hm⟩
  · rintro ⟨⟨d, hd, rfl⟩, hm⟩
    exact ⟨⟨d, ⟨d, hd, bundleChartPoint_map_of_outside k (RibbonPicture.direction_proj T d hd)
      (outside_of_chart_notMem hm)⟩, rfl⟩, hm⟩
  all_goals
    have hfix : ∀ c q, q ∈ Icc (0 : ℝ × ℝ) 1 → fullTwist k (T.coupon c q) = T.coupon c q :=
      fun c q hq => (fullTwist_eventuallyEq_id_of_lt k (by
        by_contra! hn
        exact h.coupon_notMem c q hq ⟨hn.1.trans (by norm_num), hn.2.trans
          one_le_two⟩)).self_of_nhds
    rintro ⟨hc, p, hp⟩
  · obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩ := hc
    have he : ((bundleChart : Space → Space) ∘ fullTwist k ∘ fun q : Icc (0 : ℝ × ℝ) 1 =>
        T.coupon b q) = bundleChart ∘ fun q : Icc (0 : ℝ × ℝ) 1 => T.coupon b q :=
      funext fun q => congrArg bundleChart (hfix b q.1 q.2)
    exact ⟨⟨_, ⟨b, rfl⟩, Prod.ext he.symm rfl⟩, p, hp⟩
  · obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hc
    exact ⟨⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, Prod.ext (funext fun q => congrArg bundleChart (hfix b q.1 q.2))
      rfl⟩, p, hp⟩

namespace EmbeddedRibbonGraph.IsDiscBundle

variable {s : List (TangleEnd κ)}

/-- In the cube the twisted bundle shows the turned lines. -/
theorem restrict_chartPicture_fullTwist (h : T.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.domain a, T.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((T.band a u).2 : Space) = b • EuclideanSpace.single 0 1) (o : Bool) :
    (chartPicture ((RibbonPicture.ofGraph T).map (fullTwist (bif o then 1 else -1)) :
        SpacePicture κ Coupon)).restrict closedBox =
      (linesPicture s).map (turnAbout (twistAngle o)) := by
  set k : ℤ := bif o then 1 else -1
  have hcyl : ∀ x : Space, bundleChart (fullTwist k x) ∈ closedBox → x ∈ bundleCylinder 2 :=
    fun x hx => by
      simpa [bundleCylinder, fullTwist_radius, fullTwist_apply_two] using
        mem_bundleCylinder_of_chart (closedBox_subset_chartRegion hx)
  rw [← h.restrict_chartPicture hu]
  have key : ∀ d ∈ (RibbonPicture.ofGraph T).ribbons, d.framed.proj ∈ bundleCylinder 2 →
      bundleChartPoint ((tangentMap (𝓡 3) (𝓡 3) (fullTwist k) d.framed,
        tangentMap (𝓡 3) (𝓡 3) (fullTwist k) d.direction, d.colour) : RibbonPoint κ (𝓡 3) Space) =
      (tangentMap (𝓡 3) (𝓡 3) (turnAbout (twistAngle o)) (bundleChartPoint d).framed,
        tangentMap (𝓡 3) (𝓡 3) (turnAbout (twistAngle o)) (bundleChartPoint d).direction,
        (bundleChartPoint d).colour) := by
    rintro _ ⟨a, u, hua, r, -, rfl⟩ (hm : T.curve a u ∈ bundleCylinder 2)
    obtain ⟨j, h0, h1, -⟩ := h.exists_place a u hua hm
    have hr : (T.curve a u) 0 ^ 2 + (T.curve a u) 1 ^ 2 < 1 := by
      have := abs_lt.1 (abs_lanePlace_lt s.length j)
      rw [h0, h1]
      nlinarith
    have hw : T.curve a u ∉ twistWall := fun hw => hr.ne hw.1
    have hev : bundleChart ∘ fullTwist k =ᶠ[𝓝 (T.curve a u)]
        turnAbout (twistAngle o) ∘ bundleChart := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : Space => p 0 ^ 2 + p 1 ^ 2)
        continuous_const).mem_nhds hr] with p hp
      exact bundleChart_fullTwist o hp
    have hd : ∀ w : Space,
        bundleChart (mfderiv (𝓡 3) (𝓡 3) (fullTwist k) (T.curve a u) w) =
          mfderiv (𝓡 3) (𝓡 3) (turnAbout (twistAngle o)) (bundleChart (T.curve a u))
            (bundleChart w) := fun w => by
      have e := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
      rw [mfderiv_comp _ bundleChart.differentiableAt.mdifferentiableAt
          ((contDiffAt_fullTwist k hw).differentiableAt (by simp)).mdifferentiableAt,
        mfderiv_comp _ ((contDiff_turnAbout (contDiff_twistAngle o)).differentiable
          (by simp) _).mdifferentiableAt bundleChart.differentiableAt.mdifferentiableAt,
        mfderiv_bundleChart, mfderiv_bundleChart] at e
      exact DFunLike.congr_fun e w
    refine Prod.ext (Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_))
      (Prod.ext (Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)) rfl)
    · show (4 / 3 : ℝ) • mfderiv (𝓡 3) (𝓡 3) bundleChart _
          (mfderiv (𝓡 3) (𝓡 3) (fullTwist k) (T.curve a u) (T.band a u).2) =
        mfderiv (𝓡 3) (𝓡 3) (turnAbout (twistAngle o)) (bundleChart (T.curve a u))
          ((4 / 3 : ℝ) • mfderiv (𝓡 3) (𝓡 3) bundleChart (T.curve a u) (T.band a u).2)
      rw [mfderiv_bundleChart, mfderiv_bundleChart]
      refine (congrArg (fun w : Space => (4 / 3 : ℝ) • w) (hd _)).trans ?_
      exact (map_smul _ _ _).symm
    · show mfderiv (𝓡 3) (𝓡 3) bundleChart _
          (mfderiv (𝓡 3) (𝓡 3) (fullTwist k) (T.curve a u) (r • T.velocity a u)) =
        mfderiv (𝓡 3) (𝓡 3) (turnAbout (twistAngle o)) (bundleChart (T.curve a u))
          (mfderiv (𝓡 3) (𝓡 3) bundleChart (T.curve a u) (r • T.velocity a u))
      rw [mfderiv_bundleChart, mfderiv_bundleChart]
      exact hd _
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, hm⟩
    have hm' := hcyl _ hm
    refine ⟨bundleChartPoint d, ⟨⟨d, hd, rfl⟩, ?_⟩, (key d hd hm').symm⟩
    obtain ⟨a, u, hua, r, -, rfl⟩ := hd
    obtain ⟨j, c, -, hcur, -⟩ := h.exists_chartPoint hu hua hm'
    intro i
    show |bundleChart (T.curve a u) i| ≤ 1
    rw [hcur]
    have h1' : |bundleChart (fullTwist k (T.curve a u)) 1| ≤ 1 := hm 1
    fin_cases i
    · have := (abs_lane_lt j).le.trans (by norm_num : (3 / 8 : ℝ) ≤ 1)
      simpa [lane] using this
    · simpa [fullTwist_apply_two] using h1'
    · simp
  · rintro ⟨_, ⟨⟨d, hd, rfl⟩, hm⟩, rfl⟩
    have hm' := mem_bundleCylinder_of_chart (closedBox_subset_chartRegion hm)
    refine ⟨⟨_, ⟨d, hd, rfl⟩, key d hd hm'⟩, ?_⟩
    obtain ⟨a, u, hua, r, -, rfl⟩ := hd
    obtain ⟨j, h0, h1, -⟩ := h.exists_place a u hua hm'
    intro i
    obtain ⟨ht0, ht2⟩ := turnAbout_mem (twistAngle o) j (2 / 3 * T.curve a u 2)
    have hc : bundleChart (T.curve a u) = !₂[lane s.length j, 2 / 3 * T.curve a u 2, 0] := by
      ext i; fin_cases i <;> simp [lane, h0, h1]
    show |turnAbout (twistAngle o) (bundleChart (T.curve a u)) i| ≤ 1
    have h1 : |bundleChart (T.curve a u) 1| ≤ 1 := hm 1
    have h1' : |2 / 3 * T.curve a u 2| ≤ 1 := by simpa using h1
    rw [hc]
    fin_cases i
    exacts [ht0.le, by simpa using h1', ht2.le]
  · refine Eq.trans (subset_empty_iff.1 ?_) ((image_empty _).symm.trans (congrArg (Set.image _)
      (h.coupons_restrict_chartPicture closedBox_subset_chartRegion).symm))
    rintro _ ⟨⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, p, hp⟩
    exact h.coupon_notMem c p.1 p.2 (hcyl _ hp)

end EmbeddedRibbonGraph.IsDiscBundle

universe w

variable {V : Type w} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A bundle with unit framing and what the twist makes of it are isotopic to graphs that agree
off the open cube, where one shows the identity and the other a full turn, between straight
rows. -/
theorem ClosedEmbeddedRibbonGraph.exists_twist_drawing (o : Bool)
    {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space} {s : List (TangleEnd V)}
    (h : T.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) T.1 T'.1) :
    ∃ (S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
      (d : SlicedTangle V (CouponColour V) s s),
      T'.IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBox)
        (SlicedTangle.id s) ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox) d ∧
      SlicedTangle.WordIsotopic s s d.slices (RibbonLevel.fullTurnWord o s) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph T.bundleCharted.1) s (lane s.length) a b ∧
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  obtain ⟨T₁, hpic, -, huniq⟩ := T.exists_fullTwisted h.disjoint_twistWall (bif o then 1 else -1)
  have hS : (RibbonPicture.ofGraph T₁.bundleCharted.1).restrict closedBox =
      (linesPicture s).map (turnAbout (twistAngle o)) := by
    rw [ofGraph_bundleCharted, hpic]
    exact h.restrict_chartPicture_fullTwist hu o
  have hout : (RibbonPicture.ofGraph T₁.bundleCharted.1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ := by
    rw [ofGraph_bundleCharted, hpic, ofGraph_bundleCharted]
    exact restrict_chartPicture_map_fullTwist h _
  obtain ⟨S, d, hiso, hsame, hd, hword⟩ :=
    exists_drawing_of_turned o isHeightPath_twistProfile monotone_twistProfile hS
  refine ⟨S, d, ?_, hsame.trans hout, ?_, hd, hword, fun a b ha hb hab => ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (huniq T' hc))
      (Relation.EqvGen.trans _ _ _ T₁.isIsotopic_bundleCharted hiso)
  · rw [ofGraph_bundleCharted, h.restrict_chartPicture hu]
    exact isDrawing_linesPicture s
  · have hrow : IsStraightRow (RibbonPicture.ofGraph T.bundleCharted.1) s (lane s.length) a b := by
      rw [ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
    refine ⟨hrow, hrow.congr ?_⟩
    have hK : columnBox a b ⊆ modelBoxᶜ := fun z hz hm => by
      have := abs_lt.1 (hm 1)
      rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
    have hrr : ∀ P : SpacePicture V (CouponColour V),
        (P.restrict modelBoxᶜ).restrict (columnBox a b) = P.restrict (columnBox a b) := fun P =>
      Prod.ext (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hK hx.2⟩, hx.2⟩⟩)
        (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
          fun hx => ⟨⟨hx.1, hx.2.imp fun _ hp => hK hp⟩, hx.2⟩⟩)
    rw [← hrr, hsame.trans hout, hrr]

end Canon

end

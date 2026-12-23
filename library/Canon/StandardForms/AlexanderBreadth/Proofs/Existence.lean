/-
The surface of Seifert's algorithm exists over every connected code.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.Lemmas.Diagram.PresentsErase
import Canon.StandardForms.AlexanderBreadth
import Canon.StandardForms.AlexanderBreadth.Proofs.BottomPlane
import Canon.StandardForms.AlexanderBreadth.Proofs.DomeDisc

/-!
# Discs and bands over every diagram

For a connected code of the projection of a link, the surface of Seifert's algorithm of the library
in period one, over the link at the heights of the edges of the bands, is in the position of discs
and bands: its domes are the discs, above the plane, and its twisted pieces are the bands, below.

## Main results

* `StandardForms.AlexanderBreadth.exists_isWindow`: the windows of a frame.
* `StandardForms.AlexanderBreadth.exists_discs`: the domes as discs with the smoothed boundary.
* `StandardForms.AlexanderBreadth.exists_isDiscBandPosition`: the position.
-/

noncomputable section

open Set Diagram
open scoped Manifold ContDiff Real

namespace StandardForms.AlexanderBreadth

open Canon (openSquare mem_openSquare)
open Diagram.PlaneDiagram (lift square)
open Canon.LinkDiagram (ProjectionFrame branchSign)
open Canon.SeifertBand (spacePoint width gap extent excess param piece)

/-- The gap of the smoothing is at most what is left of the window. -/
theorem gap_le {q : ℝ} (hq : |q| ≤ 1) : gap q ≤ 1 - q ^ 2 := by
  have key : ∀ x : ℝ, 0 ≤ x → expNegInvGlue x ≤ x := fun x hx => by
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · simp only [expNegInvGlue, hpos.not_ge, if_false]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
      linarith [Real.add_one_le_exp x⁻¹]
  exact (key _ (expNegInvGlue.nonneg _)).trans
    (key _ (sub_nonneg.2 ((sq_le_one_iff_abs_le_one q).2 hq)))

/-- The extreme value of the band at every slope is at most one. -/
theorem extent_le_one {m : ℝ} (hm : |m| ≤ 1) : extent m ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := Canon.SeifertBand.extent_spec hm
  have hgap := gap_le h1
  unfold Canon.SeifertBand.excess at h2
  nlinarith [mul_pow m (extent m) 2]

/-- The squared width is at most one inside the window. -/
theorem width_le_one {q : ℝ} (hq : |q| ≤ 1) : width q ≤ 1 := by
  rw [width, Real.sqrt_le_one]
  linarith [gap_le hq]

/-- At the slopes of the two branches the band reaches the corners of the window. -/
theorem extent_branchSign (b : Bool) : extent (branchSign b) = 1 := by
  have h : |branchSign b| ≤ 1 := by
    rcases Canon.LinkDiagram.branchSign_cases b with h | h <;> simp [h]
  refine (Canon.SeifertBand.eq_extent h zero_le_one (by simpa using h) ?_).symm
  rcases Canon.LinkDiagram.branchSign_cases b with h | h <;>
    simp [Canon.SeifertBand.excess, h, Canon.SeifertBand.gap_eq_zero]

/-- The sides of the band at the slopes of the branches are the edges. -/
theorem param_branchSign (b : Bool) (s : ℝ) :
    param (branchSign b, s) =
      (branchSign b * (branchSign b * s), branchSign b * s,
        Canon.SeifertBand.edgeHeight (branchSign b) (branchSign b * s)) := by
  have hb := Canon.LinkDiagram.branchSign_cases b
  have hm : |branchSign b| ≤ 1 := by rcases hb with h | h <;> simp [h]
  have h1 := Canon.SeifertBand.bend_edgeHeight hb (branchSign b * s)
  have h2 : excess (branchSign b) (s * extent (branchSign b)) = gap (branchSign b * s) := by
    rw [extent_branchSign, mul_one]
    rcases hb with h | h <;> simp [Canon.SeifertBand.excess, h]
  have h3 := Canon.SeifertBand.inv_log_bend
    (Canon.SeifertBand.edgeHeight_nonpos hb (branchSign b * s))
  rw [h1] at h3
  unfold param
  dsimp only
  rw [h2, h3, extent_branchSign, mul_one]
  rcases hb with h | h <;> simp [h]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : PlaneDiagram n}
  {C : Canon.LinkDiagram}

/-- The point of the plane with given coordinates, as a pair. -/
theorem vertProj_spacePoint (x : ℝ × ℝ) (z : ℝ) :
    vertProj (spacePoint x z) = !₂[x.1, x.2] ∧ lift !₂[x.1, x.2] 0 = spacePoint x 0 := by
  constructor <;> ext j <;> fin_cases j <;> simp [vertProj, Diagram.PlaneDiagram.lift, spacePoint]

/-- Two points of the plane with the same coordinates are equal. -/
theorem pair_injective :
    Function.Injective fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) :=
  fun x y h => Prod.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h)

/-- The point of the plane depends continuously on its coordinates. -/
theorem continuous_pair :
    Continuous fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) := by
  fun_prop

/-- The shadow of the form of period one is the plane diagram. -/
theorem pair_shadow (hP : P.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    (!₂[(L.toPeriodOne.shadow i t).1, (L.toPeriodOne.shadow i t).2] : EuclideanSpace ℝ (Fin 2)) =
      P i (2 * π * t) := by
  rw [shadow_toPeriodOne hP]
  ext j
  fin_cases j <;> simp

/-- A point of the plane diagram is the shadow at the parameter in period one. -/
theorem pair_shadow_div (hP : P.IsProjectionOf L) (i : Fin n) (s : ℝ) :
    (!₂[(L.toPeriodOne.shadow i (s / (2 * π))).1, (L.toPeriodOne.shadow i (s / (2 * π))).2] :
      EuclideanSpace ℝ (Fin 2)) = P i s := by
  rw [pair_shadow hP, mul_div_cancel₀ s (by positivity : (2 * π) ≠ 0)]

/-- A point of the plane diagram in the window of a frame lies on one of the diagonals, at the
parameter of that branch. -/
theorem exists_branch_of_mem (F : ProjectionFrame C L.toPeriodOne) {c : Fin C.numCrossings}
    {w : ℝ × ℝ} (hw : w ∈ square) {i : Fin n} {t : ℝ}
    (h : L.toPeriodOne.shadow i t = F.chart c w) :
    ∃ b q, |q| ≤ 1 ∧ w = (branchSign b * q, q) ∧ (F.strand (c, b)).1 = i ∧
      ∃ k : ℤ, t = (F.strand (c, b)).2 + F.size * q + k := by
  have hq : |w.2| ≤ 1 := abs_le.2 hw.2
  have hw3 : w ∈ openSquare 3 := mem_openSquare.2
    ⟨lt_of_le_of_lt (abs_le.2 hw.1) (by norm_num), lt_of_le_of_lt hq (by norm_num)⟩
  rcases F.eq_axis c w hw3 (i, t) h with ⟨h1, h2, k, h3⟩ | ⟨h1, h2, k, h3⟩
  · exact ⟨true, w.2, hq, Prod.ext (by simp [branchSign, h1]) rfl, h2.symm, -k,
      by simp only at h3; push_cast; linarith⟩
  · exact ⟨false, w.2, hq, Prod.ext (by simp [branchSign, h1]) rfl, h2.symm, -k,
      by simp only at h3; push_cast; linarith⟩

/-- **The windows of a frame are windows of the plane diagram.** -/
theorem exists_isWindow (hP : P.IsProjectionOf L) (F : ProjectionFrame C L.toPeriodOne)
    (c : Fin C.numCrossings) :
    IsWindow P !₂[(F.chart c (0, 0)).1, (F.chart c (0, 0)).2]
      (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) width := by
  have hsq : ∀ {p}, p ∈ square → p ∈ openSquare 3 := fun {p} hp => mem_openSquare.2
    ⟨lt_of_le_of_lt (abs_le.2 hp.1) (by norm_num), lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num)⟩
  have hbr : ∀ b q, (!₂[(F.chart c (branchSign b * q, q)).1,
      (F.chart c (branchSign b * q, q)).2] : EuclideanSpace ℝ (Fin 2)) =
      P (F.strand (c, b)).1 (2 * π * ((F.strand (c, b)).2 + F.size * q)) := fun b q => by
    rw [F.chart_branch]
    exact pair_shadow hP _ _
  have hmono : ∀ b, StrictMono fun q => 2 * π * ((F.strand (c, b)).2 + F.size * q) :=
    fun b x y h => mul_lt_mul_of_pos_left
      (by linarith [mul_lt_mul_of_pos_left h F.size_pos]) (by positivity)
  refine ⟨?_, fun p hp q hq h => F.injOn_window c (hsq hp) (hsq hq) (pair_injective h), rfl, ?_,
    ⟨(F.strand (c, true)).1, (F.strand (c, false)).1, _, _, (hmono true).strictMonoOn _,
      (hmono false).strictMonoOn _, ?_, ?_, fun y _ => ⟨?_, ?_⟩⟩,
    Canon.SeifertBand.contDiff_width.continuous.continuousOn, ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · exact (continuous_pair.comp (F.contDiff_chart c).continuous).continuousOn
  · ext p
    constructor
    · rintro ⟨hp, w, hw, rfl⟩
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
      rw [← pair_shadow_div hP] at ht
      obtain ⟨b, q, hq, rfl, -⟩ := exists_branch_of_mem F hw (pair_injective ht)
      exact mem_image_of_mem _ ⟨hw, Canon.LinkDiagram.branchSign_mul_abs b q⟩
    · rintro ⟨w, ⟨hw, habs⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hw⟩
      obtain ⟨b, hb⟩ : ∃ b, w.1 = branchSign b * w.2 := by
        rcases abs_eq_abs.1 habs with h | h
        · exact ⟨true, by simp [branchSign, h]⟩
        · exact ⟨false, by simp [branchSign, h]⟩
      refine mem_iUnion.2 ⟨(F.strand (c, b)).1,
        2 * π * ((F.strand (c, b)).2 + F.size * w.2), ?_⟩
      rw [← hbr b w.2, ← hb]
  · exact (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  · exact (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  · simpa [branchSign] using (hbr true y).symm
  · simpa [branchSign] using (hbr false y).symm
  · simpa using Canon.SeifertBand.width_eq_abs (q := -1) (by norm_num)
  · simpa using Canon.SeifertBand.width_eq_abs (q := 1) (by norm_num)
  · exact Canon.SeifertBand.abs_lt_width ((sq_lt_one_iff_abs_lt_one y).2 (abs_lt.2 hy))
  · exact width_le_one (abs_lt.2 hy).le

/-- **The boundaries of the domes are the smoothed diagram**: the diagram outside the windows and
the arcs of the smoothings. -/
theorem iUnion_range_loop_eq (hP : P.IsProjectionOf L) (F : ProjectionFrame C L.toPeriodOne) :
    (fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2))) '' (⋃ k, range (F.loop k)) =
      ((⋃ i, range (P i)) \ ⋃ c, (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) '' square) ∪
        ⋃ c, smoothingArcs (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) width := by
  have harcs : ∀ c b q, |q| ≤ 1 →
      (!₂[(F.arc (c, b) q).1, (F.arc (c, b) q).2] : EuclideanSpace ℝ (Fin 2)) ∈
        smoothingArcs (fun p => !₂[(F.chart c p).1, (F.chart c p).2]) width := by
    intro c b q hq
    cases b
    · exact Or.inr ⟨q, abs_le.1 hq, by simp [Canon.LinkDiagram.ProjectionFrame.arc, branchSign]⟩
    · exact Or.inl ⟨q, abs_le.1 hq, by simp [Canon.LinkDiagram.ProjectionFrame.arc, branchSign]⟩
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    rcases F.mem_image_or_corner k hk with h | ⟨c, b, q, hq, rfl⟩
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      have hsh : L.toPeriodOne.shadow i t = x := congrArg Canon.SeifertBand.ground ht
      have hz : F.bottomHeight i t = 0 := congrArg (fun y => y 2) ht
      subst hsh
      by_cases hin : ∃ c, ∃ w ∈ square, L.toPeriodOne.shadow i t = F.chart c w
      · obtain ⟨c, w, hw, he⟩ := hin
        obtain ⟨b, q, hq, rfl, hi, m, hm⟩ := exists_branch_of_mem F hw he
        have hedge : Canon.SeifertBand.edgeHeight (branchSign b) q = 0 := by
          rw [← F.bottomHeight_near (c, b) (hq.trans (by norm_num)), hi]
          rw [hm] at hz
          refine Eq.trans ?_ hz
          simpa using ((F.periodic_bottomHeight i).int_mul m _).symm
        have hq1 : 1 ≤ |q| := by
          by_contra! hlt
          exact (Canon.SeifertBand.edgeHeight_neg (Canon.LinkDiagram.branchSign_cases b)
            ((sq_lt_one_iff_abs_lt_one q).2 hlt)).ne hedge
        refine Or.inr (mem_iUnion.2 ⟨c, ?_⟩)
        show (!₂[(L.toPeriodOne.shadow i t).1, (L.toPeriodOne.shadow i t).2] :
          EuclideanSpace ℝ (Fin 2)) ∈ _
        rw [he]
        rcases le_abs.1 hq1 with h1 | h1
        · have h : F.chart c (branchSign b * q, q) = F.arc (c, b) q := by
            rw [F.arc_of_one_le (c, b) h1, F.chart_branch]
          rw [h]
          exact harcs c b q hq
        · have h : F.chart c (branchSign b * q, q) = F.arc (c, !b) q := by
            rw [F.arc_of_le_neg_one (c, !b) (by linarith), Bool.not_not, F.chart_branch]
          rw [h]
          exact harcs c (!b) q hq
      · refine Or.inl ⟨mem_iUnion.2 ⟨i, 2 * π * t, (pair_shadow hP i t).symm⟩, ?_⟩
        rw [mem_iUnion]
        rintro ⟨c, w, hw, he⟩
        exact hin ⟨c, w, hw, (pair_injective he).symm⟩
    · exact Or.inr (mem_iUnion.2 ⟨c, harcs c b q hq.le⟩)
  · rintro p (⟨hp, hout⟩ | hp)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
      have hfoot := F.exists_foot i (s / (2 * π)) fun x q k hx hq he => by
        refine hout (mem_iUnion.2 ⟨x.1, (branchSign x.2 * q, q),
          ⟨abs_le.1 (by rw [Canon.LinkDiagram.branchSign_mul_abs]; exact hq), abs_le.1 hq⟩, ?_⟩)
        rw [← pair_shadow_div hP i s, he, ← hx]
        simp only [F.chart_branch x.1 x.2 q, Canon.Link.shadow_add_int]
      obtain ⟨-, -, k, t, ht, -⟩ := hfoot
      exact ⟨_, mem_iUnion.2 ⟨k, t, ht⟩, pair_shadow_div hP i s⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      have key : ∀ b q, |q| ≤ 1 →
          (!₂[(F.arc (c, b) q).1, (F.arc (c, b) q).2] : EuclideanSpace ℝ (Fin 2)) ∈
            (fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2))) ''
              ⋃ k, range (F.loop k) := fun b q hq => by
        obtain ⟨t, ht, -⟩ := F.exists_loop_eq_arc c b (lt_of_le_of_lt hq one_lt_two)
        exact ⟨_, mem_iUnion.2 ⟨_, t, ht⟩, rfl⟩
      rcases hc with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simpa [Canon.LinkDiagram.ProjectionFrame.arc, branchSign] using key true q (abs_le.2 hq)
      · simpa [Canon.LinkDiagram.ProjectionFrame.arc, branchSign] using key false q (abs_le.2 hq)

/-- **The domes are discs above the plane** with the Seifert circles for their boundaries. -/
theorem exists_discs (F : ProjectionFrame C L.toPeriodOne) :
    ∃ Δ : F.SeifertCircle → Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3),
      (∀ k, Topology.IsEmbedding (Δ k)) ∧ (∀ k, range (Δ k) = F.dome k) ∧
        (∀ k z, 0 ≤ Δ k z 2 ∧ (Δ k z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) ∧
        ∀ k, Δ k '' {z | ‖(z : ℂ)‖ = 1} = (fun x => spacePoint x 0) '' range (F.loop k) := by
  choose f hf hfi hfd hf0 using fun k => exists_domeDisc F k
  set e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have he : ∀ z : Metric.closedBall (0 : ℂ) 1,
      e z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_closedBall_zero_iff, e.norm_map]
    exact mem_closedBall_zero_iff.1 z.2
  refine ⟨fun k z => f k (e z), fun k => ?_, fun k => ?_, fun k z => ⟨?_, ?_⟩, fun k => ?_⟩
  · refine ((hf k).comp_continuous (e.continuous.comp continuous_subtype_val) he
      ).isClosedEmbedding ?_ |>.isEmbedding
    exact fun z z' h => Subtype.ext (e.injective (hfi k (he z) (he z') h))
  · rw [← hfd k]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem _ (he z)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨e.symm x, by simpa [mem_closedBall_zero_iff] using hx⟩, by simp⟩
  · have : f k (e z) ∈ F.dome k := hfd k ▸ mem_image_of_mem _ (he z)
    exact this.1
  · rw [hf0 k _ (he z), e.norm_map]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hdome : f k (e z) ∈ F.dome k := hfd k ▸ mem_image_of_mem _ (he z)
      have hz0 : f k (e z) 2 = 0 := (hf0 k _ (he z)).2 (by rw [e.norm_map]; exact hz)
      refine ⟨_, ((F.mem_dome_iff_of_le (by linarith [F.one_le_capStart k])).1 hdome).2, ?_⟩
      show spacePoint _ 0 = _
      rw [← hz0, Canon.SeifertBand.spacePoint_ground]
    · rintro ⟨x, hx, rfl⟩
      have hdome : spacePoint x 0 ∈ F.dome k := by
        rw [F.mem_dome_iff_of_le (by simpa using le_trans zero_le_one (F.one_le_capStart k))]
        exact ⟨by simp, by rw [Canon.SeifertBand.ground_spacePoint]; exact hx⟩
      rw [← hfd k] at hdome
      obtain ⟨w, hw, hwx⟩ := hdome
      refine ⟨⟨e.symm w, by simpa [mem_closedBall_zero_iff] using hw⟩, ?_, by simpa using hwx⟩
      show ‖e.symm w‖ = 1
      rw [e.symm.norm_map]
      exact (hf0 k w hw).1 (by rw [hwx]; simp)

/-- **The band over a window**: a square below the plane over the window, touching it only in the
arcs of the smoothing, whose free sides are the edges. -/
theorem band_spec (F : ProjectionFrame C L.toPeriodOne) (c : Fin C.numCrossings) :
    let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[(F.chart c p).1, (F.chart c p).2]
    let β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => F.bandPoint c (param p)
    ContinuousOn β square ∧ InjOn β square ∧
      (∀ p ∈ square, vertProj (β p) ∈ φ '' square ∧ β p 2 ≤ 0 ∧ (β p 2 = 0 → |p.2| = 1)) ∧
      β '' (Icc (-1) 1 ×ˢ {1}) = (fun y => lift (φ (width y, y)) 0) '' Icc (-1) 1 ∧
      β '' (Icc (-1) 1 ×ˢ {-1}) = (fun y => lift (φ (-width y, y)) 0) '' Icc (-1) 1 ∧
      β '' square = F.band c := by
  intro φ β
  have hmem : ∀ {p}, p ∈ square → param p ∈ piece := fun {p} hp =>
    Canon.SeifertBand.param_image ▸ mem_image_of_mem _ hp
  have hcoord : ∀ {p}, p ∈ square → ((param p).1, (param p).2.1) ∈ openSquare 3 := fun hp =>
    (ProjectionFrame.mem_openSquare_of_mem_piece (hmem hp)).1
  have hone : ∀ {p}, p ∈ square → |(param p).1| ≤ 1 ∧ |(param p).2.1| ≤ 1 := by
    rintro ⟨m, s⟩ ⟨hm, hs⟩
    have hm' : |m| ≤ 1 := abs_le.2 hm
    have hs' : |s| ≤ 1 := abs_le.2 hs
    have h1 : |s * extent m| ≤ 1 := by
      rw [abs_mul, abs_of_pos (Canon.SeifertBand.extent_pos hm')]
      exact mul_le_one₀ hs' (Canon.SeifertBand.extent_pos hm').le (extent_le_one hm')
    exact ⟨h1, by rw [param, abs_mul]; exact mul_le_one₀ hm' (abs_nonneg _) h1⟩
  have hend : ∀ b, β '' (Icc (-1) 1 ×ˢ {branchSign b}) =
      (fun y => lift (φ (branchSign b * width y, y)) 0) '' Icc (-1) 1 := by
    intro b
    have hb1 : |branchSign b| = 1 := by
      rcases Canon.LinkDiagram.branchSign_cases b with h | h <;> simp [h]
    have hval : ∀ q, F.bandPoint c (branchSign b * width q, q, 0) =
        lift (φ (branchSign b * width q, q)) 0 := fun q => (vertProj_spacePoint _ 0).2.symm
    apply subset_antisymm
    · rintro _ ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩
      obtain rfl : s = branchSign b := hs
      have hp : (m, branchSign b) ∈ square := ⟨hm, abs_le.1 hb1.le⟩
      have hm' : |m| ≤ 1 := abs_le.2 hm
      have hz : (param (m, branchSign b)).2.2 = 0 := by
        have h0 : excess m (branchSign b * extent m) = 0 := by
          rcases Canon.LinkDiagram.branchSign_cases b with h | h <;>
            simp [h, Canon.SeifertBand.excess_neg, (Canon.SeifertBand.extent_spec hm').2.2]
        simp [param, h0]
      obtain ⟨h1, h2⟩ := ProjectionFrame.corner_of_mem_piece (hmem hp) hz
      refine ⟨(param (m, branchSign b)).2.1, abs_le.1 h2, ?_⟩
      show lift (φ _) 0 = F.bandPoint c (param (m, branchSign b))
      rw [← hval]
      congr 1
      refine Prod.ext ?_ (Prod.ext rfl hz.symm)
      rcases Canon.LinkDiagram.branchSign_cases b with h | h <;> rw [h] at h1 ⊢
      · rw [← h1, one_mul, abs_of_pos]
        simpa [param] using Canon.SeifertBand.extent_pos hm'
      · rw [← h1, neg_one_mul, abs_of_neg, neg_neg]
        simpa [param] using Canon.SeifertBand.extent_pos hm'
    · rintro _ ⟨q, hq, rfl⟩
      have hpiece : (branchSign b * width q, q, (0 : ℝ)) ∈ piece := Or.inr ⟨rfl,
        by simp [abs_mul, hb1, abs_of_pos (Canon.SeifertBand.width_pos q)],
        abs_le.2 hq⟩
      rw [← Canon.SeifertBand.param_image] at hpiece
      obtain ⟨⟨m, s⟩, ⟨hm, hs⟩, hms⟩ := hpiece
      have hm' : |m| ≤ 1 := abs_le.2 hm
      have hs' : |s| ≤ 1 := abs_le.2 hs
      refine ⟨(m, s), ⟨hm, ?_⟩, ?_⟩
      · -- at height zero the fraction is an end
        have hbend := Canon.SeifertBand.bend_param_snd hm' hs'
        rw [hms] at hbend
        have h0 : excess m (s * extent m) = 0 := by
          have : (1 + m / 2) ≠ 0 := (Canon.SeifertBand.one_add_half_pos hm').ne'
          simpa [Canon.SeifertBand.bend, this] using hbend.symm
        have h1 := congrArg Prod.fst hms
        simp only [param] at h1
        have hE := Canon.SeifertBand.extent_pos hm'
        have hs1 : |s * extent m| = extent m := by
          refine Canon.SeifertBand.eq_extent hm' (abs_nonneg _) ?_ ?_
          · rw [abs_mul, abs_abs, ← abs_mul, ← show q = m * (s * extent m) from
              (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hms).symm]
            exact abs_le.2 hq
          · rcases abs_choice (s * extent m) with h | h <;>
              simp [h, Canon.SeifertBand.excess_neg, h0]
        show s = branchSign b
        have hw := Canon.SeifertBand.width_pos q
        rcases Canon.LinkDiagram.branchSign_cases b with h | h <;> rw [h] at h1 ⊢
        · rw [abs_of_pos (by linarith)] at hs1
          nlinarith
        · rw [abs_of_neg (by linarith)] at hs1
          nlinarith
      · show F.bandPoint c (param (m, s)) = _
        rw [hms]
        exact hval q
  refine ⟨(F.continuous_bandPoint c).comp_continuousOn Canon.SeifertBand.continuousOn_param,
    fun p hp q hq h => Canon.SeifertBand.param_injOn hp hq ?_, fun p hp => ⟨?_, ?_, ?_⟩,
    by simpa [branchSign] using hend true, by simpa [branchSign] using hend false, ?_⟩
  · have h' := congrArg (F.bandCoord c) h
    rwa [F.bandCoord_bandPoint c (hcoord hp), F.bandCoord_bandPoint c (hcoord hq)] at h'
  · exact ⟨_, ⟨abs_le.1 (hone hp).1, abs_le.1 (hone hp).2⟩, (vertProj_spacePoint _ _).1.symm⟩
  · exact (Canon.SeifertBand.piece_bounds (hmem hp)).2.2
  · intro hz
    obtain ⟨m, s⟩ := p
    have hm' : |m| ≤ 1 := abs_le.2 hp.1
    have hs' : |s| ≤ 1 := abs_le.2 hp.2
    have hz' : (param (m, s)).2.2 = 0 := hz
    have hbend := Canon.SeifertBand.bend_param_snd hm' hs'
    rw [hz'] at hbend
    have h0 : excess m (s * extent m) = 0 := by
      have : (1 + m / 2) ≠ 0 := (Canon.SeifertBand.one_add_half_pos hm').ne'
      simpa [Canon.SeifertBand.bend, this] using hbend.symm
    have hE := Canon.SeifertBand.extent_pos hm'
    have hle : |s * extent m| ≤ extent m := by
      rw [abs_mul, abs_of_pos hE]
      exact mul_le_of_le_one_left hE.le hs'
    have h1 : |s * extent m| = extent m := by
      refine Canon.SeifertBand.eq_extent hm' (abs_nonneg _) ?_ ?_
      · rw [abs_mul, abs_abs]
        refine le_trans (mul_le_mul_of_nonneg_left hle (abs_nonneg m)) ?_
        rw [← abs_of_pos hE, ← abs_mul]
        exact (Canon.SeifertBand.extent_spec hm').2.1
      · rcases abs_choice (s * extent m) with h | h <;>
          simp [h, Canon.SeifertBand.excess_neg, h0]
    show |s| = 1
    rw [abs_mul, abs_of_pos hE] at h1
    exact mul_eq_right₀ hE.ne' |>.1 h1
  · show (fun p => F.bandPoint c (param p)) '' Canon.SeifertBand.square = _
    rw [ProjectionFrame.band, ← Canon.SeifertBand.param_image, image_image]

/-- A point of the link at the heights of the edges. -/
theorem bottomPlane_apply (F : ProjectionFrame C L.toPeriodOne)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL₀ : ∀ i t, L₀ i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * π))]) (i : Fin n)
    (t : ℝ) :
    L₀ i (2 * π * t) = spacePoint (L.toPeriodOne.shadow i t) (F.bottomHeight i t) := by
  rw [hL₀, mul_div_cancel_left₀ t (by positivity : (2 * π) ≠ 0)]
  rfl

/-- The free sides of the band are the link over the window. -/
theorem band_sides (F : ProjectionFrame C L.toPeriodOne)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL₀ : ∀ i t, L₀ i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * π))])
    (c : Fin C.numCrossings) :
    (fun p => F.bandPoint c (param p)) '' ({-1, 1} ×ˢ Icc (-1) 1) =
      L₀.carrier ∩ vertProj ⁻¹'
        ((fun p =>
          (!₂[(F.chart c p).1, (F.chart c p).2] : EuclideanSpace ℝ (Fin 2))) '' square) := by
  apply subset_antisymm
  · rintro _ ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = branchSign b := by
      rcases hm with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hs' : |s| ≤ 1 := abs_le.2 hs
    set q := branchSign b * s
    have hq : |q| ≤ 1 := by rwa [Canon.LinkDiagram.branchSign_mul_abs]
    have he : F.bandPoint c (param (branchSign b, s)) =
        L₀ (F.strand (c, b)).1 (2 * π * ((F.strand (c, b)).2 + F.size * q)) := by
      rw [param_branchSign b s]
      refine Eq.trans ?_ (bottomPlane_apply F hL₀ _ _).symm
      have := F.curve_window c b (q := q) (hq.trans (by norm_num)) 0
      rw [Int.cast_zero, add_zero, F.bottomLink_curve_eq] at this
      exact this.symm
    refine ⟨?_, ?_⟩
    · show F.bandPoint c (param (branchSign b, s)) ∈ L₀.carrier
      rw [he]
      exact mem_iUnion.2 ⟨_, mem_range_self _⟩
    · simp only [mem_preimage, param_branchSign b s]
      exact ⟨(branchSign b * q, q),
        ⟨abs_le.1 (by rw [Canon.LinkDiagram.branchSign_mul_abs]; exact hq), abs_le.1 hq⟩,
        (vertProj_spacePoint _ _).1.symm⟩
  · rintro y ⟨hy, w, hw, hwy⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨u, rfl⟩ : ∃ u, t = 2 * π * u :=
      ⟨t / (2 * π), (mul_div_cancel₀ t (by positivity : (2 * π) ≠ 0)).symm⟩
    rw [bottomPlane_apply F hL₀, (vertProj_spacePoint _ _).1] at hwy
    rw [bottomPlane_apply F hL₀]
    obtain ⟨b, q, hq, rfl, rfl, k, rfl⟩ := exists_branch_of_mem F hw (pair_injective hwy).symm
    refine ⟨(branchSign b, branchSign b * q), ⟨?_, abs_le.1 ?_⟩, ?_⟩
    · cases b <;> simp [branchSign]
    · rw [Canon.LinkDiagram.branchSign_mul_abs]
      exact hq
    · show F.bandPoint c (param (branchSign b, branchSign b * q)) = _
      rw [param_branchSign b,
        show branchSign b * (branchSign b * q) = q by
          rcases Canon.LinkDiagram.branchSign_cases b with h | h <;> simp [h]]
      exact ((F.bottomLink_curve_eq _ _).symm.trans
        (F.curve_window c b (hq.trans (by norm_num)) k)).symm

/-- Off the windows the link at the heights of the edges is in the plane. -/
theorem height_eq_zero_of_notMem (F : ProjectionFrame C L.toPeriodOne)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL₀ : ∀ i t, L₀ i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * π))])
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ L₀.carrier)
    (h : ∀ c, vertProj p ∉
      (fun p => (!₂[(F.chart c p).1, (F.chart c p).2] : EuclideanSpace ℝ (Fin 2))) '' square) :
    p 2 = 0 := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * π * u :=
    ⟨t / (2 * π), (mul_div_cancel₀ t (by positivity : (2 * π) ≠ 0)).symm⟩
  rw [bottomPlane_apply F hL₀] at h ⊢
  show F.bottomHeight i u = 0
  refine F.bottomHeight_eq_zero fun x q k hx hq he => h x.1 ?_
  refine ⟨(branchSign x.2 * q, q),
    ⟨abs_le.1 (by rw [Canon.LinkDiagram.branchSign_mul_abs]; exact hq.le), abs_le.1 hq.le⟩, ?_⟩
  rw [(vertProj_spacePoint _ _).1, he, ← hx]
  simp only [F.chart_branch x.1 x.2 q, Canon.Link.shadow_add_int]

/-- The centres of the windows are the crossings of the plane diagram, each once. -/
theorem bijOn_centre (hP : P.IsProjectionOf L) (F : ProjectionFrame C L.toPeriodOne) :
    BijOn (fun c => (!₂[(F.chart c (0, 0)).1, (F.chart c (0, 0)).2] : EuclideanSpace ℝ (Fin 2)))
      univ P.crossings := by
  have h0 : ∀ c b, (!₂[(F.chart c (0, 0)).1, (F.chart c (0, 0)).2] : EuclideanSpace ℝ (Fin 2)) =
      P (F.strand (c, b)).1 (2 * π * (F.strand (c, b)).2) := fun c b => by
    have h := F.chart_branch c b 0
    simp only [mul_zero, add_zero] at h
    rw [h]
    exact pair_shadow hP _ _
  refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun p hp => ?_⟩
  · show (!₂[(F.chart c (0, 0)).1, (F.chart c (0, 0)).2] : EuclideanSpace ℝ (Fin 2)) ∈ P.crossings
    rw [h0 c true]
    exact (isDoublePoint_toPeriodOne_iff hP _ _).1 (F.isDoublePoint_strand (c, true))
  · by_contra hne
    exact disjoint_left.1 (F.disjoint_window c c' hne)
      ⟨(0, 0), ProjectionFrame.zero_mem_openSquare, rfl⟩
      ⟨(0, 0), ProjectionFrame.zero_mem_openSquare, (pair_injective h).symm⟩
  · obtain ⟨i, j, s, t, hs, ht, hne⟩ := hp
    subst hs
    obtain ⟨⟨c, b⟩, hcb⟩ := (F.isVia.2.1 (i, Int.fract (s / (2 * π)))).2
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        (isDoublePoint_toPeriodOne_iff hP _ _).2 (by
          rw [P.apply_eq_of_sameParam (sameParam_fract i s)]
          exact ⟨i, j, s, t, rfl, ht, hne⟩)⟩
    refine ⟨c, mem_univ c, ?_⟩
    show (!₂[(F.chart c (0, 0)).1, (F.chart c (0, 0)).2] : EuclideanSpace ℝ (Fin 2)) = P i s
    rw [h0 c b, hcb]
    exact P.apply_eq_of_sameParam (sameParam_fract i s)

/-- **Seifert's algorithm gives discs and bands.**  Over a connected code of the plane diagram of a
link there is an oriented surface of an isotopic link with the same plane diagram which consists
of discs and bands in the position of the algorithm. -/
theorem exists_isDiscBandPosition {D : PD} {o : D.Orientation} {comp : D.Dart → Fin n}
    {par : D.Dart → ℝ} (hm : D.IsMarking o P comp par) (hP : P.IsProjectionOf L)
    (hconn : D.IsConnected) :
    ∃ (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F₀ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      L.IsotopicB L₀ ∧ P.IsProjectionOf L₀ ∧ Knot.IsSeifertMatrix.IsOrientedSurface L₀ F₀ ν ∧
        IsDiscBandPosition D o P L₀ F₀ := by
  classical
  obtain ⟨strand, -, hvia⟩ := hm.exists_isProjectionVia hP
  obtain ⟨F⟩ := Canon.LinkDiagram.IsProjectionOf.nonempty_frame
    (D := D.toLinkDiagram o) ⟨hP.isGeneric_toPeriodOne, strand, hvia⟩
  obtain ⟨L₀, hiso, hproj, hone, hL₀⟩ := exists_bottomPlaneLink hP F
  set S := F.seifertSurface (hconn.toLinkDiagram o)
  obtain ⟨ν, hν⟩ : ∃ ν, Knot.IsSeifertMatrix.IsOrientedSurface L₀ F.seifertCarrier ν := by
    have key : ∀ M : Canon.Link, M = L₀.toPeriodOne → ∀ S : Canon.SeifertSurface M,
        ∃ ν, Knot.IsSeifertMatrix.IsOrientedSurface L₀ S.carrier ν := by
      rintro _ rfl S
      exact Knot.exists_isOrientedSurface_seifertSurface S
    exact key _ hone.symm S
  refine ⟨L₀, F.seifertCarrier, ν, hiso, hproj, hν, ?_⟩
  obtain ⟨Δ, hΔ, hΔr, hΔz, hΔb⟩ := exists_discs F
  obtain ⟨Φ⟩ : Nonempty (D.Circle (D.seifertResolution o) ≃ F.SeifertCircle) := by
    refine Finite.card_eq.1 ?_
    rw [F.card_seifertCircle, PD.numSeifertCircles_toLinkDiagram, Nat.card_eq_fintype_card,
      PD.card_circle]
  -- the crossing of the frame at a crossing of the diagram
  let e : Fin (D.toLinkDiagram o).numCrossings ≃ P.crossings :=
    (Equiv.Set.univ _).symm.trans (bijOn_centre hP F).equiv
  set φ : Fin (D.toLinkDiagram o).numCrossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun c p => !₂[(F.chart c p).1, (F.chart c p).2] with hφ
  have hex : ∀ x : P.crossings, (x : EuclideanSpace ℝ (Fin 2)) = φ (e.symm x) (0, 0) := fun x => by
    conv_lhs => rw [← e.apply_symm_apply x]
    rfl
  have hunion : ∀ f : Fin (D.toLinkDiagram o).numCrossings → Set (EuclideanSpace ℝ (Fin 2)),
      (⋃ x : P.crossings, f (e.symm x)) = ⋃ c, f c := fun f => e.symm.surjective.iUnion_comp f
  refine ⟨1, fun x => φ (e.symm x), fun _ => width, fun k => Δ (Φ k),
    fun x p => F.bandPoint (e.symm x) (param p), Or.inl rfl,
    fun x => hex x ▸ exists_isWindow hP F (e.symm x), fun x y hxy => ?_,
    fun p hp h => height_eq_zero_of_notMem F hL₀ hp fun c => by
      have h' := h (e c)
      simp only at h'
      rwa [e.symm_apply_apply] at h',
    fun k => hΔ _, fun k l hkl => ?_, fun k z => ⟨by rw [one_mul]; exact (hΔz _ z).1, (hΔz _ z).2⟩,
    ?_, fun x => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    refine disjoint_left.1 (F.disjoint_window _ _ fun h => hxy (e.symm.injective h))
      ⟨p, mem_openSquare.2 ⟨lt_of_le_of_lt (abs_le.2 hp.1) (by norm_num),
        lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num)⟩, rfl⟩
      ⟨q, mem_openSquare.2 ⟨lt_of_le_of_lt (abs_le.2 hq.1) (by norm_num),
        lt_of_le_of_lt (abs_le.2 hq.2) (by norm_num)⟩, pair_injective hpq⟩
  · show Disjoint (range (Δ (Φ k))) (range (Δ (Φ l)))
    rw [hΔr, hΔr]
    exact F.disjoint_dome fun h => hkl (Φ.injective h)
  · calc (⋃ k, Δ (Φ k) '' {z | ‖(z : ℂ)‖ = 1})
        = ⋃ k, (fun x => spacePoint x 0) '' range (F.loop k) := by
          simp only [hΔb]
          exact Φ.surjective.iUnion_comp fun k => (fun x => spacePoint x 0) '' range (F.loop k)
      _ = (fun q => lift q 0) '' ((fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2))) ''
            ⋃ k, range (F.loop k)) := by
          rw [← image_iUnion, image_image]
          exact image_congr fun x _ => (vertProj_spacePoint x 0).2.symm
      _ = _ := by
          rw [iUnion_range_loop_eq hP F, hunion fun c => φ c '' square,
            hunion fun c => smoothingArcs (φ c) width]
  · obtain ⟨hc, hi, hz, h1, h2, -⟩ := band_spec F (e.symm x)
    exact ⟨hc, hi, fun p hp => ⟨(hz p hp).1, by rw [one_mul]; exact (hz p hp).2.1, (hz p hp).2.2⟩,
      h1, h2, band_sides F hL₀ (e.symm x)⟩
  · rw [ProjectionFrame.seifertCarrier, union_comm]
    congr 1
    · rw [← Φ.surjective.iUnion_comp]
      exact iUnion_congr fun k => (hΔr _).symm
    · rw [← e.symm.surjective.iUnion_comp]
      exact iUnion_congr fun x => (band_spec F (e.symm x)).2.2.2.2.2.symm

end StandardForms.AlexanderBreadth

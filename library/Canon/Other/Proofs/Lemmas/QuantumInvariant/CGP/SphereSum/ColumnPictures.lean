import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedWindow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BallPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ColumnPushes
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange

/-!
# The pushed balls in the coordinates of the column

A motion of space gives the points of the column across the sphere their coordinates. In them
the low push of the first ball is the high push after the change of the heights, the high push
shows the straight row below its part of the column, and both pushes keep to their parts.

## Main results

* `Canon.CircleSurgery.exists_columnStraightening`
* `Canon.CircleSurgery.restrict_map_straightening`
* `Canon.ColouredTriple.ColumnPushes.restrict_low_eq`
* `Canon.ColouredTriple.ColumnPushes.isStraightRow_high`,
  `Canon.ColouredTriple.ColumnPushes.isStraightRow_low`
* `Canon.ColouredTriple.ColumnPushes.mem_low_points`,
  `Canon.ColouredTriple.ColumnPushes.mem_upper_points`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CircleSurgery

open Skein (SpacePicture columnBox)

/-- The column is positively embedded in space. -/
theorem isPositiveEmbedding_boxShell_windowColumn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (boxShell ∘ windowColumn f) := by
  have h := isPositiveEmbedding_smul_boxShell one_pos
  simp only [one_smul] at h
  exact (isPositiveEmbedding_windowColumn hf hf').comp h.2.1 h.1.injective
    h.isOrientationPreserving

/-- A motion of space gives the points of the column their coordinates. -/
theorem exists_columnStraightening {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) :
    ∃ J : AmbientIsotopy, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10,
      J.toFun 1 (boxShell (windowColumn f z)) = z :=
  exists_ambientIsotopy_eqOn_id (isPositiveEmbedding_boxShell_windowColumn hf hf')
    (isCompact_closedBall _ _)

/-- The column between the heights `-2` and `5` lies in the ball of radius ten. -/
theorem columnBox_subset_ball_ten {a b : ℝ} (ha : -2 ≤ a) (hb : b ≤ 5) :
    columnBox a b ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 10 := fun z hz => by
  obtain ⟨h0, h2, h1⟩ := hz
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  nlinarith [norm_nonneg z, abs_le.1 h0, abs_le.1 h2, h1.1, h1.2]

/-- In the coordinates of the column a picture shows in a region what it shows in the image of
the region. -/
theorem restrict_map_straightening {f : ℝ → ℝ} {J : AmbientIsotopy}
    (hJ : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10,
      J.toFun 1 (boxShell (windowColumn f z)) = z) {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (P : SpacePicture κ Coupon) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U ⊆ closedBall 0 10) :
    ((P.map (J.toFun 1) : SpacePicture κ Coupon)).restrict U =
      (P.restrict ((boxShell ∘ windowColumn f) '' U)).map (J.toFun 1) := by
  rw [Skein.RibbonPicture.restrict_map]
  congr 2
  ext v
  constructor
  · intro hv
    exact ⟨_, hv, J.injective_at 1 (hJ _ (hU hv))⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_preimage, comp_apply, hJ u (hU hu)]
    exact hu

end CircleSurgery

namespace ColouredTriple.ColumnPushes

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {f : ℝ → ℝ}
  {J : AmbientIsotopy}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- The part of space that the change of the heights keeps in the ball of radius ten. -/
private def middle : Set E3 := {z | |z 0| < 2 ∧ |z 2| < 2 ∧ z 1 ∈ Ioo (3 / 2) 5}

private lemma isOpen_middle : IsOpen middle := by
  have hc : ∀ i : Fin 3, Continuous fun z : E3 => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt ((hc 0).abs) continuous_const).inter
    ((isOpen_lt ((hc 2).abs) continuous_const).inter (isOpen_Ioo.preimage (hc 1)))

private lemma mem_ball_ten {z : E3} (h0 : |z 0| < 2) (h2 : |z 2| < 2)
    (h1 : z 1 ∈ Icc (-2 : ℝ) 5) : z ∈ ball (0 : E3) 10 := by
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
  nlinarith [norm_nonneg z, abs_lt.1 h0, abs_lt.1 h2, h1.1, h1.2]

variable (C : ColumnPushes Y φ₁ φ₂ f) (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
  (hJ : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 10,
    J.toFun 1 (boxShell (windowColumn f z)) = z)

include hf hf' hJ in
/-- Where the high push is in the middle of the column the low one follows it by the change of
the heights. -/
private lemma low_eventuallyEq {v : E3} {z : E3} (hz : z ∈ middle)
    (hv : C.high.toFun 1 v = boxShell (windowColumn f z)) :
    heightChange C.height ∘ (J.toFun 1 ∘ C.high.toFun 1) =ᶠ[𝓝 v]
      J.toFun 1 ∘ C.low.toFun 1 := by
  have hmono := strictMono_of_deriv_pos C.deriv_height
  have hopen : IsOpen ((boxShell ∘ windowColumn f) '' middle) :=
    (isPositiveEmbedding_boxShell_windowColumn hf hf').1.isOpenMap _ isOpen_middle
  filter_upwards [((C.high.smooth_at 1).continuous.continuousAt (x := v)).preimage_mem_nhds
    (hopen.mem_nhds ⟨z, hz, hv.symm⟩)] with w hw
  obtain ⟨u, ⟨h0, h2, h1⟩, hu⟩ := hw
  show heightChange C.height (J.toFun 1 (C.high.toFun 1 w)) = J.toFun 1 (C.low.toFun 1 w)
  rw [C.low_eq w u ⟨h1.1.le, h1.2.le⟩ hu.symm, ← hu, comp_apply,
    hJ u (ball_subset_closedBall (mem_ball_ten h0 h2 ⟨by linarith [h1.1], h1.2.le⟩))]
  refine (hJ _ (ball_subset_closedBall (mem_ball_ten ?_ ?_ ⟨?_, ?_⟩))).symm
  · simpa [heightChange] using h0
  · simpa [heightChange] using h2
  all_goals simp
  · linarith [hmono h1.1, C.height_eq_self (3 / 2) (by norm_num)]
  · linarith [hmono h1.2, C.height_eq_sub 5 (by norm_num)]

include hf hf' hJ in
/-- In the coordinates of the column the low push shows the high one after the change of the
heights. -/
theorem restrict_low_eq {P : SpacePicture (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r))}
    (hd : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj)
    (hc : ∀ c ∈ P.coupons, ∀ p, C.high.toFun 1 (c.1 p) ∈ openColumnImage f (17 / 4) (24 / 5))
    {a b : ℝ} (ha : 8 / 5 ≤ a) (hab : a ≤ b) (hb : b ≤ 49 / 10) :
    ((P.map (J.toFun 1 ∘ C.low.toFun 1) : SpacePicture _ _)).restrict
        (columnBox (C.height a) (C.height b)) =
      (((P.map (J.toFun 1 ∘ C.high.toFun 1) : SpacePicture _ _)).restrict (columnBox a b)).map
        (heightChange C.height) := by
  have hmono := strictMono_of_deriv_pos C.deriv_height
  have h8 := C.height_eq_self (8 / 5) (by norm_num)
  have h49 := C.height_eq_sub (49 / 10) (by norm_num)
  have hha : -2 ≤ C.height a := by linarith [hmono.monotone ha]
  have hhb : C.height b ≤ 5 := by linarith [hmono.monotone hb]
  have hpre : (J.toFun 1 ∘ C.low.toFun 1) ⁻¹' columnBox (C.height a) (C.height b) =
      (J.toFun 1 ∘ C.high.toFun 1) ⁻¹' columnBox a b := by
    ext v
    constructor
    · intro hv
      set w := J.toFun 1 (C.low.toFun 1 v) with hw
      have hwc : w ∈ columnBox (C.height a) (C.height b) := hv
      obtain ⟨y, hy, hye⟩ :=
        intermediate_value_Icc hab C.contDiff_height.continuous.continuousOn hwc.2.2
      have hlow : C.low.toFun 1 v = boxShell (windowColumn f w) := J.injective_at 1
        (hJ w (ball_subset_closedBall (columnBox_subset_ball_ten hha hhb hwc))).symm
      set z : E3 := !₂[w 0, y, w 2] with hz
      have hzc : z ∈ columnBox a b := ⟨by simpa [z] using hwc.1, by simpa [z] using hwc.2.1,
        by simpa [z] using hy⟩
      have h' := C.low_eq (C.high.invFun 1 (boxShell (windowColumn f z))) z
        ⟨by simp [z]; linarith [hy.1], by simp [z]; linarith [hy.2]⟩ (C.high.right_inv 1 _)
      have hzw : (!₂[z 0, C.height (z 1), z 2] : E3) = w := by
        ext i
        fin_cases i <;> simp [z, hye]
      rw [hzw, ← hlow] at h'
      rw [mem_preimage, comp_apply, ← C.low.injective_at 1 h', C.high.right_inv,
        hJ z (ball_subset_closedBall (columnBox_subset_ball_ten (by linarith) (by linarith) hzc))]
      exact hzc
    · intro hv
      set z := J.toFun 1 (C.high.toFun 1 v) with hz
      have hzc : z ∈ columnBox a b := hv
      have hhigh : C.high.toFun 1 v = boxShell (windowColumn f z) := J.injective_at 1
        (hJ z (ball_subset_closedBall
          (columnBox_subset_ball_ten (by linarith) (by linarith) hzc))).symm
      have h' := C.low_eq v z ⟨by linarith [hzc.2.2.1], by linarith [hzc.2.2.2]⟩ hhigh
      have hmem : (!₂[z 0, C.height (z 1), z 2] : E3) ∈
          columnBox (C.height a) (C.height b) :=
        ⟨by simpa using hzc.1, by simpa using hzc.2.1, by
          simpa using And.intro (hmono.monotone hzc.2.2.1) (hmono.monotone hzc.2.2.2)⟩
      rw [mem_preimage, comp_apply, h',
        hJ _ (ball_subset_closedBall (columnBox_subset_ball_ten hha hhb hmem))]
      exact hmem
  have hd'' : ∀ d ∈ (P.restrict ((J.toFun 1 ∘ C.high.toFun 1) ⁻¹' columnBox a b)).ribbons,
      d.direction.proj = d.framed.proj := fun d hd' => hd d hd'.1
  rw [RibbonPicture.restrict_map, RibbonPicture.restrict_map, hpre]
  refine (RibbonPicture.map_map_of_eventuallyEq hd'' (fun v hv => ?_)
    (fun v _ => (((J.smooth_at 1).comp (C.high.smooth_at 1)).differentiable (by simp)
      v).mdifferentiableAt)
    fun v _ => ((contDiff_heightChange C.contDiff_height).differentiable (by simp)
      _).mdifferentiableAt).symm
  rcases hv with ⟨d, hd', rfl⟩ | hv
  · have hzc : J.toFun 1 (C.high.toFun 1 d.framed.proj) ∈ columnBox a b := hd'.2
    refine low_eventuallyEq C hf hf' hJ ⟨?_, ?_, ?_, ?_⟩ (J.injective_at 1 (hJ _
      (ball_subset_closedBall (columnBox_subset_ball_ten (by linarith) (by linarith) hzc))).symm)
    · linarith [hzc.1]
    · linarith [hzc.2.1]
    · linarith [hzc.2.2.1]
    · linarith [hzc.2.2.2]
  · obtain ⟨c, ⟨hc', -⟩, p, rfl⟩ := mem_iUnion₂.1 hv
    obtain ⟨z, ⟨h0, h2, h1⟩, hz⟩ := hc c hc' p
    exact low_eventuallyEq C hf hf' hJ
      ⟨by linarith, by linarith, by linarith [h1.1], by linarith [h1.2]⟩ hz.symm

variable (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hfx : ∀ j, f (Encircled.lane t.length j) = x j)
  (hY₁ : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P₁.map φ₁)
  (hY₂ : (RibbonPicture.ofGraph Y.graph).restrict (φ₂ '' closedBall 0 4) = P₂.map φ₂)
  (hd₁ : ∀ q ∈ P₁.ribbons, q.direction.proj = q.framed.proj)
  (hc₁ : ∀ c ∈ P₁.coupons, ∀ p, ‖c.1 p‖ < 1)

/-- The points of the picture of a ball are points of the piece. -/
private lemma mem_image_of_mem_points {φ : E3 → Y.manifold.carrier} {P : SpacePicture _ _}
    (hY : (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ) {v : E3}
    (hv : v ∈ P.points) : φ v ∈ Y.graph.image := by
  rw [← RibbonPicture.points_ofGraph]
  refine RibbonPicture.points_restrict_subset _ (φ '' closedBall 0 4) ?_
  rw [hY, RibbonPicture.points_map]
  exact mem_image_of_mem φ hv

include hY₁ hc₁ in
/-- The coupons of the first ball go into the high part. -/
theorem high_coupon_mem :
    ∀ c ∈ P₁.coupons, ∀ p, C.high.toFun 1 (c.1 p) ∈ openColumnImage f (17 / 4) (24 / 5) :=
  fun c hc p => C.high_mem _ ((hc₁ c hc p).le.trans (by linarith [(columnRadius_mem (43 / 10)).1]))
    (mem_image_of_mem_points hY₁ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)))

include h hf hf' hfx hJ hY₁ hd₁ hc₁ in
/-- The high push shows the straight row below its part of the column. -/
theorem isStraightRow_high :
    IsStraightRow ((P₁.map (J.toFun 1 ∘ C.high.toFun 1) : SpacePicture _ _)) t
      (Encircled.lane t.length) (8 / 5) (21 / 5) := by
  obtain ⟨P, hP, hPe⟩ := h.row
  set ξ := boxShell ∘ windowColumn f
  set S := ξ '' columnBox (8 / 5) (21 / 5)
  have hin := columnBox_subset_ball_ten (a := 8 / 5) (b := 21 / 5) (by norm_num) (by norm_num)
  have hrad : ∀ v ∈ S, columnRadius (43 / 10) < ‖v‖ := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [ξ, comp_apply, norm_boxShell_windowColumn]
    exact strictAnti_columnRadius (hz.2.2.2.trans_lt (by norm_num))
  have hpre : (J.toFun 1 ∘ C.high.toFun 1) ⁻¹' columnBox (8 / 5) (21 / 5) = S := by
    ext v
    constructor
    · intro hv
      have e : C.high.toFun 1 v = ξ (J.toFun 1 (C.high.toFun 1 v)) := J.injective_at 1
        (hJ _ (ball_subset_closedBall (hin hv))).symm
      have hS : C.high.toFun 1 v ∈ S := ⟨_, hv, e.symm⟩
      rwa [← C.high.injective_at 1 (C.high_rest 1 _ (hrad _ hS).le)]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, comp_apply, C.high_rest 1 _ (hrad _ ⟨z, hz, rfl⟩).le,
        show J.toFun 1 (ξ z) = z from hJ z (ball_subset_closedBall (hin hz))]
      exact hz
  have hnoc : (P₁.restrict S).coupons = ∅ := eq_empty_of_forall_notMem fun c ⟨hc, p, hp⟩ => by
    linarith [hrad _ hp, hc₁ c hc p, (columnRadius_mem (43 / 10)).1]
  have hPd : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj := fun q hq => by
    refine h.chart₁.injective ?_
    have := RibbonPicture.direction_proj Y.graph _ ((congrArg RibbonPicture.ribbons hPe).superset
      ⟨q, hq, rfl⟩).1
    exact this
  have hScol : S ⊆ collarShell := by
    rintro _ ⟨z, -, rfl⟩
    obtain ⟨h2, h3⟩ := norm_boxShell_windowColumn_mem f z
    exact ⟨lt_trans one_lt_two h2, h3.trans (by norm_num)⟩
  have hPS : P₁.restrict S = P.restrict S := by
    refine RibbonPicture.eq_of_map_eq (f := φ₁) (V := univ) h.chart₁.injective.injOn
      (fun v _ => (bijective_differential (h.chart₁.isLocalDiffeomorph v) (by simp)).injective)
      (subset_univ _) (subset_univ _) (fun d hd => hd₁ d hd.1) (fun d hd => hPd d hd.1) ?_
    rw [← RibbonPicture.restrict_image_of_subset h.chart₁.injective hY₁
        (fun v hv => mem_closedBall_zero_iff.2 (hScol hv).2.le),
      RibbonPicture.restrict_image_of_subset h.chart₁.injective hPe hScol]
  refine hP.isStraightRow_windowColumn hf hf' hfx (fun d hd => ?_) ?_
  · obtain ⟨d₀, hd₀, rfl⟩ := hd
    exact congrArg (J.toFun 1 ∘ C.high.toFun 1) (hd₁ d₀ hd₀)
  have hd' : ∀ d ∈ (P₁.restrict S).ribbons, d.direction.proj = d.framed.proj :=
    fun d hd => hd₁ d hd.1
  rw [RibbonPicture.restrict_map, hpre, RibbonPicture.map_map_of_eventuallyEq (k := id)
    hd' (fun v hv => ?_)
    (fun v _ => (((J.smooth_at 1).comp (C.high.smooth_at 1)).differentiable (by simp)
      v).mdifferentiableAt)
    fun v _ => ((isPositiveEmbedding_boxShell_windowColumn hf hf').2.1).mdifferentiableAt (by simp),
      hPS]
  · refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
      RibbonPicture.coupons, tangentMap_id, RibbonPoint.framed, RibbonPoint.direction,
      RibbonPoint.colour] <;> rfl
  have hvS : v ∈ S := by
    rcases hv with ⟨d, hd', rfl⟩ | hv
    · exact hd'.2
    · obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hv
      exact absurd hc (hnoc ▸ notMem_empty c)
  obtain ⟨z, hz, hzv⟩ := hvS
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (hrad _ ⟨z, hz, hzv⟩)),
    ((isPositiveEmbedding_boxShell_windowColumn hf hf').1.isOpenMap _ isOpen_ball).mem_nhds
      ⟨z, hin hz, hzv⟩] with w hw ⟨u, hu, hue⟩
  show ξ (J.toFun 1 (C.high.toFun 1 w)) = w
  rw [C.high_rest 1 w hw.le, ← hue]
  exact congrArg ξ (hJ u (ball_subset_closedBall hu))

include h hf hf' hfx hJ hY₁ hd₁ hc₁ in
/-- The low push shows the straight row below its part of the column. -/
theorem isStraightRow_low :
    IsStraightRow ((P₁.map (J.toFun 1 ∘ C.low.toFun 1) : SpacePicture _ _)) t
      (Encircled.lane t.length) (8 / 5) (11 / 5) := by
  have hrow := (C.isStraightRow_high hf hf' hJ h hfx hY₁ hd₁ hc₁).map_heightChange (by norm_num)
    C.contDiff_height C.deriv_height
  rw [C.height_eq_self (8 / 5) (by norm_num), C.height_eq_sub (21 / 5) (by norm_num),
    show (21 / 5 : ℝ) - 2 = 11 / 5 by norm_num] at hrow
  refine hrow.congr ?_
  have e := C.restrict_low_eq hf hf' hJ hd₁ (C.high_coupon_mem hY₁ hc₁) le_rfl
    (show (8 / 5 : ℝ) ≤ 21 / 5 by norm_num) (by norm_num)
  rw [C.height_eq_self (8 / 5) (by norm_num), C.height_eq_sub (21 / 5) (by norm_num),
    show (21 / 5 : ℝ) - 2 = 11 / 5 by norm_num] at e
  rw [e]
  conv_rhs => rw [RibbonPicture.restrict_map,
    show columnBox (8 / 5) (11 / 5) = columnBox (C.height (8 / 5)) (C.height (21 / 5)) by
      rw [C.height_eq_self (8 / 5) (by norm_num), C.height_eq_sub (21 / 5) (by norm_num)]; norm_num,
    heightChange_preimage_columnBox C.deriv_height]

include h hf hf' hfx hJ hY₁ in
/-- The low push keeps to the lower part of the column and away from its wall. -/
theorem mem_low_points {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ ((P₁.map (J.toFun 1 ∘ C.low.toFun 1) : SpacePicture _ _)).points)
    (hzc : z ∈ columnBox (-2) 5) : |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 14 / 5 := by
  rw [RibbonPicture.points_map] at hz
  obtain ⟨v, hv, hvz⟩ := hz
  have hlow : C.low.toFun 1 v = boxShell (windowColumn f z) := J.injective_at 1
    (hvz.trans (hJ z (ball_subset_closedBall (columnBox_subset_ball_ten le_rfl le_rfl hzc))).symm)
  have hm := mem_image_of_mem_points hY₁ hv
  rcases le_or_gt ‖v‖ (columnRadius (203 / 100)) with h1 | h1
  · obtain ⟨u, ⟨u0, u2, u1⟩, hu⟩ := C.low_mem h hfx h1 hm
    rw [← show u = z from boxShell_windowColumn_injective hf hf' (hu.trans hlow)]
    exact ⟨u0, u2, u1.2⟩
  · rw [C.low_rest 1 v h1.le] at hlow
    subst hlow
    obtain ⟨h2, h3⟩ := norm_boxShell_windowColumn_mem f z
    obtain ⟨j, k, hk, he⟩ := h.exists_ray₁
      (v := boxShell (windowColumn f z)) ⟨lt_trans one_lt_two h2, h3.trans (by norm_num)⟩ hm
    obtain ⟨e0, e2⟩ := eq_lane_of_windowColumn hf hf' hfx hk he
    rw [norm_boxShell_windowColumn] at h1
    refine ⟨?_, by simp [e2], (strictAnti_columnRadius.lt_iff_gt.1 h1).trans (by norm_num)⟩
    rw [e0, Encircled.lane, abs_mul]
    norm_num
    linarith [abs_lanePlace_lt t.length j]

include h hf hf' hfx hJ hY₂ in
/-- The push of the second ball seen through the turn keeps to the upper part of the column and
away from its wall. -/
theorem mem_upper_points {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ ((P₂.map (J.toFun 1 ∘ sphereTurn ∘ C.upper.toFun 1) : SpacePicture _ _)).points)
    (hzc : z ∈ columnBox (-2) 5) : |z 0| < 1 ∧ |z 2| < 1 ∧ 16 / 5 < z 1 := by
  rw [RibbonPicture.points_map] at hz
  obtain ⟨v, hv, hvz⟩ := hz
  have hup : sphereTurn (C.upper.toFun 1 v) = boxShell (windowColumn f z) := J.injective_at 1
    (hvz.trans (hJ z (ball_subset_closedBall (columnBox_subset_ball_ten le_rfl le_rfl hzc))).symm)
  have hm := mem_image_of_mem_points hY₂ hv
  rcases le_or_gt ‖v‖ (4 / columnRadius (37 / 10)) with h1 | h1
  · obtain ⟨u, ⟨u0, u2, u1⟩, hu⟩ := C.upper_mem v h1 hm
    rw [← show u = z from boxShell_windowColumn_injective hf hf' (hu.trans hup)]
    exact ⟨u0, u2, u1.1⟩
  · rw [C.upper_rest 1 v h1.le] at hup
    have hv' : v = sphereTurn (boxShell (windowColumn f z)) := by
      rw [← hup, sphereTurn_sphereTurn]
    obtain ⟨h2, h3⟩ := norm_boxShell_windowColumn_mem f z
    have hs : boxShell (windowColumn f z) ∈ collarShell :=
      ⟨lt_trans one_lt_two h2, h3.trans (by norm_num)⟩
    have hX : φ₁ (boxShell (windowColumn f z)) ∈ Y.graph.image := by
      have hne := h.collar₂ (sphereTurn_mem_collarShell hs)
      rw [← h.exterior.mem_image_iff (h.collar₁ hs), h.turn _ hs, h.exterior.mem_image_iff hne,
        ← hv']
      exact hm
    obtain ⟨j, k, hk, he⟩ := h.exists_ray₁ hs hX
    obtain ⟨e0, e2⟩ := eq_lane_of_windowColumn hf hf' hfx hk he
    refine ⟨?_, by simp [e2], ?_⟩
    · rw [e0, Encircled.lane, abs_mul]
      norm_num
      linarith [abs_lanePlace_lt t.length j]
    · rw [hv', norm_sphereTurn, norm_boxShell_windowColumn] at h1
      have := (div_lt_div_iff_of_pos_left four_pos (by linarith [(columnRadius_mem (37 / 10)).1])
        (by linarith [(columnRadius_mem (z 1)).1])).1 h1
      linarith [strictAnti_columnRadius.lt_iff_gt.1 this]

end ColouredTriple.ColumnPushes

end Canon

end

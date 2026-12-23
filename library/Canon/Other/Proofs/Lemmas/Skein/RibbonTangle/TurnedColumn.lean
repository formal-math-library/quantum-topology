import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BallLevel
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.BesidePicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# The turned picture at the level of the cube

A graph that shows in the column of height two a small word of slices and straight rows is turned
with the ball to the lower half space. In a slab about the image of the origin it then shows the
word with vertical strands to the right of it, the lower row run backwards, and just below and
above that slab only strands that cross the levels in the plane of the drawing.

## Main results

* `Canon.Skein.BallPosition.isWordPicture_slab`
* `Canon.Skein.BallPosition.hasEnds_slab`
* `Canon.Skein.BallPosition.straight_near_slab`
* `Canon.Skein.BallPosition.coupon_slab`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsEnd HasEnds planeCross restrict_ribbonSet isVertical_of_list hasEnds_of_list)
open BallHalfSpace (halfSpaceMap centre rightBranch)
open StarCube (denom)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- What makes the turning of a small picture in the column work: a straightening of the turned
ball on the scale `ρ`, a graph `T` whose picture is the picture `P` shrunk by `σ` about
`(ρ / 4, 0, 0)` in the middle of the column and straight rows below and above it. -/
structure BallPosition (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    (P : SpacePicture κ Coupon) (s t : List (TangleEnd κ)) (x : Fin s.length → ℝ)
    (x' : Fin t.length → ℝ) (ρ σ η : ℝ) (Ψ : AmbientIsotopy) : Prop where
  pos : 0 < ρ
  le_hundredth : ρ ≤ 1 / 100
  fix : ∀ u : Space, 2 * ρ ≤ ‖u‖ → Ψ.toFun 1 u = u
  linear : ∀ u : Space, ‖u‖ ≤ ρ → halfSpaceMap (Ψ.toFun 1 u) = centre + (2 : ℝ) • u
  near : ∀ u : Space, ‖u‖ ≤ 3 * ρ → ‖Ψ.toFun 1 u‖ ≤ 5 * ρ ∧
    ‖fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) u - (2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4
  scale_pos : 0 < σ
  scale_le : σ ≤ ρ ^ 2 / 800
  margin_pos : 0 < η
  margin_le : η ≤ 1
  bottom : IsStraightRow (RibbonPicture.ofGraph T.1) s (fun j => ρ / 4 + σ * x j) (-1)
    (-(σ * (1 + η)))
  top : IsStraightRow (RibbonPicture.ofGraph T.1) t (fun j => ρ / 4 + σ * x' j) (σ * (1 + η)) 1
  middle : (RibbonPicture.ofGraph T.1).restrict (columnBox (-(σ * (1 + η))) (σ * (1 + η))) =
    P.map (axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0])
  direction : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj
  bounded : ∀ z ∈ P.points, |z 0| < 1 ∧ |z 1| ≤ 1 + η ∧ |z 2| < 1
  place_lt : (∀ j, |x j| < 1) ∧ ∀ j, |x' j| < 1

namespace BallPosition

variable {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {P : SpacePicture κ Coupon}
  {s t : List (TangleEnd κ)} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {ρ σ η : ℝ}
  {Ψ : AmbientIsotopy} (h : BallPosition T P s t x x' ρ σ η Ψ) {w : Space}

include h in
/-- The sizes in order. -/
lemma sizes : σ * (1 + η) ≤ ρ ^ 2 / 400 ∧ σ ≤ ρ / 16 ∧ σ * (1 + η) ≤ ρ / 16 ∧
    0 < σ * (1 + η) := by
  have := h.pos
  have := h.le_hundredth
  have hρ2 : ρ ^ 2 ≤ ρ / 100 := by nlinarith
  have h1 : σ * (1 + η) ≤ σ * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [h.margin_le]) h.scale_pos.le
  refine ⟨?_, ?_, ?_, mul_pos h.scale_pos (by linarith [h.margin_pos])⟩ <;>
    linarith [h.scale_le]

include h in
/-- The places of the segments. -/
lemma place_mem {r : List (TangleEnd κ)} {y : Fin r.length → ℝ} (hy : ∀ j, |y j| < 1)
    (j : Fin r.length) : ρ / 8 ≤ ρ / 4 + σ * y j ∧ ρ / 4 + σ * y j ≤ ρ / 2 := by
  have hj := abs_lt.1 (hy j)
  have := mul_lt_mul_of_pos_left hj.2 h.scale_pos
  have := mul_lt_mul_of_pos_left hj.1 h.scale_pos
  constructor <;> linarith [h.sizes.2.1, h.pos]

include h in
/-- The points of the middle are near the origin, and near `(ρ / 4, 0, 0)` in the first
coordinate. -/
lemma middle_mem (hw : w ∈ (RibbonPicture.ofGraph T.1).points)
    (hc : w ∈ columnBox (-(σ * (1 + η))) (σ * (1 + η))) :
    ‖w‖ < ρ ∧ w 0 ≤ ρ / 2 := by
  have hw' : w ∈ ((RibbonPicture.ofGraph T.1).restrict
      (columnBox (-(σ * (1 + η))) (σ * (1 + η)))).points := by
    rcases hw with hw | hw
    · exact .inl (by rw [restrict_ribbonSet]; exact ⟨hw, hc⟩)
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hw
      exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, p, hc⟩, p, rfl⟩)
  rw [h.middle, RibbonPicture.points_map] at hw'
  obtain ⟨z, hz, rfl⟩ := hw'
  obtain ⟨h0, h1, h2⟩ := h.bounded z hz
  obtain ⟨h0, h0'⟩ := abs_lt.1 h0
  obtain ⟨-, hσ, hσe, -⟩ := h.sizes
  have hs := h.scale_pos
  have hρ := h.pos
  have a0 := mul_lt_mul_of_pos_left h0' hs
  have a0' := mul_lt_mul_of_pos_left h0 hs
  have a1 : |σ * z 1| ≤ ρ / 16 := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left h1 hs.le).trans hσe
  have a2 : |σ * z 2| ≤ ρ / 16 := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le h2.le).trans hσ
  refine ⟨(sq_lt_sq₀ (norm_nonneg _) hρ.le).1 ?_, by simp; linarith⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, axisAffine_apply]
  simp
  have b0 : (σ * z 0 + ρ / 4) ^ 2 ≤ (ρ / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have b1 := sq_le_sq' (abs_le.1 a1).1 (abs_le.1 a1).2
  have b2 := sq_le_sq' (abs_le.1 a2).1 (abs_le.1 a2).2
  nlinarith [pow_pos hρ 2]

include h in
/-- The turning is defined at every point of the graph. -/
lemma denom_ne_zero (hw : w ∈ (RibbonPicture.ofGraph T.1).points) :
    denom (Ψ.toFun 1 w) ≠ 0 := by
  intro he
  obtain ⟨-, hσ, hσe, he0⟩ := h.sizes
  have hρ := h.pos
  have hpole : ‖(!₂[0, -1, 0] : Space)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hfix := h.fix !₂[0, -1, 0] (by rw [hpole]; linarith [h.le_hundredth])
  have e : Ψ.toFun 1 w = !₂[0, -1, 0] := BallHalfSpace.denom_eq_zero_iff.1 he
  obtain rfl : w = !₂[0, -1, 0] := LeftInverse.injective (Ψ.left_inv 1) (e.trans hfix.symm)
  have hcol : (!₂[0, -1, 0] : Space) ∈ columnBox (-1) (-(σ * (1 + η))) :=
    ⟨by simp, by simp, by simp, by simp; linarith [h.le_hundredth]⟩
  rcases hw with hw | hw
  · obtain ⟨j, hj⟩ := h.bottom.exists_place hw hcol
    have := congrArg (fun z : Space => z 0) hj
    simp at this
    linarith [(h.place_mem h.place_lt.1 j).1]
  · obtain ⟨q, hq, p, hp⟩ := mem_iUnion₂.1 hw
    exact eq_empty_iff_forall_notMem.1 h.bottom.coupons q ⟨hq, p, hp.symm ▸ hcol⟩

include h in
/-- Only the open ball is turned below the plane of the height zero. -/
lemma norm_lt_one (hw : w ∈ (RibbonPicture.ofGraph T.1).points)
    (hy : halfSpaceMap (Ψ.toFun 1 w) 1 < 0) : ‖w‖ < 1 := by
  by_contra hge
  have hge := not_lt.1 hge
  have hfix := h.fix w (by linarith [h.le_hundredth])
  have hd := h.denom_ne_zero hw
  rw [hfix] at hy hd
  exact hge.not_gt ((BallHalfSpace.halfSpaceMap_one_neg_iff hd).1 hy)

include h in
/-- Near the level of the origin a point is close to it, or it lies low on a segment of the lower
row. -/
theorem near_or_right (hw : w ∈ (RibbonPicture.ofGraph T.1).points)
    (hy : |halfSpaceMap (Ψ.toFun 1 w) 1 + 1| ≤ ρ ^ 2 / 100) :
    ‖w‖ < ρ ∧ w 0 ≤ ρ / 2 ∨ w ∈ columnBox (-1) (-(σ * (1 + η))) ∧
      (∃ j, w = !₂[ρ / 4 + σ * x j, w 1, 0]) ∧ 2 * ρ < ‖w‖ ∧ ‖w‖ < 1 ∧ w 1 < -1 + w 0 := by
  have hρ := h.pos
  have hρ' := h.le_hundredth
  obtain ⟨-, -, hσe, he0⟩ := h.sizes
  have hball := h.norm_lt_one hw (by nlinarith [(abs_le.1 hy).2])
  have hk : ∀ k, |w k| < 1 := fun k => (PiLp.norm_apply_le w k).trans_lt hball
  have hk1 := abs_lt.1 (hk 1)
  by_cases hmid : w 1 ∈ Icc (-(σ * (1 + η))) (σ * (1 + η))
  · exact .inl (h.middle_mem hw ⟨(hk 0).le, (hk 2).le, hmid⟩)
  have hrow : ∀ {r : List (TangleEnd κ)} {y : Fin r.length → ℝ} {A B : ℝ},
      IsStraightRow (RibbonPicture.ofGraph T.1) r (fun j => ρ / 4 + σ * y j) A B →
      (∀ j, |y j| < 1) → w ∈ columnBox A B →
      ∃ j, w = !₂[ρ / 4 + σ * y j, w 1, 0] ∧
        (‖w‖ < ρ ∧ w 0 ≤ ρ / 2 ∨ 2 * ρ < ‖w‖ ∧ w 1 < -1 + w 0) := by
    intro r y A B hR hy' hcol
    obtain ⟨j, hj⟩ : ∃ j, w = !₂[ρ / 4 + σ * y j, w 1, 0] := by
      rcases hw with hw | hw
      · exact hR.exists_place hw hcol
      · obtain ⟨q, hq, p, hp⟩ := mem_iUnion₂.1 hw
        exact absurd (show q ∈ (((RibbonPicture.ofGraph T.1).restrict (columnBox A B)).coupons)
          from ⟨hq, p, hp.symm ▸ hcol⟩) (hR.coupons ▸ notMem_empty q)
    have hp := h.place_mem hy' j
    have h0 : w 0 = ρ / 4 + σ * y j := by rw [hj]; simp
    have h2 : w 2 = 0 := by rw [hj]; simp
    exact ⟨j, hj, (BallHalfSpace.linear_or_right_of_level hρ hρ' h.fix h.linear h.near h2
      (h0 ▸ hp.1) (h0 ▸ hp.2) hball hy).imp (fun hn => ⟨hn, h0 ▸ hp.2⟩) id⟩
  rcases le_or_gt (w 1) 0 with hle | hgt
  · have hlow : w 1 ≤ -(σ * (1 + η)) := le_of_not_gt fun hlt =>
      hmid ⟨hlt.le, hle.trans he0.le⟩
    have hcol : w ∈ columnBox (-1) (-(σ * (1 + η))) := ⟨(hk 0).le, (hk 2).le, hk1.1.le, hlow⟩
    obtain ⟨j, hj, hn | hf⟩ := hrow h.bottom h.place_lt.1 hcol
    exacts [.inl hn, .inr ⟨hcol, ⟨j, hj⟩, hf.1, hball, hf.2⟩]
  · have hhigh : σ * (1 + η) ≤ w 1 := le_of_not_gt fun hlt =>
      hmid ⟨(neg_nonpos.2 he0.le).trans hgt.le, hlt.le⟩
    have hcol : w ∈ columnBox (σ * (1 + η)) 1 := ⟨(hk 0).le, (hk 2).le, hhigh, hk1.2.le⟩
    obtain ⟨j, -, hn | hf⟩ := hrow h.top h.place_lt.2 hcol
    · exact .inl hn
    · linarith [abs_lt.1 (hk 0), hf.2]

include h in
/-- Near the origin the turning doubles vectors. -/
lemma eventuallyEq_linear (hw : ‖w‖ < ρ) :
    halfSpaceMap ∘ Ψ.toFun 1 =ᶠ[𝓝 w] axisAffine (fun _ => 2) centre := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
  rw [comp_apply, h.linear u hu.le]
  ext l
  simp [add_comm]

include h in
/-- The turning near the origin, in coordinates. -/
lemma apply_near (hw : ‖w‖ < ρ) :
    halfSpaceMap (Ψ.toFun 1 w) 0 = 2 * w 0 ∧ halfSpaceMap (Ψ.toFun 1 w) 1 = -1 + 2 * w 1 ∧
      halfSpaceMap (Ψ.toFun 1 w) 2 = 2 * w 2 := by
  simp [h.linear w hw.le, centre]

include h in
/-- Off the larger ball the turning is the rotation. -/
lemma eventuallyEq_far (hw : 2 * ρ < ‖w‖) : halfSpaceMap ∘ Ψ.toFun 1 =ᶠ[𝓝 w] halfSpaceMap := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
  rw [comp_apply, h.fix u hu.le]

/-- The picture after the turning. -/
abbrev turned (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (Ψ : AmbientIsotopy) :
    SpacePicture κ Coupon :=
  (RibbonPicture.ofGraph T.1).map (halfSpaceMap ∘ Ψ.toFun 1)

/-- The lower level of the slab. -/
abbrev low (σ η : ℝ) : ℝ := -1 - 2 * (σ * (1 + η))

/-- The upper level of the slab. -/
abbrev high (σ η : ℝ) : ℝ := -1 + 2 * (σ * (1 + η))

include h in
/-- A coupon is strictly inside the slab or above the height zero. -/
theorem coupon_slab {q : (Icc (0 : ℝ × ℝ) 1 → Space) × CouponLabel κ Coupon}
    (hq : q ∈ (turned T Ψ).coupons) (p : Icc (0 : ℝ × ℝ) 1) :
    0 ≤ q.1 p 1 ∨ low σ η < q.1 p 1 ∧ q.1 p 1 < high σ η := by
  obtain ⟨q, hq, rfl⟩ := hq
  refine or_iff_not_imp_left.2 fun hneg => ?_
  set w := q.1 p
  have hw : w ∈ (RibbonPicture.ofGraph T.1).points := .inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)
  have hball := h.norm_lt_one hw (not_le.1 hneg)
  have hk : ∀ k, |w k| < 1 := fun k => (PiLp.norm_apply_le w k).trans_lt hball
  have h1 := abs_lt.1 (hk 1)
  have hin : -(σ * (1 + η)) < w 1 ∧ w 1 < σ * (1 + η) :=
    ⟨lt_of_not_ge fun hle => eq_empty_iff_forall_notMem.1 h.bottom.coupons q
        ⟨hq, p, (hk 0).le, (hk 2).le, h1.1.le, hle⟩,
      lt_of_not_ge fun hle => eq_empty_iff_forall_notMem.1 h.top.coupons q
        ⟨hq, p, (hk 0).le, (hk 2).le, hle, h1.2.le⟩⟩
  have hnear := (h.middle_mem hw ⟨(hk 0).le, (hk 2).le, hin.1.le, hin.2.le⟩).1
  show low σ η < halfSpaceMap (Ψ.toFun 1 w) 1 ∧ halfSpaceMap (Ψ.toFun 1 w) 1 < high σ η
  rw [(h.apply_near hnear).2.1]
  constructor <;> simp only [low, high] <;> linarith [hin.1, hin.2]

/-- The differential of a map at the point of a vector. -/
private lemma tangentMap_coord {f : Space → Space} (b : TangentBundle (𝓡 3) Space) (l : Fin 3) :
    coord l (tangentMap (𝓡 3) (𝓡 3) f b) = fderiv ℝ f b.proj (b.2 : Space) l := by
  show EuclideanSpace.proj l (mfderiv (𝓡 3) (𝓡 3) f b.proj b.2) = _
  rw [mfderiv_eq_fderiv]
  rfl

include h in
/-- On the levels of the slab and near them outside it the turned strands are in the plane of the
drawing, framed to the left and transverse to the levels. -/
theorem straight_near_slab {d : RibbonPoint κ (𝓡 3) Space} (hd : d ∈ (turned T Ψ).ribbons)
    (hy : d.framed.proj 1 ∈
      Icc (low σ η - ρ ^ 2 / 400) (low σ η) ∪ Icc (high σ η) (high σ η + ρ ^ 2 / 400)) :
    d.framed.proj 2 = 0 ∧ IsFramedLeft d ∧ coord 1 d.direction ≠ 0 := by
  obtain ⟨d, hd, rfl⟩ := hd
  set w := d.framed.proj
  change halfSpaceMap (Ψ.toFun 1 w) 1 ∈ _ at hy
  have hw : w ∈ (RibbonPicture.ofGraph T.1).points := .inl ⟨d, hd, rfl⟩
  obtain ⟨he, -, -, he0⟩ := h.sizes
  have habs : |halfSpaceMap (Ψ.toFun 1 w) 1 + 1| ≤ ρ ^ 2 / 100 := by
    simp only [low, high, mem_union, mem_Icc] at hy
    rw [abs_le]
    rcases hy with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> nlinarith
  have hproj : d.direction.proj = w := RibbonPicture.direction_proj _ d hd
  have hball := h.norm_lt_one hw (by nlinarith [(abs_le.1 habs).2, h.pos, h.le_hundredth])
  have hk : ∀ k, |w k| < 1 := fun k => (PiLp.norm_apply_le w k).trans_lt hball
  have h1 := abs_lt.1 (hk 1)
  rcases h.near_or_right hw habs with ⟨hn, -⟩ | ⟨hcol, -, hfar, -, hlow⟩
  · have hL : fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) w = axisScale fun _ => 2 := by
      rw [(h.eventuallyEq_linear hn).fderiv_eq]
      exact ((axisScale _).hasFDerivAt.add_const centre).fderiv
    have hc : ∀ (b : TangentBundle (𝓡 3) Space), b.proj = w → ∀ l,
        coord l (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) b) = 2 * coord l b :=
      fun b hb l => by
        rw [tangentMap_coord, hb, hL]
        exact axisScale_apply _ (b.2 : Space) l
    rw [(h.apply_near hn).2.1] at hy
    obtain ⟨_, _, hcol, hR⟩ : ∃ (r : List (TangleEnd κ)) (y : Fin r.length → ℝ),
        ∃ hcol : ∃ A B, w ∈ columnBox A B ∧ IsStraightRow (RibbonPicture.ofGraph T.1) r y A B,
        True := by
      simp only [low, high, mem_union, mem_Icc] at hy
      rcases hy with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact ⟨_, _, ⟨_, _, ⟨(hk 0).le, (hk 2).le, h1.1.le, by linarith⟩, h.bottom⟩, trivial⟩
      · exact ⟨_, _, ⟨_, _, ⟨(hk 0).le, (hk 2).le, by linarith, h1.2.le⟩, h.top⟩, trivial⟩
    obtain ⟨A, B, hcol, hR⟩ := hcol
    obtain ⟨j, -, h2, ⟨hf2, hcross⟩, hend, hv0, -⟩ := hR.straight d hd hcol
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · show halfSpaceMap (Ψ.toFun 1 w) 2 = 0
      rw [(h.apply_near hn).2.2, h2, mul_zero]
    · rw [hc _ rfl, hf2, mul_zero]
    · rw [hc _ hproj, hc _ rfl, hc _ hproj, hc _ rfl]
      linarith
    · rw [hc _ hproj]
      intro he'
      have hz : coord 1 d.direction = 0 := by linarith
      rw [hv0, hz] at hcross
      simp at hcross
  · obtain ⟨j, h0, h2, ⟨hf2, hcross⟩, hend, hv0, hv2⟩ := h.bottom.straight d hd hcol
    have hd0 : denom w ≠ 0 := BallHalfSpace.denom_ne_zero_of_norm_lt hball
    have hD : fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) w = fderiv ℝ halfSpaceMap w :=
      (h.eventuallyEq_far hfar).fderiv_eq
    have hc : ∀ (b : TangentBundle (𝓡 3) Space), b.proj = w → ∀ l,
        coord l (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) b) =
          fderiv ℝ halfSpaceMap w (b.2 : Space) l :=
      fun b hb l => by rw [tangentMap_coord, hb, hD]
    obtain ⟨hM2, -, hpos⟩ := BallHalfSpace.halfSpaceMap_planar h2 hd0
      (v := (d.direction.2 : Space)) (w := (d.framed.2 : Space)) hv2 hf2
    have hp := hpos (by simpa [planeCross, coord] using hcross)
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · show halfSpaceMap (Ψ.toFun 1 w) 2 = 0
      rw [h.fix w hfar.le, hM2]
    · rw [hc _ rfl]
      exact (BallHalfSpace.halfSpaceMap_planar h2 hd0 (v := (d.framed.2 : Space))
        (w := (d.direction.2 : Space)) hf2 hv2).2.1
    · rw [hc _ hproj, hc _ rfl, hc _ hproj, hc _ rfl]
      simpa [planeCross] using hp
    · rw [hc _ hproj]
      have ha : (0 : ℝ) < w 0 := by
        rw [h0]
        linarith [(h.place_mem h.place_lt.1 j).1, h.pos]
      have hneg := (BallHalfSpace.right_branch h2 ha hball hlow).2.2
      have hv : (d.direction.2 : Space) =
          coord 1 d.direction • EuclideanSpace.single 1 (1 : ℝ) := by
        refine PiLp.ext fun l => ?_
        fin_cases l
        · simpa [coord] using hv0
        · simp [coord]
        · simpa [coord] using hv2
      rw [hv, map_smul]
      simp only [PiLp.smul_apply, smul_eq_mul]
      refine mul_ne_zero (fun hz => ?_) hneg.ne
      rw [hv0, hz] at hcross
      simp at hcross

/-- The segments of the right branches of the lower row, from left to right, with the ends that
they show. -/
def rightList (s : List (TangleEnd κ)) (x : Fin s.length → ℝ) (ρ σ : ℝ) :
    List (TangleEnd κ × (ℝ → Space)) :=
  (List.ofFn fun j => (TangleEnd.flip (s.get j),
    fun y : ℝ => (!₂[rightBranch (ρ / 4 + σ * x j) y, y, 0] : Space))).reverse

/-- The ends of the right branches. -/
lemma map_fst_rightList : (rightList s x ρ σ).map Prod.fst = turnEnds s := by
  rw [rightList, turnEnds, List.map_reverse, List.map_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

include h in
/-- The right branches are in their order. -/
lemma pairwise_rightList :
    (rightList s x ρ σ).Pairwise fun f g => ∀ y, f.2 y 0 < g.2 y 0 := by
  rw [rightList, List.pairwise_reverse, List.pairwise_ofFn]
  intro i j hij y
  simpa using BallHalfSpace.rightBranch_lt_of_lt
    (by linarith [(h.place_mem h.place_lt.1 i).1, h.pos]) (h.bottom.strictMono hij)

include h in
/-- The right branch of a segment runs through the slab as a part of the turned picture, with the
end flipped. -/
lemma right_covered (j : Fin s.length) {y : ℝ} (hy : |y + 1| ≤ ρ ^ 2 / 100) :
    1 < rightBranch (ρ / 4 + σ * x j) y ∧
      (!₂[rightBranch (ρ / 4 + σ * x j) y, y, 0] : Space) ∈ (turned T Ψ).ribbonSet := by
  set a := ρ / 4 + σ * x j
  have hρ := h.pos
  have hρ' := h.le_hundredth
  have hρ2 : ρ ^ 2 ≤ ρ / 100 := by nlinarith
  obtain ⟨hy0, hy1⟩ := abs_le.1 hy
  obtain ⟨ha8, ha2⟩ : ρ / 8 ≤ a ∧ a ≤ ρ / 2 := h.place_mem h.place_lt.1 j
  have ha : 0 < a := by linarith
  have hbig : 100 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨τ, hball, hlow, hM⟩ :=
    BallHalfSpace.exists_right ha (by linarith : y < 0) (by linarith)
  have hτ : -1 < τ := by
    have := (PiLp.norm_apply_le (!₂[a, τ, 0] : Space) 1).trans_lt hball
    exact (abs_lt.1 (by simpa using this)).1
  obtain ⟨-, -, hσe, he0⟩ := h.sizes
  obtain ⟨d, hd, he⟩ := h.bottom.covered j τ ⟨hτ.le, by linarith⟩
  refine ⟨by linarith [BallHalfSpace.le_rightBranch a y], _, ⟨d, hd, rfl⟩, ?_⟩
  show halfSpaceMap (Ψ.toFun 1 d.framed.proj) = _
  have hn : 2 * ρ ≤ ‖(!₂[a, τ, 0] : Space)‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le (!₂[a, τ, 0] : Space) 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
    rw [abs_of_neg (by linarith : τ < 0)]
    linarith
  rw [show d.framed.proj = (!₂[a, τ, 0] : Space) from he, h.fix _ hn, hM]

include h in
/-- In the slab and right of the plane `x₀ = 1` there are only the right branches. -/
lemma right_point {z : Space} (hz : z ∈ (turned T Ψ).points) (hy : |z 1 + 1| ≤ ρ ^ 2 / 100)
    (hx : 1 < z 0) : ∃ f ∈ rightList s x ρ σ, z = f.2 (z 1) := by
  rw [RibbonPicture.points_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rcases h.near_or_right hw hy with ⟨hn, h0⟩ | ⟨-, ⟨j, hj⟩, hfar, hball, hlow⟩
  · rw [comp_apply, (h.apply_near hn).1] at hx
    linarith [h.le_hundredth]
  have h0 : w 0 = ρ / 4 + σ * x j := by rw [hj]; simp
  have h2 : w 2 = 0 := by rw [hj]; simp
  obtain ⟨hM2, hM0, -⟩ := BallHalfSpace.right_branch h2
    (by rw [h0]; linarith [(h.place_mem h.place_lt.1 j).1, h.pos]) hball hlow
  refine ⟨_, List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩), ?_⟩
  simp only [comp_apply, h.fix w hfar.le]
  ext l
  fin_cases l
  · simpa [h0] using hM0
  · simp
  · simpa using hM2

include h in
/-- The decorated points on a right branch have the flipped end. -/
lemma right_isEnd {f : TangleEnd κ × (ℝ → Space)} (hf : f ∈ rightList s x ρ σ) {y : ℝ}
    (hy : |y + 1| ≤ ρ ^ 2 / 100) {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (turned T Ψ).ribbons) (he : d.framed.proj = f.2 y) :
    IsEnd d f.1 ∧ IsFramedLeft d := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
  have hX := (h.right_covered j hy).1
  obtain ⟨d, hd, rfl⟩ := hd
  set w := d.framed.proj
  change halfSpaceMap (Ψ.toFun 1 w) = _ at he
  have hw : w ∈ (RibbonPicture.ofGraph T.1).points := .inl ⟨d, hd, rfl⟩
  have hy' : |halfSpaceMap (Ψ.toFun 1 w) 1 + 1| ≤ ρ ^ 2 / 100 := by rw [he]; simpa using hy
  rcases h.near_or_right hw hy' with ⟨hn, h0⟩ | ⟨hcol, ⟨i, hi⟩, hfar, hball, hlow⟩
  · have := congrArg (fun z : Space => z 0) he
    simp [(h.apply_near hn).1] at this
    linarith [h.le_hundredth]
  have h0 : w 0 = ρ / 4 + σ * x i := by rw [hi]; simp
  have h2 : w 2 = 0 := by rw [hi]; simp
  have ha : (0 : ℝ) < w 0 := by rw [h0]; linarith [(h.place_mem h.place_lt.1 i).1, h.pos]
  obtain ⟨-, hM0, hneg⟩ := BallHalfSpace.right_branch h2 ha hball hlow
  obtain rfl : j = i := by
    rw [h.fix w hfar.le] at he
    rw [he, h0] at hM0
    simp at hM0
    rcases lt_trichotomy j i with hji | hji | hji
    · exact absurd hM0 (BallHalfSpace.rightBranch_lt_of_lt
        (by linarith [(h.place_mem h.place_lt.1 j).1, h.pos]) (h.bottom.strictMono hji)).ne'
    · exact hji
    · exact absurd hM0 (BallHalfSpace.rightBranch_lt_of_lt
        (by linarith [(h.place_mem h.place_lt.1 i).1, h.pos]) (h.bottom.strictMono hji)).ne
  obtain ⟨k, hk0, -, ⟨hf2, hcross⟩, ⟨hcol', hdir⟩, hv0, hv2⟩ := h.bottom.straight d hd hcol
  obtain rfl : k = j := h.bottom.strictMono.injective (hk0.symm.trans h0)
  have hproj : d.direction.proj = w := RibbonPicture.direction_proj _ d hd
  have hD : fderiv ℝ (halfSpaceMap ∘ Ψ.toFun 1) w = fderiv ℝ halfSpaceMap w :=
    (h.eventuallyEq_far hfar).fderiv_eq
  have hd0 : denom w ≠ 0 := BallHalfSpace.denom_ne_zero_of_norm_lt hball
  have hc : ∀ (b : TangentBundle (𝓡 3) Space), b.proj = w → ∀ l,
      coord l (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) b) =
        fderiv ℝ halfSpaceMap w (b.2 : Space) l :=
    fun b hb l => by rw [tangentMap_coord, hb, hD]
  refine ⟨⟨hcol', ?_⟩, ?_, ?_⟩
  · show bif !(s.get k).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3)
        (halfSpaceMap ∘ Ψ.toFun 1) d.direction)
      else coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.direction) < 0
    have hv : (d.direction.2 : Space) =
        coord 1 d.direction • EuclideanSpace.single 1 (1 : ℝ) := by
      refine PiLp.ext fun l => ?_
      fin_cases l
      · simpa [coord] using hv0
      · simp [coord]
      · simpa [coord] using hv2
    rw [hc _ hproj, hv, map_smul]
    simp only [PiLp.smul_apply, smul_eq_mul]
    cases hb : (s.get k).2 <;> simp only [hb, cond_true, cond_false, Bool.not_false,
      Bool.not_true] at hdir ⊢
    exacts [mul_pos_of_neg_of_neg hdir hneg, mul_neg_of_pos_of_neg hdir hneg]
  · show coord 2 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.framed) = 0
    rw [hc _ rfl]
    exact (BallHalfSpace.halfSpaceMap_planar h2 hd0 (v := (d.framed.2 : Space))
      (w := (d.direction.2 : Space)) hf2 hv2).2.1
  · show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.direction) *
        coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.framed) -
      coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.direction) *
        coord 0 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.framed)
    rw [hc _ hproj, hc _ rfl, hc _ hproj, hc _ rfl]
    exact (BallHalfSpace.halfSpaceMap_planar h2 hd0 (v := (d.direction.2 : Space))
      (w := (d.framed.2 : Space)) hv2 hf2).2.2 (by simpa [planeCross, coord] using hcross)

include h in
/-- The slab is close to the level of the origin. -/
lemma slab_level {y : ℝ} (hy : y ∈ Icc (low σ η) (high σ η)) : |y + 1| ≤ ρ ^ 2 / 100 := by
  simp only [low, high, mem_Icc] at hy
  exact abs_le.2 ⟨by nlinarith [h.sizes.1], by nlinarith [h.sizes.1]⟩

include h in
/-- The part of the slab left of `x₀ = 1` is the picture in new coordinates. -/
lemma restrict_left : (turned T Ψ).restrict {z | z 1 ∈ Icc (low σ η) (high σ η) ∧ z 0 ≤ 1} =
    P.map (axisAffine (fun _ => 2 * σ) (centre + !₂[ρ / 2, 0, 0])) := by
  set g := halfSpaceMap ∘ Ψ.toFun 1
  have hρ := h.pos
  have hρ' := h.le_hundredth
  obtain ⟨-, hσ, hσe, he0⟩ := h.sizes
  rw [turned, RibbonPicture.restrict_map,
    (RibbonPicture.ofGraph T.1).restrict_congr
      (U := g ⁻¹' {z | z 1 ∈ Icc (low σ η) (high σ η) ∧ z 0 ≤ 1})
      (U' := columnBox (-(σ * (1 + η))) (σ * (1 + η))) fun w hw => ?_,
    h.middle]
  · rw [RibbonPicture.map_congr_germ (f := g) (g := axisAffine (fun _ => 2) centre)
      (fun d hd => ?_) fun p hp => ?_]
    · rw [RibbonPicture.map_map _ (fun z => ?_) (fun z => ?_)]
      · congr 1
        funext z
        ext l
        fin_cases l <;> simp [centre] <;> ring
      all_goals exact ((axisScale _).hasFDerivAt.add_const _).differentiableAt.mdifferentiableAt
    · obtain ⟨d, hd, rfl⟩ := hd
      exact congrArg (axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0]) (h.direction d hd)
    · refine h.eventuallyEq_linear ?_
      rw [← h.middle] at hp
      have hp' := RibbonPicture.points_restrict_subset _ _ hp
      rcases hp with hp | hp
      · rw [restrict_ribbonSet] at hp
        exact (h.middle_mem hp' hp.2).1
      · obtain ⟨q, ⟨hq, p₀, hp₀⟩, p₁, rfl⟩ := mem_iUnion₂.1 hp
        have hmem : (q.1 p₁ : Space) ∈ (P.map (axisAffine (fun _ => σ) !₂[ρ / 4, 0, 0]) :
            SpacePicture κ Coupon).points := by
          rw [← h.middle]
          exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, p₀, hp₀⟩, p₁, rfl⟩)
        rw [RibbonPicture.points_map] at hmem
        obtain ⟨z, hz, hze⟩ := hmem
        obtain ⟨h0, h1, h2⟩ := h.bounded z hz
        refine (h.middle_mem hp' ⟨?_, ?_, ?_⟩).1 <;> rw [← hze] <;> simp
        · exact abs_le.2 ⟨by nlinarith [(abs_lt.1 h0).1, h.scale_pos],
            by nlinarith [(abs_lt.1 h0).2, h.scale_pos]⟩
        · rw [abs_of_pos h.scale_pos]
          exact (mul_le_of_le_one_right h.scale_pos.le h2.le).trans (by linarith)
        · exact ⟨by nlinarith [(abs_le.1 h1).1, h.scale_pos],
            by nlinarith [(abs_le.1 h1).2, h.scale_pos]⟩
  · constructor
    · rintro ⟨hy, hx⟩
      rcases h.near_or_right hw (h.slab_level hy) with ⟨hn, -⟩ | ⟨-, ⟨j, hj⟩, hfar, hball, hlow⟩
      · change g w 1 ∈ Icc (low σ η) (high σ η) at hy
        simp only [g, comp_apply, (h.apply_near hn).2.1, low, high, mem_Icc] at hy
        have hk : ∀ k, |w k| ≤ 1 := fun k => (PiLp.norm_apply_le w k).trans (by linarith)
        exact ⟨hk 0, hk 2, by linarith [hy.1], by linarith [hy.2]⟩
      · exfalso
        have h0 : w 0 = ρ / 4 + σ * x j := by rw [hj]; simp
        have h2 : w 2 = 0 := by rw [hj]; simp
        have hX := (h.right_covered j (h.slab_level hy)).1
        have := (BallHalfSpace.right_branch h2
          (by rw [h0]; linarith [(h.place_mem h.place_lt.1 j).1]) hball hlow).2.1
        change g w 0 ≤ 1 at hx
        simp only [g, comp_apply, h.fix w hfar.le] at hx hX
        rw [this, h0] at hx
        linarith
    · intro hcol
      obtain ⟨hn, h0⟩ := h.middle_mem hw hcol
      obtain ⟨a0, a1, -⟩ := h.apply_near hn
      show g w 1 ∈ Icc _ _ ∧ g w 0 ≤ 1
      simp only [g, comp_apply, a0, a1, low, high, mem_Icc]
      exact ⟨⟨by linarith [hcol.2.2.1], by linarith [hcol.2.2.2]⟩, by linarith⟩

include h in
/-- No coupon is in the part of the slab right of `x₀ = 1`. -/
lemma coupons_right :
    ((turned T Ψ).restrict {z | z 1 ∈ Icc (low σ η) (high σ η) ∧ 1 < z 0}).coupons = ∅ := by
  have hρ' := h.le_hundredth
  refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
  obtain ⟨hq, p, hp, hx⟩ := hq
  obtain ⟨f, hf, hz⟩ :=
    h.right_point (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) (h.slab_level hp) hx
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  set w := q₀.1 p
  have hw : w ∈ (RibbonPicture.ofGraph T.1).points := .inr (mem_iUnion₂.2 ⟨q₀, hq₀, p, rfl⟩)
  rcases h.near_or_right hw (h.slab_level hp) with ⟨hn, h0⟩ | ⟨hcol, -⟩
  · change (1 : ℝ) < halfSpaceMap (Ψ.toFun 1 w) 0 at hx
    rw [(h.apply_near hn).1] at hx
    linarith
  · exact eq_empty_iff_forall_notMem.1 h.bottom.coupons q₀ ⟨hq₀, p, hcol⟩

include h in
/-- The part of the slab right of `x₀ = 1` is vertical. -/
lemma isVertical_right :
    IsVertical ((turned T Ψ).restrict {z | z 1 ∈ Icc (low σ η) (high σ η) ∧ 1 < z 0})
      (turnEnds s) (low σ η) (high σ η) := by
  rw [← map_fst_rightList (x := x) (ρ := ρ) (σ := σ)]
  refine isVertical_of_list _ h.coupons_right (fun f hf => ?_) (fun f hf y hy => ?_)
    (Set.ext fun z => ?_) (fun d hd => ?_) (fun f hf d hd y hy he => ?_)
    (h.pairwise_rightList.imp fun hfg y _ => hfg y)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_))
    fin_cases l
    exacts [BallHalfSpace.continuous_rightBranch _, continuous_id, continuous_const]
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    simp
  · rw [restrict_ribbonSet]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, hy, hx⟩
      obtain ⟨f, hf, he⟩ := h.right_point (.inl hz) (h.slab_level hy) hx
      exact ⟨f, hf, z 1, hy, he.symm⟩
    · rintro ⟨f, hf, y, hy, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      obtain ⟨hX, hmem⟩ := h.right_covered j (h.slab_level hy)
      exact ⟨hmem, by simpa using hy, by simpa using hX⟩
  · obtain ⟨hd, hy, hx⟩ := hd
    obtain ⟨f, hf, he⟩ := h.right_point (.inl ⟨d, hd, rfl⟩) (h.slab_level hy) hx
    exact (h.right_isEnd hf (h.slab_level hy) hd he).2
  · exact (h.right_isEnd hf (h.slab_level (Ioo_subset_Icc_self hy)) hd.1 he).1


include h in
/-- In the slab the turned picture shows the word beside the right branches. -/
theorem isWordPicture_slab {v : List (SlicedTangle.Slice κ Coupon)}
    (hv : IsWordPicture P v s (-(1 + η)) (1 + η)) :
    IsWordPicture (turned T Ψ) (v.map (SlicedTangle.Slice.whisker · [] (turnEnds s)))
      (s ++ turnEnds s) (low σ η) (high σ η) := by
  set S : Set Space := {z | z 1 ∈ Icc (low σ η) (high σ η)}
  set A := (turned T Ψ).restrict {z | z ∈ S ∧ z 0 ≤ 1} with hAdef
  set B := (turned T Ψ).restrict {z | z ∈ S ∧ 1 < z 0} with hBdef
  have hρ := h.pos
  have hρ' := h.le_hundredth
  obtain ⟨-, hσ, -, he0⟩ := h.sizes
  have hAB : (turned T Ψ).restrict S = A.union B := by
    refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
    · exact (le_or_gt (d.framed.proj 0) 1).imp (fun hx => ⟨hd.1, hd.2, hx⟩)
        fun hx => ⟨hd.1, hd.2, hx⟩
    · rintro (hd | hd) <;> exact ⟨hd.1, hd.2.1⟩
    · rintro ⟨hq, p, hp⟩
      exact (le_or_gt (q.1 p 0) 1).imp (fun hx => ⟨hq, p, hp, hx⟩) fun hx => ⟨hq, p, hp, hx⟩
    · rintro (⟨hq, p, hp⟩ | ⟨hq, p, hp⟩) <;> exact ⟨hq, p, hp.1⟩
  have hA : A = P.map (axisAffine (fun _ => 2 * σ) (centre + !₂[ρ / 2, 0, 0])) := h.restrict_left
  have hBcoup : B.coupons = ∅ := h.coupons_right
  have hBv : IsVertical B (turnEnds s) (low σ η) (high σ η) := h.isVertical_right
  rw [← isWordPicture_restrict_iff le_rfl le_rfl, show (turned T Ψ).restrict
    {z | z 1 ∈ Icc (low σ η) (high σ η)} = A.union B from hAB]
  set τ : Space → Space := axisAffine (fun _ => 1) !₂[-1, 0, 0]
  set τ' : Space → Space := axisAffine (fun _ => 1) !₂[1, 0, 0]
  have hττ : τ' ∘ τ = id := by
    funext z
    ext l
    fin_cases l <;> simp [τ, τ']
  have hback : ∀ Q : SpacePicture κ Coupon,
      ((Q.map τ : SpacePicture κ Coupon).map τ' : SpacePicture κ Coupon) = Q := fun Q => by
    rw [RibbonPicture.map_map _ (fun z => ?_) (fun z => ?_), hττ]
    · refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
        RibbonPicture.coupons, tangentMap_id, RibbonPoint.framed, RibbonPoint.direction,
        RibbonPoint.colour]
    all_goals exact ((axisScale _).hasFDerivAt.add_const _).differentiableAt.mdifferentiableAt
  have hword : IsWordPicture (A.map τ) v s (low σ η) (high σ η) := by
    have h2 := hv.map_axisAffine (c := fun _ => 2 * σ) (fun _ => by linarith [h.scale_pos])
      (centre + !₂[ρ / 2, 0, 0])
    rw [← hA] at h2
    have h3 := h2.map_axisAffine (c := fun _ => (1 : ℝ)) (fun _ => one_pos) !₂[-1, 0, 0]
    convert h3 using 1 <;> simp [low, high, centre] <;> ring
  have hBv' : IsVertical ((B.map τ : SpacePicture κ Coupon).restrict
      {z | z 1 ∈ Icc (low σ η) (high σ η)}) (turnEnds s) (low σ η) (high σ η) := by
    have h2 : IsWordPicture B [] (turnEnds s) (low σ η) (high σ η) := by
      show IsVertical _ _ _ _
      rwa [RibbonPicture.restrict_eq_self fun z hz => ?_]
      rcases hz with hz | hz
      · rw [hBdef, restrict_ribbonSet] at hz
        exact hz.2.1
      · simp [hBcoup] at hz
    have h3 := h2.map_axisAffine (c := fun _ => (1 : ℝ)) (fun _ => one_pos) !₂[-1, 0, 0]
    simpa [τ, IsWordPicture] using h3
  have hbeside := IsWordPicture.beside_right (ε := 1 / 2) (by norm_num)
    (fun z hz => ?_) (fun z hz => ?_) (image_eq_empty.2 hBcoup) hBv' hword
  · have h4 := hbeside.map_axisAffine (c := fun _ => (1 : ℝ)) (fun _ => one_pos) !₂[1, 0, 0]
    rw [RibbonPicture.map_union, hback, hback] at h4
    simpa using h4
  · rw [RibbonPicture.points_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hA, RibbonPicture.points_map] at hu
    obtain ⟨u, hu, rfl⟩ := hu
    have := (abs_lt.1 (h.bounded u hu).1).2
    simp [τ, centre]
    nlinarith [h.scale_pos]
  · rw [RibbonPicture.points_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rcases hu with hu | hu
    · rw [hBdef, restrict_ribbonSet] at hu
      have : (1 : ℝ) < u 0 := hu.2.2
      simp [τ]
      linarith
    · simp [hBcoup] at hu

/-- The ends that the turned picture shows on the two levels of the slab. -/
theorem hasEnds_slab (h : BallPosition T P s t x x' ρ σ η Ψ) :
    HasEnds (turned T Ψ) {z ∈ (turned T Ψ).ribbonSet | z 1 = low σ η} (s ++ turnEnds s) ∧
      HasEnds (turned T Ψ) {z ∈ (turned T Ψ).ribbonSet | z 1 = high σ η}
        (t ++ turnEnds s) := by
  have hρ := h.pos
  have hρ' := h.le_hundredth
  obtain ⟨he, hσ, hσe, he0⟩ := h.sizes
  have key : ∀ (r : List (TangleEnd κ)) (y : Fin r.length → ℝ) (A B τ Y : ℝ),
      IsStraightRow (RibbonPicture.ofGraph T.1) r (fun j => ρ / 4 + σ * y j) A B →
      (∀ j, |y j| < 1) → τ ∈ Icc A B → |τ| ≤ σ * (1 + η) → Y = -1 + 2 * τ →
      HasEnds (turned T Ψ) {z ∈ (turned T Ψ).ribbonSet | z 1 = Y} (r ++ turnEnds s) := by
    intro r y A B τ Y hR hy hτ hτ' hY
    have hYs : |Y + 1| ≤ ρ ^ 2 / 100 := by
      rw [hY, show -1 + 2 * τ + 1 = 2 * τ by ring, abs_mul, abs_two]
      nlinarith
    set l := List.ofFn fun j => (r.get j,
      fun _ : ℝ => (!₂[2 * (ρ / 4 + σ * y j), Y, 0] : Space))
    have hsplit : {z ∈ (turned T Ψ).ribbonSet | z 1 = Y} =
        {z ∈ (turned T Ψ).ribbonSet | z 1 = Y ∧ z 0 ≤ 1} ∪
          {z ∈ (turned T Ψ).ribbonSet | z 1 = Y ∧ 1 < z 0} := Set.ext fun z =>
      ⟨fun hz => (le_or_gt (z 0) 1).imp (fun hx => ⟨hz.1, hz.2, hx⟩)
        fun hx => ⟨hz.1, hz.2, hx⟩, fun hz => hz.elim (fun hz => ⟨hz.1, hz.2.1⟩)
          fun hz => ⟨hz.1, hz.2.1⟩⟩
    rw [hsplit]
    refine HasEnds.append ?_ ?_ fun a ha b hb => ha.2.2.trans_lt hb.2.2
    · have hl : l.map Prod.fst = r := by simp [l, List.map_ofFn, Function.comp_def]
      have hnorm : ∀ j, ‖(!₂[ρ / 4 + σ * y j, τ, 0] : Space)‖ < ρ := fun j => by
        obtain ⟨h8, h2⟩ := h.place_mem hy j
        refine (sq_lt_sq₀ (norm_nonneg _) hρ.le).1 ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp
        nlinarith [abs_le.1 hτ', sq_abs τ, abs_nonneg τ]
      refine hl ▸ hasEnds_of_list (y := Y) l (fun z => ?_) (fun z hz => hz.1)
        (fun f hf d hd he' => ?_)
        (List.pairwise_ofFn.2 fun i j hij => by simpa using hR.strictMono hij)
      · simp only [l, List.mem_ofFn]
        constructor
        · rintro ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, hzY, hz0⟩
          change halfSpaceMap (Ψ.toFun 1 d.framed.proj) 1 = Y at hzY
          change halfSpaceMap (Ψ.toFun 1 d.framed.proj) 0 ≤ 1 at hz0
          set w := d.framed.proj with hwdef
          rcases h.near_or_right (w := w) (.inl ⟨d, hd, rfl⟩) (hzY ▸ hYs) with
            ⟨hn, -⟩ | ⟨-, ⟨i, hi⟩, hfar, hball, hlow⟩
          · obtain ⟨a0, a1, a2⟩ := h.apply_near hn
            have hk : ∀ k, |w k| ≤ 1 := fun k => (PiLp.norm_apply_le w k).trans (by linarith)
            have hw1 : w 1 = τ := by linarith
            obtain ⟨j, hj⟩ := hR.exists_place (z := w) ⟨d, hd, rfl⟩
              ⟨hk 0, hk 2, hw1 ▸ hτ⟩
            refine ⟨_, ⟨j, rfl⟩, ?_⟩
            show _ = halfSpaceMap (Ψ.toFun 1 w)
            have e0 : w 0 = ρ / 4 + σ * y j := by rw [hj]; simp
            have e2 : w 2 = 0 := by rw [hj]; simp
            ext k
            fin_cases k <;> simp [a0, a1, a2, e0, e2, hw1, hY]
          · exfalso
            have h0 : w 0 = ρ / 4 + σ * x i := by rw [hi]; simp
            have h2 : w 2 = 0 := by rw [hi]; simp
            have hb := (BallHalfSpace.right_branch h2
              (by rw [h0]; linarith [(h.place_mem h.place_lt.1 i).1]) hball hlow).2.1
            rw [h.fix w hfar.le] at hzY hz0
            rw [hb, h0, hzY] at hz0
            linarith [(h.right_covered i hYs).1]
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          obtain ⟨d, hd, hde⟩ := hR.covered j τ hτ
          obtain ⟨a0, a1, a2⟩ := h.apply_near (hnorm j)
          refine ⟨⟨_, ⟨d, hd, rfl⟩, ?_⟩, by simp, ?_⟩
          · show halfSpaceMap (Ψ.toFun 1 d.framed.proj) = _
            rw [show d.framed.proj = _ from hde]
            ext k
            fin_cases k <;> simp [a0, a1, a2, hY]
          · simp
            linarith [(h.place_mem hy j).2]
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
        obtain ⟨d, hd, rfl⟩ := hd
        set w := d.framed.proj
        change halfSpaceMap (Ψ.toFun 1 w) = !₂[2 * (ρ / 4 + σ * y j), Y, 0] at he'
        rcases h.near_or_right (w := w) (.inl ⟨d, hd, rfl⟩) (by rw [he']; simpa using hYs) with
          ⟨hn, -⟩ | ⟨-, ⟨i, hi⟩, hfar, hball, hlow⟩
        · obtain ⟨a0, a1, a2⟩ := h.apply_near hn
          rw [he'] at a0 a1 a2
          simp at a0 a1 a2
          have hwe : w = !₂[ρ / 4 + σ * y j, τ, 0] := by
            ext k
            fin_cases k
            · simp; linarith
            · simp; linarith
            · simp; linarith
          obtain ⟨hcol, hdir⟩ := hR.isEnd hτ hd hwe
          refine ⟨hcol, ?_⟩
          have hproj : d.direction.proj = w := RibbonPicture.direction_proj _ d hd
          have hc : coord 1 (tangentMap (𝓡 3) (𝓡 3) (halfSpaceMap ∘ Ψ.toFun 1) d.direction) =
              2 * coord 1 d.direction := by
            rw [tangentMap_coord, hproj, (h.eventuallyEq_linear hn).fderiv_eq,
              show fderiv ℝ (axisAffine (fun _ => 2) centre) w = axisScale fun _ => 2 from
                ((axisScale _).hasFDerivAt.add_const centre).fderiv]
            exact axisScale_apply _ (d.direction.2 : Space) 1
          show bif (r.get j).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) _ d.direction)
            else coord 1 (tangentMap (𝓡 3) (𝓡 3) _ d.direction) < 0
          rw [hc]
          cases hb : (r.get j).2 <;> simp only [hb, cond_true, cond_false] at hdir ⊢ <;> linarith
        · exfalso
          have h0 : w 0 = ρ / 4 + σ * x i := by rw [hi]; simp
          have h2 : w 2 = 0 := by rw [hi]; simp
          have hb := (BallHalfSpace.right_branch h2
            (by rw [h0]; linarith [(h.place_mem h.place_lt.1 i).1]) hball hlow).2.1
          rw [h.fix w hfar.le] at he'
          rw [he', h0] at hb
          simp at hb
          linarith [(h.right_covered i hYs).1, (h.place_mem hy j).2]
    · rw [← map_fst_rightList (x := x) (ρ := ρ) (σ := σ)]
      refine hasEnds_of_list (y := Y) _ (fun z => ?_) (fun z hz => hz.1)
        (fun f hf d hd he' => (h.right_isEnd hf hYs hd he').1)
        (h.pairwise_rightList.imp fun hfg => hfg Y)
      constructor
      · rintro ⟨hz, hzY, hx⟩
        obtain ⟨f, hf, e⟩ := h.right_point (.inl hz) (hzY ▸ hYs) hx
        exact ⟨f, hf, by rw [← hzY]; exact e.symm⟩
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
        obtain ⟨hX, hmem⟩ := h.right_covered j hYs
        exact ⟨hmem, by simp, by simpa using hX⟩
  exact ⟨key s x _ _ (-(σ * (1 + η))) _ h.bottom h.place_lt.1 ⟨by linarith, le_rfl⟩
      (by rw [abs_neg, abs_of_pos he0]) (by simp only [low]; ring),
    key t x' _ _ (σ * (1 + η)) _ h.top h.place_lt.2 ⟨le_rfl, by linarith⟩
      (by rw [abs_of_pos he0]) (by simp only [high])⟩

end BallPosition

end Canon.Skein

end

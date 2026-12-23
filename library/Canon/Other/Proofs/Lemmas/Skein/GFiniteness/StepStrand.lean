import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Step strands

A step strand is an arc in space that is a graph over the height, the second coordinate, framed
horizontally in the plane of the drawing and to the left of its core. Step strands and flat squares
make up the pictures of the local pieces of the probes.

## Main definitions

* `Canon.Skein.StepStrand`: a step strand with its parametrised band.
* `Canon.Skein.FlatSquare`: a flat coupon with what it carries.
* `Canon.Skein.stepPicture`: the picture of step strands and flat squares.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space framedPoint)

universe u v

/-- An arc that is the graph of two smooth functions of the height over an interval and leaves both
ends vertically, with a colour, a direction, upwards exactly if the flag is set, and the length of
its framing vectors. -/
structure StepStrand (κ : Type u) where
  /-- The colour. -/
  colour : κ
  /-- The strand runs upwards. -/
  up : Bool
  /-- The lowest height. -/
  lo : ℝ
  /-- The highest height. -/
  hi : ℝ
  /-- The length of the framing vectors. -/
  width : ℝ
  /-- The first coordinate as a function of the height. -/
  x : ℝ → ℝ
  /-- The third coordinate as a function of the height. -/
  w : ℝ → ℝ
  lo_lt_hi : lo < hi
  width_pos : 0 < width
  smooth_x : ContDiff ℝ ∞ x
  smooth_w : ContDiff ℝ ∞ w
  flat_lo : deriv x lo = 0 ∧ deriv w lo = 0
  flat_hi : deriv x hi = 0 ∧ deriv w hi = 0

namespace StepStrand

variable {κ : Type u} (S : StepStrand κ)

/-- The end that the strand shows on every horizontal line. -/
abbrev tip : TangleEnd κ := (S.colour, S.up)

/-- The point at a height. -/
def point (y : ℝ) : Space := !₂[S.x y, y, S.w y]

/-- The height at a parameter: from one end of the interval to the other in the direction of the
strand. -/
def height (t : ℝ) : ℝ :=
  (bif S.up then S.lo else S.hi) + t * (bif S.up then S.hi - S.lo else S.lo - S.hi)

/-- The rate of the height in the parameter. -/
def rate : ℝ := bif S.up then S.hi - S.lo else S.lo - S.hi

/-- The framing vector, the same at all points: horizontal and to the left. -/
def framing : Space := (bif S.up then -S.width else S.width) • EuclideanSpace.single 0 1

/-- The band: points with framing vectors, parametrised by `[0, 1]`. -/
def band (t : ℝ) : TangentBundle (𝓡 3) Space := framedPoint (S.point (S.height t)) S.framing

/-- The velocity at a height for the unit rate. -/
def slope (y : ℝ) : Space := !₂[deriv S.x y, 1, deriv S.w y]

@[simp] lemma point_apply_zero (y : ℝ) : S.point y 0 = S.x y := rfl

@[simp] lemma point_apply_one (y : ℝ) : S.point y 1 = y := rfl

@[simp] lemma point_apply_two (y : ℝ) : S.point y 2 = S.w y := rfl

/-- The height is the starting height moved at the rate. -/
lemma height_eq (t : ℝ) : S.height t = (bif S.up then S.lo else S.hi) + t * S.rate := rfl

/-- The heights at the two ends. -/
lemma height_zero_one :
    S.height 0 = (bif S.up then S.lo else S.hi) ∧
      S.height 1 = (bif S.up then S.hi else S.lo) := by
  cases h : S.up <;> simp [height, h]

/-- The parameters run once over the interval of heights. -/
lemma bijOn_height : BijOn S.height (Icc 0 1) (Icc S.lo S.hi) := by
  have hd : 0 < S.hi - S.lo := sub_pos.2 S.lo_lt_hi
  refine ⟨fun t ht => ?_, fun t _ t' _ h => ?_, fun y hy => ?_⟩
  · obtain ⟨h0, h1⟩ := ht
    cases h : S.up <;> simp only [height, h, cond_true, cond_false] <;>
      constructor <;> nlinarith
  · cases hb : S.up <;> simp only [height, hb, cond_true, cond_false] at h <;> nlinarith
  · obtain ⟨h0, h1⟩ := hy
    cases h : S.up
    · refine ⟨(S.hi - y) / (S.hi - S.lo), ⟨div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith)⟩, ?_⟩
      simp only [height, h, cond_false]
      field_simp
      ring
    · refine ⟨(y - S.lo) / (S.hi - S.lo), ⟨div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith)⟩, ?_⟩
      simp only [height, h, cond_true]
      field_simp
      ring

/-- The point is smooth. -/
lemma contDiff_point : ContDiff ℝ ∞ S.point := contDiff_euclidean.2 fun j => by
  have := S.smooth_x
  have := S.smooth_w
  fin_cases j <;> simp [point] <;> fun_prop

/-- The band is smooth. -/
lemma contMDiff_band : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ S.band :=
  RibbonExamples.contMDiff_framedPoint
    (S.contDiff_point.comp (contDiff_const.add (contDiff_id.mul contDiff_const))) contDiff_const

/-- The derivative along the height. -/
lemma hasDerivAt_point (y : ℝ) : HasDerivAt S.point (S.slope y) y := by
  have e : ∀ a b c : ℝ, a • (EuclideanSpace.single 0 1 : Space) +
      (b • (EuclideanSpace.single 1 1 : Space) + c • EuclideanSpace.single 2 1) = !₂[a, b, c] :=
    fun a b c => by ext i; fin_cases i <;> simp
  have key : HasDerivAt (fun s => S.x s • (EuclideanSpace.single 0 1 : Space) +
      (s • (EuclideanSpace.single 1 1 : Space) + S.w s • EuclideanSpace.single 2 1))
      (deriv S.x y • (EuclideanSpace.single 0 1 : Space) +
        ((1 : ℝ) • (EuclideanSpace.single 1 1 : Space) +
          deriv S.w y • EuclideanSpace.single 2 1)) y :=
    (((S.smooth_x.differentiable (by simp) y).hasDerivAt.smul_const _).fun_add
      (((hasDerivAt_id' y).smul_const _).fun_add
        ((S.smooth_w.differentiable (by simp) y).hasDerivAt.smul_const _)))
  simp only [e] at key
  exact key

/-- The velocity of the band. -/
lemma hasDerivAt_band (t : ℝ) :
    HasDerivAt (fun u => (S.band u).proj) (S.rate • S.slope (S.height t)) t := by
  have h : HasDerivAt S.height S.rate t := by
    exact (((hasDerivAt_id' t).mul_const S.rate).const_add
      (bif S.up then S.lo else S.hi)).congr_deriv (one_mul _)
  exact (S.hasDerivAt_point (S.height t)).scomp t h

/-- The velocity within the unit interval. -/
lemma velocity_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (S.band u).proj) (Icc 0 1) t (1 : ℝ) : Space) =
      S.rate • S.slope (S.height t) :=
  RibbonExamples.velocityWithin_eq _ (S.hasDerivAt_band t) ht

/-- The rate has the sign of the direction. -/
lemma rate_pos : bif S.up then 0 < S.rate else S.rate < 0 := by
  cases h : S.up <;> simp [rate, h, S.lo_lt_hi]

/-- The velocity and the framing are independent. -/
lemma independent_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ (M := Space)
    ![(mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (S.band u).proj) (Icc 0 1) t (1 : ℝ) : Space),
      S.framing] := by
  rw [S.velocity_band ht, LinearIndependent.pair_iff]
  intro a b hab
  have h0 := congrArg (fun p : Space => p 0) hab
  have h1 := congrArg (fun p : Space => p 1) hab
  have hr := S.rate_pos
  have hw := S.width_pos
  cases h : S.up <;> simp [slope, framing, h] at h0 h1 hr <;>
    obtain rfl : a = 0 := h1.resolve_right (by linarith) <;>
    exact ⟨rfl, by simpa [hw.ne'] using h0⟩

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The picture of one strand. -/
def picture : SpacePicture κ Coupon :=
  (RibbonPicture.strandRibbon S.band (Icc 0 1) S.colour, ∅)

end StepStrand

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (κ Coupon) in
/-- A flat coupon in space with what it carries. -/
structure FlatSquare where
  /-- The lower left corner. -/
  corner : Space
  /-- The width. -/
  width : ℝ
  /-- The height. -/
  height : ℝ
  /-- What it carries. -/
  label : CouponLabel κ Coupon
  width_pos : 0 < width
  height_pos : 0 < height

/-- The square as a map of the plane. -/
def FlatSquare.map (Q : FlatSquare κ Coupon) : ℝ × ℝ → Space :=
  flatCoupon Q.corner Q.width Q.height

/-- The coordinates of a point of a square lie between those of its corners. -/
lemma FlatSquare.map_mem (Q : FlatSquare κ Coupon) (p : Icc (0 : ℝ × ℝ) 1) :
    Q.map p 0 ∈ Icc (Q.corner 0) (Q.corner 0 + Q.width) ∧
      Q.map p 1 ∈ Icc (Q.corner 1) (Q.corner 1 + Q.height) ∧ Q.map p 2 = Q.corner 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
  simp at h1 h2 h3 h4
  have := Q.width_pos
  have := Q.height_pos
  simp [FlatSquare.map, RibbonExamples.flatCoupon_apply]
  refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith

variable {ι ι' : Type*} (S : ι → StepStrand κ) (Q : ι' → FlatSquare κ Coupon)

/-- The picture of step strands and flat squares. -/
def stepPicture : SpacePicture κ Coupon :=
  (⋃ i, RibbonPicture.strandRibbon (S i).band (Icc 0 1) (S i).colour,
    range fun j => (fun p : Icc (0 : ℝ × ℝ) 1 => (Q j).map p, (Q j).label))

/-- The decorated points of a picture of step strands. -/
lemma mem_ribbons_stepPicture {d : RibbonPoint κ (𝓡 3) Space} :
    d ∈ (stepPicture S Q).ribbons ↔ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = ((S i).band t,
        framedPoint ((S i).point ((S i).height t)) (r • (S i).rate • (S i).slope ((S i).height t)),
        (S i).colour) := by
  simp only [RibbonPicture.ribbons, stepPicture, mem_iUnion, RibbonPicture.strandRibbon,
    mem_ofPred_eq]
  constructor <;> rintro ⟨i, t, ht, r, hr, rfl⟩ <;> refine ⟨i, t, ht, r, hr, ?_⟩
  · dsimp only [tangentMapWithin]
    rw [(S i).velocity_band ht]
    rfl
  · dsimp only [tangentMapWithin]
    rw [(S i).velocity_band ht]
    rfl

/-- The points of the strands. -/
lemma mem_ribbonSet_stepPicture {z : Space} :
    z ∈ (stepPicture S Q).ribbonSet ↔ ∃ i, ∃ y ∈ Icc (S i).lo (S i).hi, z = (S i).point y := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨i, t, ht, r, -, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
    exact ⟨i, _, (S i).bijOn_height.mapsTo ht, rfl⟩
  · rintro ⟨i, y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (S i).bijOn_height.surjOn hy
    exact ⟨_, (mem_ribbons_stepPicture S Q).2 ⟨i, t, ht, 1, one_pos, rfl⟩, rfl⟩

/-- The points of a picture of step strands and squares. -/
lemma mem_points_stepPicture {z : Space} :
    z ∈ (stepPicture S Q).points ↔ (∃ i, ∃ y ∈ Icc (S i).lo (S i).hi, z = (S i).point y) ∨
      ∃ j, ∃ p : Icc (0 : ℝ × ℝ) 1, z = (Q j).map p := by
  simp only [RibbonPicture.points, mem_union, mem_ribbonSet_stepPicture, mem_iUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c, ⟨j, rfl⟩, p, rfl⟩
    exact ⟨j, p, rfl⟩
  · rintro ⟨j, p, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, p, rfl⟩

section Rescale

/-- The derivative of a function of a rescaled height, scaled and shifted. -/
private lemma deriv_comp_rescale {f : ℝ → ℝ} (y : ℝ) (hf : ContDiff ℝ ∞ f) {c d m k : ℝ} :
    deriv (fun u => c * f ((u - d) / m) + k) y = c * (deriv f ((y - d) / m) / m) := by
  have h := (((hf.differentiable (by simp) ((y - d) / m)).hasDerivAt.comp y
    (((hasDerivAt_id' y).sub_const d).div_const m)).const_mul c).add_const k
  refine h.deriv.trans ?_
  ring

/-- The scaling of the three coordinates by the given factors. -/
def axisScale (a : Fin 3 → ℝ) : Space →L[ℝ] Space :=
  ∑ i, (a i • EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- The scaling of the coordinates followed by a translation. -/
def axisAffine (a : Fin 3 → ℝ) (b z : Space) : Space := axisScale a z + b

/-- The coordinates of a scaled point. -/
@[simp] lemma axisScale_apply (a : Fin 3 → ℝ) (z : Space) (i : Fin 3) :
    axisScale a z i = a i * z i := by
  fin_cases i <;> simp [axisScale, Fin.sum_univ_three]

/-- The differential of a scaling followed by a translation. -/
lemma tangentMap_axisAffine (a : Fin 3 → ℝ) (b p v : Space) :
    tangentMap (𝓡 3) (𝓡 3) (axisAffine a b) (framedPoint p v) =
      framedPoint (axisAffine a b p) (axisScale a v) := by
  have h : HasFDerivAt (axisAffine a b) (axisScale a) p := (axisScale a).hasFDerivAt.add_const b
  simp only [tangentMap, framedPoint, mfderiv_eq_fderiv, h.fderiv]
  rfl

namespace StepStrand

variable (S : StepStrand κ) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (b : Space)

/-- The strand moved by a scaling of the coordinates by positive factors and a translation. -/
def rescale : StepStrand κ where
  colour := S.colour
  up := S.up
  lo := a 1 * S.lo + b 1
  hi := a 1 * S.hi + b 1
  width := a 0 * S.width
  x y := a 0 * S.x ((y - b 1) / a 1) + b 0
  w y := a 2 * S.w ((y - b 1) / a 1) + b 2
  lo_lt_hi := by nlinarith [S.lo_lt_hi, ha 1]
  width_pos := mul_pos (ha 0) S.width_pos
  smooth_x := by have := S.smooth_x; fun_prop
  smooth_w := by have := S.smooth_w; fun_prop
  flat_lo := by
    have h : (a 1 * S.lo + b 1 - b 1) / a 1 = S.lo := by field_simp [(ha 1).ne']; ring
    constructor <;>
      rw [deriv_comp_rescale _ (by first | exact S.smooth_x | exact S.smooth_w), h] <;>
      simp [S.flat_lo.1, S.flat_lo.2]
  flat_hi := by
    have h : (a 1 * S.hi + b 1 - b 1) / a 1 = S.hi := by field_simp [(ha 1).ne']; ring
    constructor <;>
      rw [deriv_comp_rescale _ (by first | exact S.smooth_x | exact S.smooth_w), h] <;>
      simp [S.flat_hi.1, S.flat_hi.2]

/-- The height of the moved strand is the moved height. -/
lemma height_rescale (t : ℝ) : (S.rescale ha b).height t = a 1 * S.height t + b 1 := by
  cases h : S.up <;> simp [height, rescale, h] <;> ring

/-- The point of the moved strand at a moved height is the moved point. -/
lemma point_rescale (y : ℝ) :
    (S.rescale ha b).point (a 1 * y + b 1) = axisAffine a b (S.point y) := by
  have h : a 1 * y / a 1 = y := mul_div_cancel_left₀ y (ha 1).ne'
  ext i
  fin_cases i <;> simp [rescale, point, axisAffine, h]

/-- The band of the moved strand is the moved band. -/
lemma band_rescale (t : ℝ) :
    (S.rescale ha b).band t = tangentMap (𝓡 3) (𝓡 3) (axisAffine a b) (S.band t) := by
  rw [band, band, tangentMap_axisAffine, height_rescale, point_rescale]
  refine congrArg (framedPoint _) ?_
  ext i
  cases h : S.up <;> fin_cases i <;> simp [framing, rescale, h, mul_comm]

/-- The velocity of the moved strand is the moved velocity. -/
lemma velocity_rescale (t : ℝ) : (S.rescale ha b).rate • (S.rescale ha b).slope
    ((S.rescale ha b).height t) = axisScale a (S.rate • S.slope (S.height t)) := by
  have h : (a 1 * S.height t + b 1 - b 1) / a 1 = S.height t := by field_simp [(ha 1).ne']; ring
  have hr : (S.rescale ha b).rate = a 1 * S.rate := by
    cases hu : S.up <;> simp [rate, rescale, hu] <;> ring
  have hx : deriv (S.rescale ha b).x (a 1 * S.height t + b 1) =
      a 0 * (deriv S.x (S.height t) / a 1) := by
    simp only [rescale]; rw [deriv_comp_rescale _ S.smooth_x, h]
  have hw : deriv (S.rescale ha b).w (a 1 * S.height t + b 1) =
      a 2 * (deriv S.w (S.height t) / a 1) := by
    simp only [rescale]; rw [deriv_comp_rescale _ S.smooth_w, h]
  rw [height_rescale, hr]
  ext i
  have := (ha 1).ne'
  fin_cases i <;> simp [slope, hx, hw] <;> field_simp

end StepStrand

/-- The square moved by a scaling of the coordinates by positive factors and a translation. -/
def FlatSquare.rescale (Q : FlatSquare κ Coupon) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (b : Space) :
    FlatSquare κ Coupon :=
  ⟨axisAffine a b Q.corner, a 0 * Q.width, a 1 * Q.height, Q.label, mul_pos (ha 0) Q.width_pos,
    mul_pos (ha 1) Q.height_pos⟩

/-- A scaling by positive factors and a translation takes a picture of step strands and squares to
one. -/
theorem map_stepPicture {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (b : Space) :
    (stepPicture S Q).map (axisAffine a b) =
      stepPicture (fun i => (S i).rescale ha b) fun j => (Q j).rescale ha b := by
  refine Prod.ext (Set.ext fun d => ?_) ?_
  · simp only [RibbonPicture.map, mem_image]
    refine Iff.trans ⟨?_, ?_⟩ (mem_ribbons_stepPicture _ (fun j => (Q j).rescale ha b)).symm
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
      refine ⟨i, t, ht, r, hr, ?_⟩
      rw [(S i).band_rescale, (S i).velocity_rescale, (S i).height_rescale, (S i).point_rescale,
        ← map_smul, ← tangentMap_axisAffine]
      rfl
    · rintro ⟨i, t, ht, r, hr, rfl⟩
      refine ⟨_, (mem_ribbons_stepPicture S Q).2 ⟨i, t, ht, r, hr, rfl⟩, ?_⟩
      rw [(S i).band_rescale, (S i).velocity_rescale, (S i).height_rescale, (S i).point_rescale,
        ← map_smul, ← tangentMap_axisAffine]
      rfl
  · simp only [RibbonPicture.map, RibbonPicture.coupons, stepPicture, ← range_comp]
    refine congrArg range (funext fun j => Prod.ext (funext fun p => ?_) rfl)
    ext i
    fin_cases i <;>
      simp [axisAffine, FlatSquare.map, FlatSquare.rescale, RibbonExamples.flatCoupon_apply] <;>
      ring

end Rescale

end Canon.Skein

end

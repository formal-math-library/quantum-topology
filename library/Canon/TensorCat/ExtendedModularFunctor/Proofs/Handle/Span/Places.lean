/-
Columns along the loop through two halves of a handle.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Tubes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Tube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Columns along the loop

Three placings of a column of space in the coordinates about the loop.  The long one covers the
loop except a gap about the foot `a` and has slope one where the coupons of two arcs sit, so that
two coupons one above the other become the coupons of the two arcs.  The paired one has the loop
on its left strand, and its left half is the long one.  The spare one is a thin column about a
parallel line, in which a closed expression of two coupons shows a straight strand across the
paired one.

## Main definitions

* `BordismPresentation.ModularFunctor.longHeight`, `spareHeight`: the heights.
* `BordismPresentation.ModularFunctor.longPlace`, `pairPlace`, `sparePlace`: the placings.

## Main results

* `BordismPresentation.ModularFunctor.pairPlace_leftHalf`.
* `BordismPresentation.ModularFunctor.IsHandleMap.isColumnChart_loopLine`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface RibbonGraphB Metric Set Filter Function Manifold
open DGGPR.Spanning (column)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A bend which is `0` up to `0` and has slope at most one. -/
def heightBend (s : ℝ) : ℝ :=
  s * expNegInvGlue (10 * s)

theorem contDiff_heightBend : ContDiff ℝ ∞ heightBend :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id))

theorem heightBend_of_nonpos {s : ℝ} (hs : s ≤ 0) : heightBend s = 0 := by
  rw [heightBend, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The slope of the bend is zero up to `0` and at most one after it. -/
theorem exists_hasDerivAt_heightBend (s : ℝ) :
    ∃ d ∈ Icc (0 : ℝ) 1, (s ≤ 0 → d = 0) ∧ HasDerivAt heightBend d s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds hs).mono fun t ht => heightBend_of_nonpos ht.le)⟩
  · have hd := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)
      (10 * (0 : ℝ))).hasDerivAt
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, ?_⟩
    refine ((hasDerivAt_id' (0 : ℝ)).mul
      (hd.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul 10))).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp [expNegInvGlue.zero_of_nonpos]
  · have h10 : (0 : ℝ) < 10 * s := by linarith
    refine ⟨expNegInvGlue (10 * s) * (1 + (10 * s)⁻¹), ⟨?_, ?_⟩, fun h => absurd h (not_le.2 hs),
      ?_⟩
    · have := expNegInvGlue.nonneg (10 * s)
      positivity
    · rw [expNegInvGlue, if_neg (not_le.2 h10)]
      calc Real.exp (-(10 * s)⁻¹) * (1 + (10 * s)⁻¹)
          ≤ Real.exp (-(10 * s)⁻¹) * Real.exp (10 * s)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (10 * s)⁻¹])
              (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · refine ((hasDerivAt_id' s).mul ((expNegInvGlue_hasDerivAt_of_pos h10).comp s
        ((hasDerivAt_id' s).const_mul 10))).congr_deriv ?_
      simp only [Function.comp_apply, mul_one, one_mul]
      field_simp

/-- The heights of the long column: `z + 3/4` on the lower coupon, `z + 9/4` on the upper one,
bent into `(0, 4)`. -/
def longHeight (z : ℝ) : ℝ :=
  z + 3 / 4 + 3 / 2 * Real.smoothTransition (6 * z - 5 / 2) + 9 / 10 * heightBend (1 / 12 - z) -
    9 / 10 * heightBend (z - 11 / 12)

theorem contDiff_longHeight : ContDiff ℝ ∞ longHeight :=
  (((contDiff_id.add contDiff_const).add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add
    (contDiff_const.mul (contDiff_heightBend.comp (contDiff_const.sub contDiff_id)))).sub
      (contDiff_const.mul (contDiff_heightBend.comp (contDiff_id.sub contDiff_const)))

/-- The heights increase. -/
theorem exists_hasDerivAt_longHeight (z : ℝ) : ∃ d > (0 : ℝ), HasDerivAt longHeight d z := by
  have hT := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (6 * z - 5 / 2)).hasDerivAt
  have hT0 : 0 ≤ deriv Real.smoothTransition (6 * z - 5 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  obtain ⟨d₁, ⟨h₁, h₁'⟩, h₁0, hd₁⟩ := exists_hasDerivAt_heightBend (1 / 12 - z)
  obtain ⟨d₂, ⟨h₂, h₂'⟩, h₂0, hd₂⟩ := exists_hasDerivAt_heightBend (z - 11 / 12)
  refine ⟨1 + 3 / 2 * (deriv Real.smoothTransition (6 * z - 5 / 2) * 6) + 9 / 10 * (d₁ * -1) -
    9 / 10 * (d₂ * 1), ?_, ?_⟩
  · rcases le_or_gt z (1 / 2) with h | h
    · rw [h₂0 (by linarith)]
      linarith
    · rw [h₁0 (by linarith)]
      linarith
  · have hi : HasDerivAt (fun t : ℝ => 6 * t - 5 / 2) 6 z := by
      simpa using ((hasDerivAt_id' z).const_mul (6 : ℝ)).sub_const (5 / 2)
    exact ((((hasDerivAt_id' z).add_const (3 / 4)).add ((hT.comp z hi).const_mul (3 / 2))).add
        ((hd₁.comp z ((hasDerivAt_id' z).const_sub (1 / 12))).const_mul (9 / 10))).sub
          ((hd₂.comp z ((hasDerivAt_id' z).sub_const (11 / 12))).const_mul (9 / 10))

/-- The heights increase strictly. -/
theorem strictMono_longHeight : StrictMono longHeight :=
  strictMono_of_deriv_pos fun z => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_longHeight z
    rwa [hd'.deriv]

/-- On the lower coupon the height is `z + 3/4`. -/
theorem longHeight_of_low {z : ℝ} (hz : z ∈ Icc (1 / 12 : ℝ) (5 / 12)) :
    longHeight z = z + 3 / 4 := by
  rw [longHeight, heightBend_of_nonpos (by linarith [hz.1]),
    heightBend_of_nonpos (by linarith [hz.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hz.2])]
  ring

/-- On the upper coupon the height is `z + 9/4`. -/
theorem longHeight_of_high {z : ℝ} (hz : z ∈ Icc (7 / 12 : ℝ) (11 / 12)) :
    longHeight z = z + 9 / 4 := by
  rw [longHeight, heightBend_of_nonpos (by linarith [hz.1]),
    heightBend_of_nonpos (by linarith [hz.2]),
    Real.smoothTransition.one_of_one_le (by linarith [hz.1])]
  ring

/-- The column lies over the heights between `1/2` and `7/2`. -/
theorem longHeight_neg_one : 1 / 2 < longHeight (-1) := by
  rw [longHeight, heightBend_of_nonpos (by norm_num : (-1 : ℝ) - 11 / 12 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by norm_num : (6 : ℝ) * -1 - 5 / 2 ≤ 0)]
  have h : 1 - (10 * (1 / 12 - -1 : ℝ))⁻¹ ≤ expNegInvGlue (10 * (1 / 12 - -1)) := by
    rw [expNegInvGlue, if_neg (by norm_num)]
    linarith [Real.add_one_le_exp (-(10 * (1 / 12 - -1 : ℝ))⁻¹)]
  rw [heightBend]
  norm_num at h ⊢
  linarith

/-- The column lies over the heights between `1/2` and `7/2`. -/
theorem longHeight_two : longHeight 2 < 7 / 2 := by
  rw [longHeight, heightBend_of_nonpos (by norm_num : (1 / 12 : ℝ) - 2 ≤ 0),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 * 2 - 5 / 2)]
  have h : 1 - (10 * (2 - 11 / 12 : ℝ))⁻¹ ≤ expNegInvGlue (10 * (2 - 11 / 12)) := by
    rw [expNegInvGlue, if_neg (by norm_num)]
    linarith [Real.add_one_le_exp (-(10 * (2 - 11 / 12 : ℝ))⁻¹)]
  rw [heightBend]
  norm_num at h ⊢
  linarith

/-- On the region of the column the heights stay in `(0, 4)`. -/
theorem longHeight_mem {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 3) : longHeight z ∈ Ioo (0 : ℝ) 4 := by
  constructor
  · refine lt_trans ?_ (strictMono_longHeight hz.1)
    rw [longHeight, heightBend_of_nonpos (by norm_num : (-2 : ℝ) - 11 / 12 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by norm_num : (6 : ℝ) * -2 - 5 / 2 ≤ 0)]
    have h : 1 - (10 * (1 / 12 - -2 : ℝ))⁻¹ ≤ expNegInvGlue (10 * (1 / 12 - -2)) := by
      rw [expNegInvGlue, if_neg (by norm_num)]
      linarith [Real.add_one_le_exp (-(10 * (1 / 12 - -2 : ℝ))⁻¹)]
    rw [heightBend]
    norm_num at h ⊢
    linarith
  · refine lt_trans (strictMono_longHeight hz.2) ?_
    rw [longHeight, heightBend_of_nonpos (by norm_num : (1 / 12 : ℝ) - 3 ≤ 0),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 * 3 - 5 / 2)]
    have h : 1 - (10 * (3 - 11 / 12 : ℝ))⁻¹ ≤ expNegInvGlue (10 * (3 - 11 / 12)) := by
      rw [expNegInvGlue, if_neg (by norm_num)]
      linarith [Real.add_one_le_exp (-(10 * (3 - 11 / 12 : ℝ))⁻¹)]
    rw [heightBend]
    norm_num at h ⊢
    linarith

/-- The heights of the spare column: the middle third covers those between `1/2` and `7/2`. -/
def spareHeight (z : ℝ) : ℝ :=
  2 + 4 / Real.pi * Real.arctan (60 * (z - 1 / 2))

theorem contDiff_spareHeight : ContDiff ℝ ∞ spareHeight :=
  contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- The heights increase. -/
theorem exists_hasDerivAt_spareHeight (z : ℝ) : ∃ d > (0 : ℝ), HasDerivAt spareHeight d z :=
  ⟨4 / Real.pi * ((1 / (1 + (60 * (z - 1 / 2)) ^ 2)) * (60 * 1)), by positivity,
    (((((hasDerivAt_id' z).sub_const (1 / 2)).const_mul 60).arctan).const_mul
      (4 / Real.pi)).const_add 2⟩

/-- The heights increase strictly. -/
theorem strictMono_spareHeight : StrictMono spareHeight :=
  strictMono_of_deriv_pos fun z => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_spareHeight z
    rwa [hd'.deriv]

/-- The heights stay in `(0, 4)`. -/
theorem spareHeight_mem (z : ℝ) : spareHeight z ∈ Ioo (0 : ℝ) 4 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (60 * (z - 1 / 2))
  have h2 := Real.arctan_lt_pi_div_two (60 * (z - 1 / 2))
  have hpos : 0 < 4 / Real.pi := by positivity
  have e : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; ring
  constructor <;> simp only [spareHeight]
  · nlinarith [mul_lt_mul_of_pos_left h1 hpos]
  · nlinarith [mul_lt_mul_of_pos_left h2 hpos]

/-- The middle third covers the heights of the long column. -/
theorem spareHeight_third : spareHeight (1 / 3) < 1 / 2 ∧ 7 / 2 < spareHeight (2 / 3) := by
  have h10 : Real.pi / 2 - 1 / 10 ≤ Real.arctan 10 := by
    have h := Real.arctan_inv_of_pos (show (0 : ℝ) < 10 by norm_num)
    have h' : Real.arctan (10 : ℝ)⁻¹ ≤ 1 / 10 := by
      rw [one_div]
      have := Real.le_tan (x := Real.arctan (10 : ℝ)⁻¹) (by positivity)
        (Real.arctan_lt_pi_div_two _)
      rwa [Real.tan_arctan] at this
    linarith
  have hpos : 0 < 4 / Real.pi := by positivity
  have e : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; ring
  have hlt : 4 / Real.pi * (1 / 10) < 1 / 2 := by
    have := Real.pi_gt_three
    rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    linarith
  constructor <;> simp only [spareHeight] <;> norm_num [Real.arctan_neg] <;>
    nlinarith [mul_le_mul_of_nonneg_left h10 hpos.le]

/-- The shape of a column before it is placed: scaled, moved sideways by `w`, its heights changed
by `η`. -/
def columnShape (w sx sy c : ℝ) (η : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (sx * (p.1 - 1 / 2), sy * (p.2.1 - c) + w, η p.2.2)

/-- The standard placing of space in loop coordinates: the first direction goes to `-i`. -/
def loopCoord : ℝ × ℝ × ℝ → ℂ × ℝ :=
  tubePlace 1 (0, 0) 1 0

/-- The long column, with the loop on its axis. -/
def longPlace : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) longHeight

/-- The paired column, with the loop on its left strand. -/
def pairPlace : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape 0 (1 / 16) (1 / 8) (1 / 4) longHeight

/-- The spare column, about the right strand of the paired one. -/
def sparePlace : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape (1 / 16) (1 / 64) (1 / 64) (1 / 2) spareHeight

/-- The region on which the columns are placed. -/
def placeRegion : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1 - 1 / 2| < 1 ∧ |p.2.1 - 1 / 2| < 1 ∧ p.2.2 ∈ Ioo (-2 : ℝ) 3}

theorem isOpen_placeRegion : IsOpen placeRegion :=
  (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).abs
      continuous_const).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))

theorem column_subset_placeRegion : column ⊆ placeRegion := by
  rintro p ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩, by linarith,
    by linarith⟩

/-- The left half of the paired column is the long column. -/
theorem pairPlace_leftHalf (x y z : ℝ) : pairPlace (x, y / 2, z) = longPlace (x, y, z) := by
  simp only [pairPlace, longPlace, comp_apply, columnShape]
  congr 3
  ring

/-- A place in loop coordinates. -/
theorem loopCoord_apply (p : ℝ × ℝ × ℝ) :
    loopCoord p = (-Complex.I * ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I), p.2.2) := by
  simp [loopCoord, tubePlace]

/-- The distance of a place from the loop. -/
theorem norm_loopCoord_le (p : ℝ × ℝ × ℝ) : ‖(loopCoord p).1‖ ≤ |p.1| + |p.2.1| := by
  rw [loopCoord_apply, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The shape of a column is regular and positive. -/
theorem preservesAt_columnShape {w sx sy c : ℝ} (hx : 0 < sx) (hy : 0 < sy) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hd : ∀ z, ∃ d > (0 : ℝ), HasDerivAt η d z) (p : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (columnShape w sx sy c η) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (columnShape w sx sy c η) p := by
  have hs : ContDiff ℝ ∞ (columnShape w sx sy c η) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
      (((contDiff_const.mul (contDiff_snd.fst.sub contDiff_const)).add contDiff_const).prodMk
        (hη.comp contDiff_snd.snd))
  refine ⟨(hs.differentiable (by simp) p).mdifferentiableAt,
    preservesAt_space_of_det3_pos ?_⟩
  obtain ⟨d, hd0, hd⟩ := hd p.2.2
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt (columnShape w sx sy c η) _ p :=
    ((X.hasFDerivAt.sub_const (1 / 2)).const_mul sx).prodMk
      ((((Y.hasFDerivAt.sub_const c).const_mul sy).add_const w).prodMk
        (hd.comp_hasFDerivAt p Z.hasFDerivAt))
  rw [h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z]
  positivity

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The standard placing about the loop preserves orientation. -/
theorem IsHandleMap.preservesAt_loopCoord {p : ℝ × ℝ × ℝ}
    (hp : (loopCoord p).1 ∈ ball (0 : ℂ) (1 / 4)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt Z.orientation
      (loopLine X a b q j₁ j₂ ∘ loopCoord) p := by
  set Φ := tubeDiffeo (0, 0) 0 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0)
  set o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
  set f := loopLine X a b q j₁ j₂ ∘ loopCoord
  set O := loopCoord ⁻¹' (ball (0 : ℂ) (1 / 4) ×ˢ univ)
  have hO : IsPreconnected O :=
    Φ.toHomeomorph.isPreconnected_preimage.2
      (((convex_ball (0 : ℂ) (1 / 4)).isPreconnected).prod isPreconnected_univ)
  have hloc : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f x := fun x hx =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (Φ.isLocalDiffeomorph x)
      (hq.regular_loopLine hg hx.1)
  set x₀ : ℝ × ℝ × ℝ := (0, 0, 1 / 2)
  have hx₀ : loopCoord x₀ = ((0 : ℂ), (1 / 2 : ℝ)) := by simp [x₀, loopCoord_apply]
  have hmem : x₀ ∈ O := by
    show loopCoord x₀ ∈ ball (0 : ℂ) (1 / 4) ×ˢ (univ : Set ℝ)
    rw [hx₀]
    exact ⟨mem_ball_self (by norm_num), trivial⟩
  have hstart : o.PreservesAt Z.orientation f x₀ := by
    obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
    have h1 : o.PreservesAt B.orientation (arcMap X a b q ∘ tubePlace 1 (0, 0) 1 0) x₀ := by
      refine preservesAt_tube (i := a) (show (0 : ℝ) < 1 / 4 by norm_num) two_pos
        (lt_min hδ one_pos) hq.regular_arc (fun z hz u hu => ?_) one_pos one_pos _ _ ?_
      · rw [arcMap, if_pos (hu.2.le.trans (min_le_right _ _))]
        exact hin a z hz u ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩
      · show loopCoord x₀ ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2
        rw [hx₀]
        exact ⟨mem_ball_self (by norm_num), by norm_num, by norm_num⟩
    have hoff : arcMap X a b q (loopCoord x₀) ∉ B.inCollar '' {p | p.1.1 0 = 0} := fun hm => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      rw [hx₀] at hy
      exact hq.arcMap_notMem_inEnd (p := ((0 : ℂ), (1 / 2 : ℝ))) ⟨by norm_num, by norm_num⟩
        ⟨y, hy.symm⟩
    refine ((hg.preservesAt_right _ hoff).comp (f := arcMap X a b q ∘ loopCoord) h1
      ((hg.isLocalDiffeomorphAt_right _ hoff).mdifferentiableAt (n := ∞) (by simp)) ?_)
        |>.congr_of_eventuallyEq ?_
    · refine ((hq.regular_arc _ ?_).mdifferentiableAt (n := ∞) (by simp)).comp x₀
        ((Φ.isLocalDiffeomorph x₀).mdifferentiableAt (n := ∞) (by simp))
      show loopCoord x₀ ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2
      rw [hx₀]
      exact ⟨mem_ball_self (by norm_num), by norm_num, by norm_num⟩
    · filter_upwards [(isOpen_Ioo.preimage (Φ.continuous.snd)).mem_nhds
        (show (loopCoord x₀).2 ∈ Ioo (0 : ℝ) 2 by rw [hx₀]; constructor <;> norm_num)] with x hx
      exact (loopLine_of_mem_second (loopCoord x).1 (h := (loopCoord x).2)
        (Ioo_subset_Icc_self hx)).symm
  exact Manifold.Orientation.PreservesAt.of_isPreconnected hO
    (fun x hx => (hloc x hx).contMDiffAt.of_le (by simp))
    (fun x hx => ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).bijective)
    hmem hstart (show p ∈ O from ⟨hp, trivial⟩)

/-- **Placed columns are charts.**  A column with its shape in the tube of radius `1/4` and its
heights in a window of the length four is a chart of the gluing. -/
theorem IsHandleMap.isColumnChart_loopLine {w sx sy c : ℝ} (hx : 0 < sx) (hy : 0 < sy)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hd : ∀ z, ∃ d > (0 : ℝ), HasDerivAt η d z) {h₀ : ℝ}
    (hη4 : ∀ z ∈ Ioo (-2 : ℝ) 3, η z ∈ Ioo h₀ (h₀ + 4))
    (hw : ∀ p ∈ placeRegion, |sx * (p.1 - 1 / 2)| + |sy * (p.2.1 - c) + w| < 1 / 4) :
    let χ := loopLine X a b q j₁ j₂ ∘ loopCoord ∘ columnShape w sx sy c η
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ placeRegion ∧ InjOn χ placeRegion ∧
      ∀ p ∈ placeRegion,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          Z.orientation χ p := by
  intro χ
  have hball : ∀ p ∈ placeRegion,
      (loopCoord (columnShape w sx sy c η p)).1 ∈ ball (0 : ℂ) (1 / 4) := fun p hp =>
    mem_ball_zero_iff.2 ((norm_loopCoord_le _).trans_lt (hw p hp))
  have hs : ContDiff ℝ ∞ (columnShape w sx sy c η) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
      (((contDiff_const.mul (contDiff_snd.fst.sub contDiff_const)).add contDiff_const).prodMk
        (hη.comp contDiff_snd.snd))
  have hcd : ∀ p ∈ placeRegion, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (loopLine X a b q j₁ j₂ ∘ loopCoord) (columnShape w sx sy c η p) := fun p hp =>
    (hq.regular_loopLine hg (hball p hp)).contMDiffAt.comp _
      ((tubeDiffeo (0, 0) 0 (one_ne_zero : (1 : ℝ) ≠ 0)
        (one_ne_zero : (1 : ℝ) ≠ 0)).contMDiff _)
  refine ⟨fun p hp => ((hcd p hp).comp p hs.contMDiff.contMDiffAt).contMDiffWithinAt,
    fun p hp p' hp' e => ?_, fun p hp => ?_⟩
  · obtain ⟨e₁, n, e₂⟩ := (hq.loopLine_eq_iff hg
      (ball_subset_ball (by norm_num) (hball p hp))
      (ball_subset_ball (by norm_num) (hball p' hp'))).1 e
    simp only [loopCoord_apply, columnShape] at e₁ e₂
    have h₁ := hη4 _ hp.2.2
    have h₂ := hη4 _ hp'.2.2
    have hn : n = 0 := by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hn, Int.cast_zero, zero_mul, add_zero] at e₂
    have hmono : StrictMono η := strictMono_of_deriv_pos fun z => by
      obtain ⟨d, hd0, hd'⟩ := hd z
      rwa [hd'.deriv]
    have e3 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e₁
    have hre := congrArg Complex.re e3
    have him := congrArg Complex.im e3
    simp at hre him
    exact Prod.ext (hre.resolve_right hx.ne') (Prod.ext (him.resolve_right hy.ne')
      (hmono.injective (by simpa using e₂)))
  · obtain ⟨hsd, hsp⟩ := preservesAt_columnShape (w := w) (c := c) hx hy hη hd p
    exact (hq.preservesAt_loopCoord hg (hball p hp)).comp hsp
      ((hcd p hp).mdifferentiableAt (by simp)) hsd

end BordismPresentation.ModularFunctor

end

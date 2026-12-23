/-
The column of the arc of a handle space read along the arc over the centre of the square.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Split.ArcModel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The column of the arc along an arc in the cube

The column about the arc of a handle space, with its axis at the heights between `-3/2` and `5/2`,
is laid along the arc of the cube with both ends on the bottom face.  The height is carried to
the parameter of the arc by an exponential, so that the lower two thirds of the middle part stay
in the first straight piece of the arc, and the square of a coupon there stands upright.

## Main definitions

* `BordismPresentation.ModularFunctor.arcTime`: the parameter of the arc at a height.
* `BordismPresentation.ModularFunctor.arcTube ε`: the column of width `ε` along the arc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function RibbonGraphB DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The parameter of the arc at the height `t` of the column. -/
def arcTime (t : ℝ) : ℝ :=
  (Real.exp (Real.log 4 * (t + 3 / 2)) - 1) / 255

/-- The parameters of the arc and the two coordinates across it of a point of the column. -/
def arcCoord (ε : ℝ) (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (arcTime c.2.2, ε * (c.1 - 1 / 2), ε * (c.2.1 - 1 / 2))

/-- The point of the column with given parameter and coordinates across the arc. -/
def arcUncoord (ε : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + q.2.1 / ε, 1 / 2 + q.2.2 / ε, Real.log (255 * q.1 + 1) / Real.log 4 - 3 / 2)

/-- The column of width `ε` along the arc. -/
def arcTube (ε : ℝ) (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  arcPoint false (arcCoord ε c)

theorem log_four_pos : 0 < Real.log 4 :=
  Real.log_pos (by norm_num)

theorem strictMono_arcTime : StrictMono arcTime := fun s t h => by
  unfold arcTime
  have : Real.exp (Real.log 4 * (s + 3 / 2)) < Real.exp (Real.log 4 * (t + 3 / 2)) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by linarith) log_four_pos)
  linarith

theorem arcTime_bottom : arcTime (-(3 / 2)) = 0 := by
  simp [arcTime]

theorem arcTime_top : arcTime (5 / 2) = 1 := by
  rw [arcTime, show Real.log 4 * ((5 / 2 : ℝ) + 3 / 2) = ((4 : ℕ) : ℝ) * Real.log 4 by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num

/-- The heights up to `3/2` go to the first third of the arc. -/
theorem arcTime_lt_third {t : ℝ} (ht : t ≤ 3 / 2) : arcTime t < 1 / 3 := by
  refine (strictMono_arcTime.monotone ht).trans_lt ?_
  rw [arcTime, show Real.log 4 * ((3 / 2 : ℝ) + 3 / 2) = ((3 : ℕ) : ℝ) * Real.log 4 by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num

theorem arcTime_mem_Ioo {t : ℝ} :
    arcTime t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
  rw [mem_Ioo, mem_Ioo, ← arcTime_bottom, ← arcTime_top, strictMono_arcTime.lt_iff_lt,
    strictMono_arcTime.lt_iff_lt]

theorem arcTime_mem_Icc {t : ℝ} (ht : t ∈ Icc (-(3 / 2) : ℝ) (5 / 2)) :
    arcTime t ∈ Icc (0 : ℝ) 1 := by
  rw [← arcTime_bottom, ← arcTime_top]
  exact ⟨strictMono_arcTime.monotone ht.1, strictMono_arcTime.monotone ht.2⟩

theorem contDiff_arcTime : ContDiff ℝ ∞ arcTime :=
  ((contDiff_const.mul (contDiff_id.add contDiff_const)).exp.sub contDiff_const).div_const _

theorem hasDerivAt_arcTime (t : ℝ) :
    HasDerivAt arcTime (Real.exp (Real.log 4 * (t + 3 / 2)) * Real.log 4 / 255) t := by
  have h := ((((hasDerivAt_id t).add_const (3 / 2 : ℝ)).const_mul (Real.log 4)).exp.sub_const
    1).div_const (255 : ℝ)
  simp only [id, mul_one] at h
  exact h

theorem deriv_arcTime_pos (t : ℝ) : 0 < deriv arcTime t := by
  rw [(hasDerivAt_arcTime t).deriv]
  exact div_pos (mul_pos (Real.exp_pos _) log_four_pos) (by norm_num)

theorem arcUncoord_arcCoord {ε : ℝ} (hε : ε ≠ 0) (c : ℝ × ℝ × ℝ) :
    arcUncoord ε (arcCoord ε c) = c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [arcUncoord, arcCoord, mul_div_cancel_left₀ _ hε]
  · simp [arcUncoord, arcCoord, mul_div_cancel_left₀ _ hε]
  · show Real.log (255 * arcTime c.2.2 + 1) / Real.log 4 - 3 / 2 = c.2.2
    rw [arcTime, mul_div_cancel₀ _ (by norm_num : (255 : ℝ) ≠ 0), sub_add_cancel, Real.log_exp,
      mul_div_cancel_left₀ _ log_four_pos.ne', add_sub_cancel_right]

theorem arcCoord_arcUncoord {ε : ℝ} (hε : ε ≠ 0) {q : ℝ × ℝ × ℝ} (hq : 0 < 255 * q.1 + 1) :
    arcCoord ε (arcUncoord ε q) = q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (Real.exp (Real.log 4 * (Real.log (255 * q.1 + 1) / Real.log 4 - 3 / 2 + 3 / 2)) - 1) /
      255 = q.1
    rw [sub_add_cancel, mul_div_cancel₀ _ log_four_pos.ne', Real.exp_log hq]
    ring
  · simp [arcUncoord, arcCoord, mul_div_cancel₀ _ hε]
  · simp [arcUncoord, arcCoord, mul_div_cancel₀ _ hε]

theorem contDiff_arcCoord (ε : ℝ) : ContDiff ℝ ∞ (arcCoord ε) :=
  (contDiff_arcTime.comp contDiff_snd.snd).prodMk
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
      (contDiff_const.mul (contDiff_snd.fst.sub contDiff_const)))

theorem contDiffAt_arcUncoord (ε : ℝ) {q : ℝ × ℝ × ℝ} (hq : 0 < 255 * q.1 + 1) :
    ContDiffAt ℝ ∞ (arcUncoord ε) q :=
  (contDiffAt_const.add (contDiffAt_snd.fst.div_const _)).prodMk
    ((contDiffAt_const.add (contDiffAt_snd.snd.div_const _)).prodMk
      ((((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const).log hq.ne').div_const _ |>.sub
        contDiffAt_const))

/-- The reading of a point in the column preserves the orientation of space. -/
theorem preservesAt_arcUncoord {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : 0 < 255 * q.1 + 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (arcUncoord ε) q := by
  have hc := arcCoord_arcUncoord hε.ne' hq
  set c := arcUncoord ε q
  have hd : HasFDerivAt (arcCoord ε)
      ((deriv arcTime c.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (ε • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) c :=
    HasFDerivAt.prodMk
      ((hasDerivAt_arcTime c.2.2).differentiableAt.hasDerivAt.comp_hasFDerivAt
        (f := fun x : ℝ × ℝ × ℝ => x.2.2) c
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt))
      ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).sub_const
        (1 / 2 : ℝ) |>.const_mul ε).prodMk
        (((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).sub_const (1 / 2 : ℝ)).const_mul ε))
  refine hc ▸ Manifold.Orientation.PreservesAt.of_comp_right (j := arcCoord ε)
    (ψ := arcUncoord ε) (w := c) (preservesAt_space_of_det3_pos ?_) ?_
    ((contDiffAt_arcUncoord ε (hc.symm ▸ hq)).differentiableAt (by simp)).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt
  · rw [hd.fderiv]
    simp [det3]
    exact mul_pos hε (mul_pos hε (deriv_arcTime_pos _))
  · exact (Manifold.Orientation.preservesAt_id _ c).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (arcUncoord_arcCoord hε.ne' x).symm)

theorem contDiff_arcTube (ε : ℝ) : ContDiff ℝ ∞ (arcTube ε) :=
  (contDiff_arcPoint false).comp (contDiff_arcCoord ε)

/-- The axis of the column runs along the arc. -/
theorem arcTube_axis (ε t : ℝ) :
    arcTube ε (1 / 2, 1 / 2, t) = centreArc false (arcTime t) := by
  simp [arcTube, arcCoord, arcPoint_line]

/-- The velocity of the arc at the height `t`. -/
theorem hasDerivAt_centreArc_arcTime (t : ℝ) :
    HasDerivAt (fun s => centreArc false (arcTime s))
      (deriv arcTime t • deriv (centreArc false) (arcTime t)) t :=
  (((contDiff_arc false 0 _).differentiable (by simp)) _).hasDerivAt.scomp t
    (contDiff_arcTime.differentiable (by simp) t).hasDerivAt

/-- Along the axis the column carries the heights to the velocity of the arc and the first
direction to itself, scaled by the width. -/
theorem fderiv_arcTube_axis (ε t x z : ℝ) :
    fderiv ℝ (arcTube ε) (1 / 2, 1 / 2, t) (x, 0, z) =
      (ε * x, (0 : ℝ), (0 : ℝ)) +
        z • (deriv arcTime t • deriv (centreArc false) (arcTime t)) := by
  set p : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t)
  have hP : HasFDerivAt (arcTube ε) (fderiv ℝ (arcTube ε) p) p :=
    ((contDiff_arcTube ε).differentiable (by simp) p).hasFDerivAt
  have e1 : fderiv ℝ (arcTube ε) p (1, 0, 0) = (ε, 0, 0) := by
    have hγ : HasDerivAt (fun s : ℝ => ((1 / 2 + s, 1 / 2, t) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    have h0 : (fun s : ℝ => ((1 / 2 + s, 1 / 2, t) : ℝ × ℝ × ℝ)) 0 = p := by simp [p]
    refine ((hP.comp_hasDerivAt_of_eq 0 hγ h0.symm).unique ?_)
    have e : (arcTube ε ∘ fun s : ℝ => ((1 / 2 + s, 1 / 2, t) : ℝ × ℝ × ℝ)) =
        fun s => centreArc false (arcTime t) + (ε * s, 0, 0) := funext fun s => by
      simp [arcTube, arcCoord, arcPoint_line]
    rw [e]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ε).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add
        (centreArc false (arcTime t))
  have e3 : fderiv ℝ (arcTube ε) p (0, 0, 1) =
      deriv arcTime t • deriv (centreArc false) (arcTime t) := by
    have hγ : HasDerivAt (fun s : ℝ => ((1 / 2, 1 / 2, s) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id t))
    refine ((hP.comp_hasDerivAt_of_eq t hγ rfl).unique ?_)
    rw [show (arcTube ε ∘ fun s : ℝ => ((1 / 2, 1 / 2, s) : ℝ × ℝ × ℝ)) =
      fun s => centreArc false (arcTime s) from funext (arcTube_axis ε)]
    exact hasDerivAt_centreArc_arcTime t
  have hv : ((x, 0, z) : ℝ × ℝ × ℝ) = x • (1, 0, 0) + z • (0, 0, 1) := by simp
  rw [hv, map_add, map_smul, map_smul, e1, e3]
  simp [mul_comm]

/-- Near the first foot the column is affine. -/
theorem arcTube_of_lt {ε : ℝ} {c : ℝ × ℝ × ℝ} (h : arcTime c.2.2 < 1 / 3) :
    arcTube ε c = (1 / 2 + ε * (c.1 - 1 / 2), 1 / 4 + ε * (c.2.1 - 1 / 2), arcTime c.2.2) := by
  have e := arcPoint_arcEnd false false h (ε * (c.1 - 1 / 2)) (ε * (c.2.1 - 1 / 2))
  simpa [arcEnd, endHeight, outward, level, arcTube, arcCoord] using e

/-- Near the second foot the column is affine, turned over. -/
theorem arcTube_of_gt {ε : ℝ} {c : ℝ × ℝ × ℝ} (h : 2 / 3 < arcTime c.2.2) :
    arcTube ε c =
      (1 / 2 + ε * (c.1 - 1 / 2), 3 / 4 - ε * (c.2.1 - 1 / 2), 1 - arcTime c.2.2) := by
  have e := arcPoint_arcEnd false true (w := 1 - arcTime c.2.2) (by linarith)
    (ε * (c.1 - 1 / 2)) (-(ε * (c.2.1 - 1 / 2)))
  simpa [arcEnd, endHeight, outward, level, arcTube, arcCoord, sub_eq_add_neg] using e

end BordismPresentation.ModularFunctor

end

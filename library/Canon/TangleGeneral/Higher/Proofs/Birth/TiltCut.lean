import Canon.TangleGeneral.Higher.Proofs.Birth.MovedVertical
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltMove
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltStar
import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze

/-!
# The tilt of a family about a fold cuts submersively

The tilt of the profile of a family about a fold is an isotopy which takes the squeezed boxes back
into the boxes of the family.  At an interval of the axis there is no tilted point of the fold, and
at one of the last time a tilted point of the fold rises.  So the pulled back family is cut
submersively by the squeezed intervals.

## Main definitions

* `TangleGeneral.Higher.starTilt`: the isotopy.
* `TangleGeneral.Higher.HasFoldSlopes`: at the fold the vertical space has the slope of the profile.

## Main results

* `TangleGeneral.Higher.pullback_starTilt_mem`: boxes go into boxes.
* `TangleGeneral.Higher.pullback_starTilt_last_of_eq`: the fold goes to the tilted profile.
* `TangleGeneral.Higher.isCutInto_starTilt`: the cuts.
-/

open Set HigherBord
open TangleGeneral.Generation (AmbientMove)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {I₀ : ∀ i, IntSimplex (K i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ}

/-- **The isotopy tilting a smooth star profile.** -/
def starTilt (C : StarProfile (lastTwoIntervals I₀)) (hC : IsSmoothProfile C.profile)
    (hn : 0 < n) (hT : ContDiff ℝ ∞ T) : AmbientMove 0 (k + (n + 1)) l :=
  (isTiltRoom_starProfile C hC (I₀ (Fin.last (k + n))).smooth_a
    (I₀ (Fin.last (k + n))).smooth_b).tiltAmbient (axisDir_ne_last hn) hT

variable (C : StarProfile (lastTwoIntervals I₀)) (hC : IsSmoothProfile C.profile) (hn : 0 < n)
  (hT : ContDiff ℝ ∞ T)

include hn in
/-- The span of the axis of the squeezed intervals. -/
theorem foldIntervals_one_span (s : ExtSimplex l) :
    (foldIntervals C hC (fun _ ↦ 1) (axisDir k n)).a 0 s = C.spanStart s ∧
      (foldIntervals C hC (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s = C.spanEnd s :=
  ⟨((foldIntervals_one C hC hn 0 0 s).1).trans (if_pos (C.first_zero_last s).1),
    ((foldIntervals_one C hC hn 0 (Fin.last _) s).2).trans (if_neg (C.first_zero_last s).2)⟩

include hn in
/-- **The squeezed boxes go into the given ones.** -/
theorem pullback_starTilt_mem (x : Total 0 (k + (n + 1)) l)
    (hx : x.2 ∈ boxFamily (foldIntervals C hC fun _ ↦ 1)) :
    ((starTilt C hC hn hT).pullback x).2 ∈ boxFamily I₀ := by
  refine (isTiltRoom_starProfile C hC (I₀ (Fin.last (k + n))).smooth_a
    (I₀ (Fin.last (k + n))).smooth_b).pullback_tiltAmbient_mem (axisDir_ne_last hn) hT
    (boxFamily_foldIntervals_subset C hC _ hn) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) x hx
  · rw [(foldIntervals_one_span C hC hn s).1, (foldIntervals_one_span C hC hn s).2,
      pointValue_val, pointValue_val]
    exact Ioo_subset_Icc_self
  · exact (pointValue_val (fun s ↦ (I₀ (Fin.last (k + n))).a 0 s) s).ge
  · exact (pointValue_val (fun s ↦ (I₀ (Fin.last (k + n))).b (Fin.last _) s) s).le

/-- A point moves in the last coordinate alone. -/
theorem pullback_starTilt_of_ne (x : Total 0 (k + (n + 1)) l) {i : Fin (k + (n + 1))}
    (hi : i ≠ Fin.last (k + n)) : ((starTilt C hC hn hT).pullback x).2.1 i = x.2.1 i :=
  IsTiltRoom.pullback_tiltAmbient_of_ne _ _ hT x hi

/-- **A point which comes back to the profile lies on the tilted one.** -/
theorem pullback_starTilt_last_of_eq (x : Total 0 (k + (n + 1)) l)
    (h : ((starTilt C hC hn hT).pullback x).2.1 (Fin.last (k + n)) =
      C.profile (x.2.1 (axisDir k n), x.2.2)) :
    x.2.1 (Fin.last (k + n)) =
      tiltedProfile C (fun w ↦ tiltStage T (w, 1)) (x.2.1 (axisDir k n), x.2.2) := by
  have e : (1 + tiltFactor (profileFunction C) (pointValue C.straightStart)
      (pointValue C.straightEnd) (pointValue C.spanStart) (pointValue C.spanEnd)
      (pointValue ((lastTwoIntervals I₀).lo 1 0))
      (pointValue ((lastTwoIntervals I₀).hi 1 (Fin.last _))) T (x.2.2.1, 1)) *
        ((starTilt C hC hn hT).pullback x).2.1 (Fin.last (k + n)) = _ :=
    IsTiltRoom.pullback_tiltAmbient_last _ _ hT x
  rw [h] at e
  simp only [tiltRise, profileFunction, simplexPoint_val] at e
  simp only [tiltedProfile, spanTilted, profileFunction, simplexPoint_val]
  linear_combination -e

variable (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)

/-- **At the fold the vertical space has the slope of the profile**: a vertical vector reads one in
the axis and the derivative of the profile in the last time. -/
def HasFoldSlopes (C : StarProfile (lastTwoIntervals σ.I)) : Prop :=
  ∀ x ∈ σ.M, IsFoldTangent σ.M x → ∃ u ∈ verticalSpace σ.M x, u.2 (axisDir k n) = 1 ∧
    u.2 (Fin.last (k + n)) =
      deriv (fun Y ↦ C.profile (Y, x.2.2)) (x.2.1 (axisDir k n))

/-- **The tilt of a family about a fold is cut submersively** by the squeezed intervals. -/
theorem isCutInto_starTilt (C : StarProfile (lastTwoIntervals σ.I)) (h : IsFoldFamily σ C)
    (hs : HasFoldSlopes σ C) (hC : IsSmoothProfile C.profile) :
    (starTilt C hC hn hT).IsCutInto σ (foldIntervals C hC fun _ ↦ 1) := by
  have hroom := isTiltRoom_starProfile C hC (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b
  have hτ : ContDiff ℝ ∞ fun w : Fin (l + 1) → ℝ ↦ tiltStage T (w, (1 : ℝ)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hT)
  have hst := isStraightFold_tiltedProfile C hC (σ.I (Fin.last (k + n))).smooth_a
    (σ.I (Fin.last (k + n))).smooth_b hτ fun _ ↦ Real.smoothTransition.nonneg _
  -- a point of the fold comes to the straight part
  have hfoldpt : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily (foldIntervals C hC fun _ ↦ 1) →
      (starTilt C hC hn hT).pullback x ∈ σ.M →
      IsFoldTangent σ.M ((starTilt C hC hn hT).pullback x) →
      x.2.1 (axisDir k n) ∈ Ioo (C.straightStart x.2.2) (C.straightEnd x.2.2) ∧
        x.2.1 (Fin.last (k + n)) =
          tiltedProfile C (fun w ↦ tiltStage T (w, 1)) (x.2.1 (axisDir k n), x.2.2) := by
    intro x hbox hy hfold
    obtain ⟨-, hv⟩ := h _ hy hfold
    rw [pullback_starTilt_of_ne C hC hn hT x (axisDir_ne_last hn)] at hv
    have e := pullback_starTilt_last_of_eq C hC hn hT x hv
    refine ⟨hst.mem_Ioo_of_mem_span fun r ↦ ?_, e⟩
    have hb := hbox (lastTwoDir k n r)
    rw [← e]
    fin_cases r
    · exact ⟨((foldIntervals_one C hC hn 0 0 _).1).ge.trans_lt hb.1,
        hb.2.trans_le (foldIntervals_one C hC hn 0 (Fin.last _) _).2.le⟩
    · exact ⟨((foldIntervals_one C hC hn 1 0 _).1).ge.trans_lt hb.1,
        hb.2.trans_le (foldIntervals_one C hC hn 1 (Fin.last _) _).2.le⟩
  refine hroom.isCutInto_tiltAmbient (axisDir_ne_last hn) hT (fun i ↦ Fin.le_last i)
    (fun i hi ↦ le_axisDir hi) (fun i hi j x hbox hy h₁ h₂ ↦ ?_) fun j x hy hbox h₁ h₂ ↦ ?_
  · change (starTilt C hC hn hT).pullback x ∈ σ.M at hy
    have hco := pullback_starTilt_of_ne C hC hn hT x hi
    by_cases hi₀ : i = axisDir k n
    · subst hi₀
      refine isSubmersiveOnAt_cutProj_axisDir σ hy fun hfold ↦ ?_
      obtain ⟨⟨hX₀, hX₁⟩, -⟩ := hfoldpt x hbox hy hfold
      change ((foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n 0)).a j x.2.2 ≤ _) at h₁
      change (_ ≤ (foldIntervals C hC (fun _ ↦ 1) (lastTwoDir k n 0)).b j x.2.2) at h₂
      rw [(foldIntervals_one C hC hn 0 j x.2.2).1] at h₁
      rw [(foldIntervals_one C hC hn 0 j x.2.2).2] at h₂
      rcases hst.first x.2.2 j with hle | hle
      · exact hX₀.not_ge (h₂.trans hle)
      · exact hX₁.not_ge (hle.trans h₁)
    · rw [foldIntervals_of_ne C hC _ hi₀ hi] at h₁ h₂
      exact σ.cut_submersive i j _ hy (h₁.trans_eq hco.symm) (hco.le.trans h₂)
  change (starTilt C hC hn hT).pullback x ∈ σ.M at hy
  by_contra hsub
  have hzero : ∀ v ∈ verticalSpace ((starTilt C hC hn hT).pullback ⁻¹' σ.M) x,
      v.2 (Fin.last (k + n)) = 0 := fun v hv ↦ by_contra fun hv0 ↦
    hsub (isSubmersiveOnAt_cutProj_last_of_simplexProj
      ((starTilt C hC hn hT).isSubmersiveOnAt_pullback σ hy) hv hv0)
  set s := x.2.2
  set X := x.2.1 (axisDir k n)
  set a := tiltFactor (profileFunction C) (pointValue C.straightStart) (pointValue C.straightEnd)
    (pointValue C.spanStart) (pointValue C.spanEnd) (pointValue ((lastTwoIntervals σ.I).lo 1 0))
    (pointValue ((lastTwoIntervals σ.I).hi 1 (Fin.last _))) T (s.1, 1)
  set b := tiltStage T (s.1, 1) * spanTiltRate (profileFunction C) (pointValue C.straightStart)
    (pointValue C.straightEnd) s.1
  set g' := deriv (fun Y ↦ C.profile (Y, s)) X with hg'
  -- vertical vectors of the family read in the two last coordinates of the moved ones
  have key : ∀ u ∈ verticalSpace σ.M ((starTilt C hC hn hT).pullback x),
      (1 + a) * u.2 (Fin.last (k + n)) = (a * g' - b) * u.2 (axisDir k n) := by
    intro u hu
    let G : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ := fun y ↦
      ((starTilt C hC hn hT).pullback (x.1, y, s)).2.1
    have hG : DifferentiableAt ℝ G x.2.1 := by
      have e : G = fun y ↦ untiltCoords (axisDir k n) (Fin.last (k + n)) (profileFunction C)
          (pointValue C.straightStart) (pointValue C.straightEnd) (pointValue C.spanStart)
          (pointValue C.spanEnd) (pointValue ((lastTwoIntervals σ.I).lo 1 0))
          (pointValue ((lastTwoIntervals σ.I).hi 1 (Fin.last _))) T (y, (s.1, 1)) :=
        funext fun y ↦ by
        simp only [G]
        rw [starTilt, IsTiltRoom.tiltAmbient, AmbientMove.pullback_ofCoordinates]
      rw [e]
      exact ((hroom.contDiff_untiltCoords hT).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    obtain ⟨v, hv, huv⟩ :=
      (starTilt C hC hn hT).exists_mem_verticalSpace_pullback σ hy hG (fun _ ↦ rfl) hu
    have hd : ∀ i, HasFDerivAt (fun y ↦ G y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).comp
          (fderiv ℝ G x.2.1)) x.2.1 := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt.comp
        x.2.1 hG.hasFDerivAt
    have hax : v.2 (axisDir k n) = u.2 (axisDir k n) := by
      have e : (fun y ↦ G y (axisDir k n)) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (axisDir k n) :=
        funext fun y ↦ pullback_starTilt_of_ne C hC hn hT (x.1, y, s) (axisDir_ne_last hn)
      have h' := hd (axisDir k n)
      rw [e] at h'
      rw [← huv]
      exact DFunLike.congr_fun
        ((ContinuousLinearMap.hasFDerivAt _).unique h') v.2
    have hgd : HasDerivAt (fun Y ↦ profileFunction C (Y, s.1)) g' X := by
      have := ((hroom.contDiff_slice s.1).differentiable (by simp) X).hasDerivAt
      rwa [show deriv (fun Y ↦ profileFunction C (Y, s.1)) X = g' by
        simp [g', profileFunction, simplexPoint_val]] at this
    have hP := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) i).hasFDerivAt
        (x := x.2.1)
    have hgc : HasFDerivAt (fun y : Fin (k + (n + 1)) → ℝ ↦
        profileFunction C (y (axisDir k n), s.1))
        (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (axisDir k n))
        x.2.1 := hgd.comp_hasFDerivAt (f := fun y : Fin (k + (n + 1)) → ℝ ↦ y (axisDir k n)) x.2.1
      (hP (axisDir k n))
    have hR : HasFDerivAt (fun y : Fin (k + (n + 1)) → ℝ ↦ y (Fin.last (k + n)) -
        b * (y (axisDir k n) - spanInflection (profileFunction C) s.1) +
          a * profileFunction C (y (axisDir k n), s.1)) _ x.2.1 :=
      (((hP (Fin.last (k + n))).sub (((hP (axisDir k n)).sub_const _).const_mul b)).add
        (hgc.const_mul a))
    have e : (fun y ↦ (1 + a) * G y (Fin.last (k + n))) = fun y : Fin (k + (n + 1)) → ℝ ↦
        y (Fin.last (k + n)) - b * (y (axisDir k n) - spanInflection (profileFunction C) s.1) +
          a * profileFunction C (y (axisDir k n), s.1) := funext fun y ↦ by
      refine (IsTiltRoom.pullback_tiltAmbient_last _ _ hT (x.1, y, s)).trans ?_
      simp only [tiltRise, b]
      ring
    have h' := ((hd (Fin.last (k + n))).const_mul (1 + a))
    rw [e] at h'
    have := DFunLike.congr_fun (h'.unique hR) v.2
    simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, huv, hzero v hv, hax] at this
    linear_combination this
  have ha : 0 < 1 + a :=
    add_pos_of_pos_of_nonneg one_pos (hroom.tiltFactor_nonneg T (s.1, 1))
  have hfold : IsFoldTangent σ.M ((starTilt C hC hn hT).pullback x) := fun u hu u' hu' ↦ by
    refine mul_left_cancel₀ ha.ne' ?_
    linear_combination u.2 (axisDir k n) * key u' hu' - u'.2 (axisDir k n) * key u hu
  obtain ⟨hX, hv⟩ := hfoldpt x hbox hy hfold
  obtain ⟨u, hu, hu₀, hu₁⟩ := hs _ hy hfold
  rw [pullback_starTilt_of_ne C hC hn hT x (axisDir_ne_last hn)] at hu₁
  change u.2 (Fin.last (k + n)) = g' at hu₁
  have := key u hu
  rw [hu₀, hu₁, mul_one] at this
  have hrise := hst.rise s X (Ioo_subset_Icc_self hX) j (by
    rw [← hv]
    exact ⟨(foldIntervals_one C hC hn 1 j s).1.ge.trans h₁,
      h₂.trans (foldIntervals_one C hC hn 1 j s).2.le⟩)
  simp only [tiltedProfile] at hrise
  rw [hroom.deriv_spanTilted] at hrise
  simp only [profileFunction, simplexPoint_val] at hrise
  simp only [b] at this
  rw [hg'] at this
  linarith

end TangleGeneral.Higher

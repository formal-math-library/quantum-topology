/-
The lift of the last push to the spheres from which the torus is glued.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Push

/-!
# The lift of the push

The last push of the torus carries the line `x = 1/2` to the line `x = 0`, so it lifts to a
homeomorphism from the torus cut along the first line to the torus cut along the second.  On the
sphere with two ends it moves the points between the ends along the rays and fixes the ends.

## Main definitions

* `StatementNotions.HoledTorus.lift`: the homeomorphism.

## Main results

* `StatementNotions.HoledTorus.isDiscHomeo_lift`
* `StatementNotions.HoledTorus.exists_push`: all data of the push.
-/

open Set
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FurtherTheory.SMoveTorus

noncomputable section

namespace StatementNotions.HoledTorus

/-! ### The rows -/

/-- On the line `x = 1/2` the last push moves by a half. -/
theorem pushGap_one_of_half {q : Manifold.FlatTorus 2}
    (hq : q 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : pushGap 1 q = -(1 / 2) := by
  have h : -((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_neg]
    exact coe_eq_coe_of_sub_eq (-1) (by norm_num)
  rw [pushGap, hq, h, slide_half]
  ring

/-- The row of height `y`, from the left end to the right end. -/
def rowLift (y x : ℝ) : ℝ :=
  x + (pushGap 1 (torusPoint (⟨x, y⟩ - 1 / 2)) + 1 / 2)

theorem torusPoint_sub_half_eq (x y : ℝ) : torusPoint (⟨x, y⟩ - 1 / 2) =
    coordPoint ((x - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) := by
  rw [torusPoint_eq_coordPoint, Complex.sub_re, Complex.sub_im]
  norm_num

theorem strictMono_rowLift (y : ℝ) : StrictMono (rowLift y) := fun x x' h => by
  have := strictMono_add_pushGap (r := 1) ⟨zero_le_one, le_rfl⟩ (y : AddCircle (1 : ℝ))
    (sub_lt_sub_right h (1 / 2))
  simp only [rowLift, torusPoint_sub_half_eq]
  linarith

theorem rowLift_zero (y : ℝ) : rowLift y 0 = 0 := by
  rw [rowLift, torusPoint_sub_half_eq, pushGap_one_of_half
    (coe_eq_coe_of_sub_eq (-1) (by norm_num))]
  norm_num

theorem rowLift_one (y : ℝ) : rowLift y 1 = 1 := by
  rw [rowLift, torusPoint_sub_half_eq, pushGap_one_of_half
    (coe_eq_coe_of_sub_eq 0 (by norm_num))]
  norm_num

theorem rowLift_mem {x y : ℝ} : rowLift y x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  have h := strictMono_rowLift y
  rw [← rowLift_zero y, ← rowLift_one y, mem_Icc, h.le_iff_le, h.le_iff_le, rowLift_zero,
    rowLift_one]
  rfl

theorem exists_rowLift_eq (y c : ℝ) : ∃ x, rowLift y x = c := by
  obtain ⟨x, hx⟩ := exists_row_eq (continuous_pushGap.comp (Continuous.prodMk_right (1 : ℝ)))
    (y : AddCircle (1 : ℝ)) (c - 1)
  refine ⟨x + 1 / 2, ?_⟩
  rw [rowLift, torusPoint_sub_half_eq, add_sub_cancel_right]
  simp only [Function.comp_apply] at hx
  linarith

theorem rowLift_add_int (y x : ℝ) (n : ℤ) : rowLift (y + n) x = rowLift y x := by
  rw [rowLift, rowLift, torusPoint_sub_half_eq, torusPoint_sub_half_eq,
    coe_eq_coe_of_sub_eq (a := y + n) (b := y) n (by ring)]

/-! ### The lift -/

/-- The lift between the ends. -/
def liftPoint (p : StereoSphere.S2) : StereoSphere.S2 :=
  StereoSphere.model
    ((expPoint ((pushGap 1 (stripMap p) + 1 / 2 : ℝ) : ℂ) * coordinate p : ℂ) : OnePoint ℂ)

theorem liftPoint_model (w : ℂ) : liftPoint (StereoSphere.model (w : OnePoint ℂ)) =
    StereoSphere.model ((expPoint ((pushGap 1 (stripMap (StereoSphere.model (w : OnePoint ℂ))) +
      1 / 2 : ℝ) : ℂ) * w : ℂ) : OnePoint ℂ) :=
  congrArg (fun v : ℂ => StereoSphere.model ((expPoint _ * v : ℂ) : OnePoint ℂ))
    (coordinate_model w)

/-- The lift to the sphere. -/
def liftMap (p : StereoSphere.S2) : StereoSphere.S2 :=
  open Classical in if p ∈ between then liftPoint p else p

theorem liftMap_expPoint {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1) :
    liftMap (StereoSphere.model (expPoint ζ : OnePoint ℂ)) =
      StereoSphere.model (expPoint ⟨rowLift ζ.im ζ.re, ζ.im⟩ : OnePoint ℂ) := by
  refine (if_pos (show _ ∈ between from ⟨ζ, rfl, hζ⟩)).trans ((liftPoint_model _).trans
    (congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ)) ?_))
  rw [stripMap_expPoint, expPoint, expPoint, expPoint, ← Complex.exp_add, ← mul_add]
  congr 2
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, Complex.ofReal_re, add_comm]
    rfl
  · simp

theorem liftMap_mem_between {p : StereoSphere.S2} : liftMap p ∈ between ↔ p ∈ between := by
  by_cases h : p ∈ between
  · refine iff_of_true ?_ h
    obtain ⟨ζ, rfl, hζ⟩ := h
    exact ⟨_, liftMap_expPoint hζ, rowLift_mem.2 hζ⟩
  · rw [liftMap, if_neg h]

theorem bijective_liftMap : Function.Bijective liftMap := by
  refine ⟨fun p q e => ?_, fun p => ?_⟩
  · by_cases hp : p ∈ between
    · have hq : q ∈ between := liftMap_mem_between.1 (e ▸ liftMap_mem_between.2 hp)
      obtain ⟨ζ, rfl, hζ⟩ := hp
      obtain ⟨ξ, rfl, hξ⟩ := hq
      rw [liftMap_expPoint hζ, liftMap_expPoint hξ] at e
      obtain ⟨n, hn⟩ := expPoint_eq_iff.1
        (OnePoint.coe_injective (StereoSphere.model.injective e))
      have h1 : ζ.im = ξ.im + n := by simpa using congrArg Complex.im hn
      have h0 : rowLift ζ.im ζ.re = rowLift ξ.im ξ.re := by simpa using congrArg Complex.re hn
      rw [h1, rowLift_add_int] at h0
      refine congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ))
        (expPoint_eq_iff.2 ⟨n, Complex.ext ?_ ?_⟩)
      · simpa using (strictMono_rowLift _).injective h0
      · simpa using h1
    · have hq : q ∉ between := fun hq => hp (liftMap_mem_between.1 (e ▸ liftMap_mem_between.2 hq))
      rwa [liftMap, liftMap, if_neg hp, if_neg hq] at e
  · by_cases hp : p ∈ between
    · obtain ⟨ξ, rfl, hξ⟩ := hp
      obtain ⟨x, hx⟩ := exists_rowLift_eq ξ.im ξ.re
      refine ⟨StereoSphere.model (expPoint ⟨x, ξ.im⟩ : OnePoint ℂ),
        (liftMap_expPoint (ζ := ⟨x, ξ.im⟩) (rowLift_mem.1 (hx ▸ hξ))).trans ?_⟩
      show StereoSphere.model (expPoint ⟨rowLift ξ.im x, ξ.im⟩ : OnePoint ℂ) = _
      rw [hx]
    · exact ⟨p, if_neg hp⟩

/-- The ends stay. -/
theorem liftMap_of_mem_ends {κ : Type} (H : Holes 1 κ) {p : StereoSphere.S2} (hp : p ∈ ends H) :
    liftMap p = p := by
  by_cases h : p ∈ between
  · have h0 := pushGap_one_of_half (stripMap_zero_of_mem H h hp)
    obtain ⟨ζ, rfl, hζ⟩ := h
    refine (if_pos (show _ ∈ between from ⟨ζ, rfl, hζ⟩)).trans ((liftPoint_model _).trans
      (congrArg (fun w : ℂ => StereoSphere.model (w : OnePoint ℂ)) ?_))
    rw [h0, neg_add_cancel, Complex.ofReal_zero, expPoint, mul_zero, Complex.exp_zero, one_mul]
  · exact if_neg h

theorem continuousAt_liftPoint {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt liftPoint (StereoSphere.model (w : OnePoint ℂ)) := by
  have hc : Continuous fun v : ℂ => StereoSphere.model (v : OnePoint ℂ) :=
    StereoSphere.model.continuous.comp OnePoint.continuous_coe
  have hd : Continuous fun q : Manifold.FlatTorus 2 =>
      expPoint ((pushGap 1 q + 1 / 2 : ℝ) : ℂ) :=
    continuous_expPoint.comp (Complex.continuous_ofReal.comp
      ((continuous_pushGap.comp (Continuous.prodMk_right (1 : ℝ))).add continuous_const))
  have hs : ContinuousAt (fun v : ℂ => stripMap (StereoSphere.model (v : OnePoint ℂ))) w :=
    ContinuousAt.comp (g := stripMap) (continuousAt_stripMap hw) hc.continuousAt
  have hg := (ContinuousAt.comp (g := fun q : Manifold.FlatTorus 2 =>
    expPoint ((pushGap 1 q + 1 / 2 : ℝ) : ℂ)) hd.continuousAt hs).mul continuousAt_id
  refine ((StereoSphere.model.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).continuousAt_iff
    (g := liftPoint) (x := w)).1 ?_
  exact (ContinuousAt.comp (g := fun v : ℂ => StereoSphere.model (v : OnePoint ℂ))
    hc.continuousAt hg).congr (Filter.Eventually.of_forall fun v => (liftPoint_model v).symm)

theorem continuous_liftMap : Continuous liftMap := by
  have h1 : ContinuousOn liftMap between := by
    refine ContinuousOn.congr (f := liftPoint) (fun p hp => ?_) fun p hp => if_pos hp
    obtain ⟨ζ, rfl, -⟩ := hp
    exact (continuousAt_liftPoint (Complex.exp_ne_zero _)).continuousWithinAt
  have h2 : ContinuousOn liftMap (ends (holes 1)) :=
    continuousOn_id.congr fun p hp => liftMap_of_mem_ends _ hp
  have h := h1.union_of_isClosed h2 isClosed_between (isClosed_ends (holes 1))
  rwa [between_union_ends, continuousOn_univ] at h

/-- **The lift of the last push**, from the torus cut along one line to that cut along the
other. -/
def lift : StereoSphere.S2 ≃ₜ StereoSphere.S2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_liftMap)
    continuous_liftMap

/-- Between the ends the lift moves along the rays as the push does along the rows. -/
theorem lift_expPoint {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1) :
    lift (StereoSphere.model (expPoint ζ : OnePoint ℂ)) = StereoSphere.model
      (expPoint (ζ + (pushGap 1 (torusPoint (ζ - 1 / 2)) + 1 / 2 : ℝ)) : OnePoint ℂ) := by
  refine (liftMap_expPoint hζ).trans (congrArg (fun ξ : ℂ =>
    StereoSphere.model (expPoint ξ : OnePoint ℂ)) (Complex.ext ?_ ?_))
  · rw [Complex.add_re, Complex.ofReal_re]
    rfl
  · simp

variable (u : Circle)

/-- **The lift respects the discs** of the two spheres from which the torus is glued. -/
theorem isDiscHomeo_lift : IsDiscHomeo (S := annulus (holes u)) (T := annulus (swappedHoles u))
    (_root_.Equiv.sumCongr (_root_.Equiv.refl Bool) (_root_.Equiv.sumComm Unit Unit)) lift := by
  have : ConnectedSpace (annulus (holes u)).surface.carrier :=
    StereoSphere.model.surjective.connectedSpace StereoSphere.model.continuous
  refine isDiscHomeo_of_disc (.inl false) fun k z hz => ?_
  rcases k with (_ | _) | i
  · exact liftMap_of_mem_ends (holes u) (Or.inl (mem_image_of_mem _ hz))
  · exact liftMap_of_mem_ends (holes u) (Or.inr (mem_image_of_mem _ hz))
  · have hm := (holes u).mem_strip i z hz
    have hd := pushGap_torusDisc u 1 i hz
    refine (lift_expPoint (Ioo_subset_Icc_self hm)).trans
      (congrArg (fun ξ : ℂ => StereoSphere.model (expPoint ξ : OnePoint ℂ)) ?_)
    rw [show pushGap 1 (torusPoint ((holes u).disc i z - 1 / 2)) = _ from hd]
    rcases i with i | i
    · show (leftHole u).disc i z + ((0 + 1 / 2 : ℝ) : ℂ) =
        (leftHole u).disc i z + ((1 / 2 : ℝ) : ℂ)
      rw [zero_add]
    · show (rightHole u).disc i z + ((1 / 2 : ℝ) : ℂ) + ((-1 + 1 / 2 : ℝ) : ℂ) =
        (rightHole u).disc i z
      push_cast
      ring

/-- **The push of a hole round the torus.**  The quotient of the twists about the seams, turned by
a quarter, is isotopic to a homeomorphism which lifts from the torus cut along the first seam to
the torus cut along the second. -/
theorem exists_push : ∃ (T T' : ParametrizedSurface) (X : TwoSeams T) (X' : TwoSeams T')
    (σ : T'.index ≃ T.index) (K : T'.surface.carrier ≃ₜ T.surface.carrier)
    (s t : T.surface.carrier ≃ₜ T.surface.carrier) (ρ : X.first.index ≃ X.second.index)
    (g : X.first.surface.carrier ≃ₜ X.second.surface.carrier)
    (a b : DiscHomeo (_root_.Equiv.refl T.index)),
    IsDiscHomeo σ K ∧ σ X'.leftHole = X.leftHole ∧ σ X'.rightHole = X.rightHole ∧
    T.IsTwistAlong (K '' X'.firstSeam) s ∧ T.IsTwistAlong (K '' X'.secondSeam) t ∧
    t.trans a.1 = s ∧ Isotopic a b ∧
    IsDiscHomeo ρ g ∧ ρ X.leftStart = X.rightStart ∧ ρ X.rightEnd = X.leftEnd ∧
    (∀ j, ρ (X.glueFirst.keep j) = X.glueSecond.keep j) ∧
    ∀ x ∈ X.first.body, b.1 (X.glueFirst.toFun x) = X.glueSecond.toFun (g x) := by
  refine ⟨torus (holes quarter), torus (holes 1), twoSeams quarter, twoSeams 1,
    _root_.Equiv.refl _, quarterTurn, upperTwist, lowerTwist,
    _root_.Equiv.sumCongr (_root_.Equiv.refl Bool) (_root_.Equiv.sumComm Unit Unit), lift,
    ⟨push 0, isDiscHomeo_push quarter 0⟩, ⟨push 1, isDiscHomeo_push quarter 1⟩,
    isDiscHomeo_quarterTurn, rfl, rfl, ?_, ?_, lowerTwist_trans_push, isotopic_push quarter,
    isDiscHomeo_lift quarter, rfl, rfl, fun j => ?_, fun x hx => ?_⟩
  · rw [firstSeam_twoSeams]
    exact (image_quarterTurn _).symm ▸ isTwistAlong_upperTwist quarter
  · rw [secondSeam_twoSeams]
    exact (image_quarterTurn _).symm ▸ isTwistAlong_lowerTwist quarter
  · rw [keep_glueFirst, keep_glueSecond]
    rfl
  · obtain ⟨ζ, rfl, hζ, -⟩ := (mem_body_annulus_iff (holes quarter)).1 hx
    have hre : (ζ + (pushGap 1 (torusPoint (ζ - 1 / 2)) + 1 / 2 : ℝ) : ℂ).re ∈ Icc (0 : ℝ) 1 := by
      rw [Complex.add_re, Complex.ofReal_re]
      exact rowLift_mem.2 hζ
    refine (congrArg (push 1) (glueFirst_twoSeams quarter hζ)).trans ((push_torusPoint 1 _).trans
      (Eq.trans ?_ ((congrArg _ (lift_expPoint hζ)).trans (glueSecond_twoSeams quarter hre)).symm))
    rw [sub_add_eq_add_sub, torusPoint_sub_half, add_assoc, Complex.ofReal_add]
    rfl

end StatementNotions.HoledTorus

end

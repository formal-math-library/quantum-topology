import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopFamily
import Canon.Other.Proofs.Manifold.Surgery.FullTwist

/-!
# Moving loops on the unit cylinder

A graph off the wall of the unit cylinder does not see how a loop of increasing angle on the wall
is moved on it: only the number of turns of its framing counts.

## Main definitions

* `Canon.CylinderProfile.interp`

## Main results

* `Canon.CylinderProfile.withLoops_isIsotopic`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.CylinderProfile

open Skein.Encircled (side side_mul_self)
open Skein.RibbonExamples (Space framedPoint)

/-- The loop a share `w` of the way from `P` to `Q`, the shares eased by `smoothTransition`. -/
def interp (P Q : CylinderProfile) (hP : ∀ t, 0 < deriv P.angle t) (hdeg : P.degree = Q.degree)
    (w : ℝ) : CylinderProfile where
  angle t := (1 - smoothTransition w) * P.angle t + smoothTransition w * Q.angle t
  height t := (1 - smoothTransition w) * P.height t + smoothTransition w * Q.height t
  turn t := (1 - smoothTransition w) * P.turn t + smoothTransition w * Q.turn t
  degree := Q.degree
  smooth_angle := (contDiff_const.mul P.smooth_angle).add (contDiff_const.mul Q.smooth_angle)
  smooth_height := (contDiff_const.mul P.smooth_height).add (contDiff_const.mul Q.smooth_height)
  smooth_turn := (contDiff_const.mul P.smooth_turn).add (contDiff_const.mul Q.smooth_turn)
  angle_add_one t := by simp only [P.angle_add_one, Q.angle_add_one]; ring
  height_periodic t := by simp only [P.height_periodic t, Q.height_periodic t]
  turn_add_one t := by simp only [P.turn_add_one, Q.turn_add_one, hdeg]; ring
  deriv_angle_nonneg t := by
    rw [deriv_fun_add, deriv_const_mul, deriv_const_mul]
    · have := (hP t).le
      have := Q.deriv_angle_nonneg t
      have := smoothTransition.nonneg w
      have := sub_nonneg.2 (smoothTransition.le_one w)
      positivity
    all_goals first
      | exact (Q.smooth_angle.differentiable (by simp) t)
      | exact (P.smooth_angle.differentiable (by simp) t)
      | exact (P.smooth_angle.differentiable (by simp) t).const_mul _
      | exact (Q.smooth_angle.differentiable (by simp) t).const_mul _
  regular t := by
    have hPa := P.smooth_angle.differentiable (by simp) t
    have hQa := Q.smooth_angle.differentiable (by simp) t
    rcases (smoothTransition.le_one w).lt_or_eq with h | h
    · refine .inl ?_
      rw [deriv_fun_add (hPa.const_mul _) (hQa.const_mul _), deriv_const_mul _ hPa,
        deriv_const_mul _ hQa]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hP t))
        (mul_nonneg (smoothTransition.nonneg w) (Q.deriv_angle_nonneg t))
    · simpa [h] using Q.regular t
  injective s t hz hc hs := by
    rcases (smoothTransition.le_one w).lt_or_eq with h | h
    · refine exists_int_of_strictMono (a := fun t =>
        (1 - smoothTransition w) * P.angle t + smoothTransition w * Q.angle t) ?_
        (fun t => by simp only [P.angle_add_one, Q.angle_add_one]; ring) hc hs
      exact ((strictMono_of_deriv_pos hP).const_mul (sub_pos.2 h)).add_monotone
        ((monotone_of_deriv_nonneg (Q.smooth_angle.differentiable (by simp))
          Q.deriv_angle_nonneg).const_mul (smoothTransition.nonneg w))
    · simp only [h, sub_self, zero_mul, zero_add, one_mul] at hz hc hs
      exact Q.injective s t hz hc hs

/-- The framing depends on the three functions of the profile alone. -/
lemma field_congr (o : Bool) {A B : CylinderProfile} (ha : A.angle = B.angle)
    (hz : A.height = B.height) (ht : A.turn = B.turn) : A.field o = B.field o := by
  funext t
  simp only [field, normal, speed, ha, hz, ht]

variable {r : ℕ} [r.AtLeastTwo]

/-- **Loops on the wall.** A loop of increasing angle moves to every loop of the same degree, off
a graph that avoids the wall. -/
theorem withLoops_isIsotopic (o : Bool) (G : SpaceRibbonGraph r)
    (hG : Disjoint G.1.image twistWall) (P Q : CylinderProfile) (hP : ∀ t, 0 < deriv P.angle t)
    (hdeg : P.degree = Q.degree) (hPh : ∀ t, |P.height t| ≤ 1) (hQh : ∀ t, |Q.height t| ≤ 1)
    (U : UnrolledWeightModule r) (hd : Disjoint (P.toLink o).toFramedLink.image G.1.image)
    (hd' : Disjoint (Q.toLink o).toFramedLink.image G.1.image) :
    (G.withLoops (P.toLink o).toFramedLink (fun _ => U) hd).IsIsotopic
      (G.withLoops (Q.toLink o).toFramedLink (fun _ => U) hd') := by
  set R := interp P Q hP hdeg
  refine G.withLoops_isIsotopic_of_family (L := (P.toLink o).toFramedLink)
    (L' := (Q.toLink o).toFramedLink)
    (fun _ p => framedPoint ((R p.1).curve o p.2) ((R p.1).field o p.2)) (Equiv.refl _)
    (fun _ => ?_) (fun s => ((R s).toLink o).toFramedLink.isFramedLinkBand) (fun i t => ?_)
    (fun i t => ?_) (fun s i t => ?_) _ hd hd'
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hlin : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - smoothTransition p.1) * f p.2 + smoothTransition p.1 * g p.2 := fun f g hf hg =>
      ((contDiff_const.sub hw).mul (hf.comp contDiff_snd)).add (hw.mul (hg.comp contDiff_snd))
    have hd1 : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ p : ℝ × ℝ,
        deriv (fun t => (1 - smoothTransition p.1) * f t + smoothTransition p.1 * g t) p.2 =
          (1 - smoothTransition p.1) * deriv f p.2 + smoothTransition p.1 * deriv g p.2 :=
      fun f g hf hg p => by
        rw [deriv_fun_add ((hf.differentiable (by simp) _).const_mul _)
          ((hg.differentiable (by simp) _).const_mul _),
          deriv_const_mul _ (hf.differentiable (by simp) _),
          deriv_const_mul _ (hg.differentiable (by simp) _)]
    have ha := hlin _ _ P.smooth_angle Q.smooth_angle
    have hz := hlin _ _ P.smooth_height Q.smooth_height
    have ht := hlin _ _ P.smooth_turn Q.smooth_turn
    have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (R p.1).angle p.2 := by
      simpa only [R, interp, hd1 _ _ P.smooth_angle Q.smooth_angle] using
        hlin _ _ (contDiff_infty_iff_deriv.mp P.smooth_angle).2
          (contDiff_infty_iff_deriv.mp Q.smooth_angle).2
    have hz' : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (R p.1).height p.2 := by
      simpa only [R, interp, hd1 _ _ P.smooth_height Q.smooth_height] using
        hlin _ _ (contDiff_infty_iff_deriv.mp P.smooth_height).2
          (contDiff_infty_iff_deriv.mp Q.smooth_height).2
    have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((R p.1).speed p.2)⁻¹ :=
      (((ha'.pow 2).add (hz'.pow 2)).sqrt fun p =>
        (Real.sqrt_pos.1 ((R p.1).speed_pos p.2)).ne').inv fun p => ((R p.1).speed_pos p.2).ne'
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).angle p.2 := ha
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).height p.2 := hz
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).turn p.2 := ht
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).curve o p.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [curve, point] <;> fun_prop
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R p.1).field o p.2 :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp [field, normal, radial] <;> fun_prop
    have h := hc.contMDiff.prodMk hf.contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  · have e1 : (R 0).angle = P.angle := funext fun t => by simp [R, interp]
    have e2 : (R 0).height = P.height := funext fun t => by simp [R, interp]
    have e3 : (R 0).turn = P.turn := funext fun t => by simp [R, interp]
    show framedPoint _ _ = framedPoint (P.curve o t) (P.field o t)
    simp only [field_congr o e1 e2 e3, curve, e1, e2]
  · have e1 : (R 1).angle = Q.angle := funext fun t => by simp [R, interp]
    have e2 : (R 1).height = Q.height := funext fun t => by simp [R, interp]
    have e3 : (R 1).turn = Q.turn := funext fun t => by simp [R, interp]
    show framedPoint _ _ = framedPoint (Q.curve o t) (Q.field o t)
    simp only [field_congr o e1 e2 e3, curve, e1, e2]
  · refine fun hm => disjoint_left.1 hG hm ⟨?_, ?_⟩
    · show ((R s).curve o t) 0 ^ 2 + ((R s).curve o t) 1 ^ 2 = 1
      simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin ((R s).angle t) ^ 2 * side_mul_self o +
        cos_sq_add_sin_sq ((R s).angle t)
    · show |((R s).curve o t) 2| ≤ 1
      have h0 := smoothTransition.nonneg s
      have h1 := sub_nonneg.2 (smoothTransition.le_one s)
      simp [curve, point, R, interp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
      nlinarith [hPh t, hQh t]

end Canon.CylinderProfile

end

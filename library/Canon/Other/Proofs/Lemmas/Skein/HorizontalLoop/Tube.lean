import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile
import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# The tube round a horizontal loop

The open solid torus is carried round a shape of horizontal loop: the core goes to the loop of half
the size, the first transverse coordinate changes the size between an eighth and seven eighths and
the second one the height. A meridian circle of the core goes to an upright oval which meets the
plane of the loop on the axis of the first coordinate.

## Main results

* `Canon.Skein.LoopShape.isOrientationPreserving_tube`
* `Canon.Skein.LoopShape.exists_of_mem_range_tube`
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff Real

namespace Canon.Skein.LoopShape

/-- The relative size of the loops in a tube, by the first transverse coordinate. -/
def tubeSize (u : ℝ) : ℝ := 1 / 2 + Torus.squash u / 8

lemma contDiff_tubeSize : ContDiff ℝ ∞ tubeSize :=
  contDiff_const.add (Torus.contDiff_squash.div_const 8)

lemma tubeSize_mem (u : ℝ) : tubeSize u ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (Torus.squash_abs_lt u)
  constructor <;> simp only [tubeSize] <;> linarith

lemma tubeSize_pos (u : ℝ) : 0 < tubeSize u := lt_trans (by norm_num) (tubeSize_mem u).1

lemma deriv_tubeSize (u : ℝ) : deriv tubeSize u = deriv Torus.squash u / 8 :=
  (((Torus.contDiff_squash.differentiable (by simp) u).hasDerivAt.div_const 8).const_add _).deriv

lemma deriv_tubeSize_pos (u : ℝ) : 0 < deriv tubeSize u := by
  rw [deriv_tubeSize]
  exact div_pos (Torus.deriv_squash_pos u) (by norm_num)

lemma strictMono_tubeSize : StrictMono tubeSize := strictMono_of_deriv_pos deriv_tubeSize_pos

variable (S : LoopShape) (ε : ℝ)

/-- The solid torus carried round the loop of a shape. -/
def tube (x : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[S.fst (-(tubeSize x.2.re * (x.1 : ℂ).re)), S.snd (tubeSize x.2.re * (x.1 : ℂ).im),
    S.height + ε / 4 * Torus.squash x.2.im]

/-- The tube in the angle and the transverse coordinate. -/
def tubeLift (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[S.fst (-(tubeSize x.2.re * Real.cos x.1)), S.snd (tubeSize x.2.re * Real.sin x.1),
    S.height + ε / 4 * Torus.squash x.2.im]

lemma tube_cover (x : ℝ × ℂ) : S.tube ε (SolidTorus.cover x) = S.tubeLift ε x := by
  simp [tube, tubeLift, SolidTorus.cover, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

lemma contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S.tube ε) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContDiff ℝ ∞ fun p : ℂ × ℂ => (!₂[S.fst (-(tubeSize p.2.re * p.1.re)),
      S.snd (tubeSize p.2.re * p.1.im), S.height + ε / 4 * Torus.squash p.2.im] :
        EuclideanSpace ℝ (Fin 3)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re :=
      Complex.reCLM.contDiff.comp _root_.contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im :=
      Complex.imCLM.contDiff.comp _root_.contDiff_fst
    have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re :=
      Complex.reCLM.contDiff.comp _root_.contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im :=
      Complex.imCLM.contDiff.comp _root_.contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact S.contDiff_fst.comp (((contDiff_tubeSize.comp h3).mul h1).neg)
    · exact S.contDiff_snd.comp ((contDiff_tubeSize.comp h3).mul h2)
    · exact contDiff_const.add (contDiff_const.mul (Torus.contDiff_squash.comp h4))
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun x : Circle × ℂ => (x.1 : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun x : Circle × ℂ => x.2 := contMDiff_snd
  have h' := h.contMDiff.comp (h1.prodMk_space h2)
  exact h'.congr fun x => by simp only [tube, comp_apply]

variable {ε}

lemma tube_injective (hε : 0 < ε) : Injective (S.tube ε) := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ e
  have e0 := S.strictMono_fst.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e :
    S.fst _ = S.fst _)
  have e1 := S.strictMono_snd.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e :
    S.snd _ = S.snd _)
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  simp [tube] at e0 e1 e2
  have key : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have hr : tubeSize w.re = tubeSize w'.re :=
    (mul_self_inj (tubeSize_pos _).le (tubeSize_pos _).le).1 <| by
      linear_combination (tubeSize w.re * (u : ℂ).re + tubeSize w'.re * (u' : ℂ).re) * e0 +
        (tubeSize w.re * (u : ℂ).im + tubeSize w'.re * (u' : ℂ).im) * e1 -
        tubeSize w.re ^ 2 * key u + tubeSize w'.re ^ 2 * key u'
  rw [← hr] at e0 e1
  refine Prod.ext (Circle.ext (Complex.ext ?_ ?_))
    (Complex.ext (strictMono_tubeSize.injective hr) (Torus.squash_injective ?_))
  · exact mul_left_cancel₀ (tubeSize_pos _).ne' e0
  · exact mul_left_cancel₀ (tubeSize_pos _).ne' e1
  · exact e2.resolve_right hε.ne'

/-- The points of the tube are near the plane of the loop, on the loops of sizes between an eighth
and seven eighths. -/
lemma exists_of_mem_range_tube (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ range (S.tube ε)) :
    |p 2 - S.height| < ε ∧ ∃ ρ ∈ Ioo (1 / 8 : ℝ) (7 / 8), ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      p 0 = S.fst (ρ * a) ∧ p 1 = S.snd (ρ * b) := by
  obtain ⟨⟨u, w⟩, rfl⟩ := hp
  refine ⟨?_, _, tubeSize_mem w.re, -(u : ℂ).re, (u : ℂ).im, ?_, by simp [tube], by simp [tube]⟩
  · have := Torus.squash_abs_lt w.im
    simp [tube, abs_mul, abs_of_pos (by linarith : 0 < ε / 4)]
    nlinarith
  · rw [neg_sq, sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

variable (ε) in
/-- The velocities of the tube. -/
lemma fderiv_tubeLift (x v : ℝ × ℂ) :
    fderiv ℝ (S.tubeLift ε) x v =
      !₂[deriv S.fst (-(tubeSize x.2.re * Real.cos x.1)) *
          (tubeSize x.2.re * (Real.sin x.1 * v.1) - deriv tubeSize x.2.re * v.2.re * Real.cos x.1),
        deriv S.snd (tubeSize x.2.re * Real.sin x.1) *
          (tubeSize x.2.re * (Real.cos x.1 * v.1) + deriv tubeSize x.2.re * v.2.re * Real.sin x.1),
        ε / 4 * (deriv Torus.squash x.2.im * v.2.im)] := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hs : ContDiff ℝ ∞ (S.tubeLift ε) := by
    refine contDiff_euclidean.2 fun i => ?_
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re :=
      Complex.reCLM.contDiff.comp _root_.contDiff_snd
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im :=
      Complex.imCLM.contDiff.comp _root_.contDiff_snd
    have := S.contDiff_fst
    have := S.contDiff_snd
    have := Torus.contDiff_squash
    have := contDiff_tubeSize
    fin_cases i <;> simp [tubeLift] <;> fun_prop
  refine ((hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)).unique ?_
  have ha : HasDerivAt (fun t : ℝ => x.1 + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have hb : HasDerivAt (fun t : ℝ => x.2.re + t * v.2.re) v.2.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add x.2.re
  have hc : HasDerivAt (fun t : ℝ => x.2.im + t * v.2.im) v.2.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add x.2.im
  have hr : HasDerivAt (fun t : ℝ => tubeSize (x.2.re + t * v.2.re))
      (deriv tubeSize x.2.re * v.2.re) 0 :=
    (contDiff_tubeSize.differentiable (by simp) x.2.re).hasDerivAt.comp_of_eq 0 hb (by simp)
  have h0 := (S.contDiff_fst.differentiable (by simp)
    (-(tubeSize x.2.re * Real.cos x.1))).hasDerivAt.comp_of_eq 0 (hr.mul ha.cos).neg (by simp)
  have h1 := (S.contDiff_snd.differentiable (by simp)
    (tubeSize x.2.re * Real.sin x.1)).hasDerivAt.comp_of_eq 0 (hr.mul ha.sin) (by simp)
  have h2 := (((Torus.contDiff_squash.differentiable (by simp) x.2.im).hasDerivAt.comp_of_eq 0 hc
    (by simp)).const_mul (ε / 4)).const_add S.height
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
  suffices h : HasDerivAt (fun t : ℝ => S.tubeLift ε (x + t • v) i)
      ((!₂[deriv S.fst (-(tubeSize x.2.re * Real.cos x.1)) *
          (tubeSize x.2.re * (Real.sin x.1 * v.1) - deriv tubeSize x.2.re * v.2.re * Real.cos x.1),
        deriv S.snd (tubeSize x.2.re * Real.sin x.1) *
          (tubeSize x.2.re * (Real.cos x.1 * v.1) + deriv tubeSize x.2.re * v.2.re * Real.sin x.1),
        ε / 4 * (deriv Torus.squash x.2.im * v.2.im)] : EuclideanSpace ℝ (Fin 3)) i) 0 from
    h.hasFDerivAt.congr_fderiv (by ext; simp)
  fin_cases i
  · refine (h0.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp [-mul_eq_mul_left_iff]; ring
    · simp [tubeLift]
  · refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp [-mul_eq_mul_left_iff]; ring
    · simp [tubeLift]
  · refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp
    · simp [tubeLift]

/-- The tube preserves the orientations. -/
theorem isOrientationPreserving_tube (hε : 0 < ε) :
    IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) (S.tube ε) := by
  intro y
  obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover y
  refine PreservesOrientationAt.of_comp_right (f := SolidTorus.cover) (x := x)
    (o := SolidTorus.coverManifoldOrientation)
    (SolidTorus.preserves_orientation_cover x) ?_ ((S.contMDiff_tube ε).mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  rw [show S.tube ε ∘ SolidTorus.cover = S.tubeLift ε from funext (S.tube_cover ε)]
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S.tubeLift ε) x).toLinearMap
    SolidTorus.coverOrientation (euclideanOrientation 3)
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (ℝ × ℂ) := by
    rw [SolidTorus.finrank_cover, finrank_euclideanSpace_fin]
  rw [differential, mfderiv_eq_fderiv, SolidTorus.coverOrientation, euclideanOrientation,
    Basis.orientation, Basis.orientation,
    preservesOrientation_rayOfNeZero_iff _ _ h3
      (SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm)),
    Basis.det_self, one_mul, Basis.det_reindex, Basis.det_apply]
  refine lt_of_lt_of_eq (show (0 : ℝ) < deriv S.fst (-(tubeSize x.2.re * Real.cos x.1)) *
      deriv S.snd (tubeSize x.2.re * Real.sin x.1) * (ε / 4 * deriv Torus.squash x.2.im) *
      (tubeSize x.2.re * deriv tubeSize x.2.re) from
    mul_pos (mul_pos (mul_pos (S.deriv_fst_pos _) (S.deriv_snd_pos _))
      (mul_pos (by linarith) (Torus.deriv_squash_pos _)))
      (mul_pos (tubeSize_pos _) (deriv_tubeSize_pos _))) ?_
  rw [Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, frameMap, fderiv_tubeLift, SolidTorus.coverBasis]
  linear_combination -(deriv S.fst (-(tubeSize x.2.re * Real.cos x.1)) *
      deriv S.snd (tubeSize x.2.re * Real.sin x.1) * (ε / 4 * deriv Torus.squash x.2.im) *
      (tubeSize x.2.re * deriv tubeSize x.2.re)) * Real.sin_sq_add_cos_sq x.1

end Canon.Skein.LoopShape

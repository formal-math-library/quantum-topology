import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The thickened torus in space

The thickened torus is embedded in space, preserving orientations, as the tubular shell round the
circle of radius two: the height is the distance from the circle, the longitude runs along the
circle and the meridian round it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Module Set

namespace Canon.Skein.Torus

/-- The shell map in terms of two complex numbers and a radius. -/
def shellMap (p : ℂ × ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + p.2.2 * p.2.1.re) * p.1.re, (2 + p.2.2 * p.2.1.re) * p.1.im, p.2.2 * p.2.1.im]

/-- The thickened torus placed in space round the circle of radius two. -/
def spaceEmbedding (p : Torus × openUnitInterval) : EuclideanSpace ℝ (Fin 3) :=
  shellMap ((p.1.1 : ℂ), (p.1.2 : ℂ), (p.2 : ℝ))

/-- The embedding in angle coordinates and a radius. -/
def angleShell (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + p.2 * cos p.1.2) * cos p.1.1, (2 + p.2 * cos p.1.2) * sin p.1.1, p.2 * sin p.1.2]

lemma spaceEmbedding_angleCover (p : (ℝ × ℝ) × openUnitInterval) :
    spaceEmbedding (angleCover p) = angleShell (p.1, (p.2 : ℝ)) := by
  simp [spaceEmbedding, shellMap, angleShell, angleCover, angleMap, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma contDiff_shellMap : ContDiff ℝ ∞ shellMap := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℝ => p.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℝ => p.2.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h5 : ContDiff ℝ ∞ fun p : ℂ × ℂ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [shellMap] <;> fun_prop

lemma contDiff_angleShell : ContDiff ℝ ∞ angleShell := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [angleShell] <;> fun_prop

lemma contMDiff_spaceEmbedding :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ spaceEmbedding := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun z : Torus => (z.2 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_snd
  exact contDiff_shellMap.contMDiff.comp ((h1.comp contMDiff_fst).prodMk_space
    ((h2.comp contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)))

lemma spaceEmbedding_injective : Function.Injective spaceEmbedding := by
  rintro ⟨⟨a, b⟩, h, hh⟩ ⟨⟨a', b'⟩, h', hh'⟩ e
  have key : ∀ (z : Circle), (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have e0 : (2 + h * (b : ℂ).re) * (a : ℂ).re = (2 + h' * (b' : ℂ).re) * (a' : ℂ).re := by
    simpa [spaceEmbedding, shellMap] using congrArg (fun v => v 0) e
  have e1 : (2 + h * (b : ℂ).re) * (a : ℂ).im = (2 + h' * (b' : ℂ).re) * (a' : ℂ).im := by
    simpa [spaceEmbedding, shellMap] using congrArg (fun v => v 1) e
  have e2 : h * (b : ℂ).im = h' * (b' : ℂ).im := by
    simpa [spaceEmbedding, shellMap] using congrArg (fun v => v 2) e
  have hpos : ∀ (z : Circle) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → 0 < 2 + r * (z : ℂ).re := fun z r hr => by
    have : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
    nlinarith [hr.1, hr.2, abs_le.1 this]
  have hρ : 2 + h * (b : ℂ).re = 2 + h' * (b' : ℂ).re := by
    refine (mul_self_inj (hpos b h hh).le (hpos b' h' hh').le).1 ?_
    linear_combination ((2 + h * (b : ℂ).re) * (a : ℂ).re +
        (2 + h' * (b' : ℂ).re) * (a' : ℂ).re) * e0 +
      ((2 + h * (b : ℂ).re) * (a : ℂ).im + (2 + h' * (b' : ℂ).re) * (a' : ℂ).im) * e1 -
      (2 + h * (b : ℂ).re) ^ 2 * key a + (2 + h' * (b' : ℂ).re) ^ 2 * key a'
  obtain rfl : a = a' := by
    rw [← hρ] at e0 e1
    exact Circle.ext (Complex.ext (mul_left_cancel₀ (hpos b h hh).ne' e0)
      (mul_left_cancel₀ (hpos b h hh).ne' e1))
  have hh2 : h = h' := by
    refine (mul_self_inj hh.1.le hh'.1.le).1 ?_
    linear_combination (h * (b : ℂ).re + h' * (b' : ℂ).re) * hρ +
      (h * (b : ℂ).im + h' * (b' : ℂ).im) * e2 - h ^ 2 * key b + h' ^ 2 * key b'
  subst hh2
  obtain rfl : b = b' := Circle.ext (Complex.ext (mul_left_cancel₀ hh.1.ne' (by linarith))
    (mul_left_cancel₀ hh.1.ne' e2))
  rfl

/-! ### The velocities -/

lemma hasDerivAt_angleShell_line {p w : (ℝ × ℝ) × ℝ} :
    HasDerivAt (fun t : ℝ => angleShell (p + t • w))
      !₂[(w.2 * cos p.1.2 - p.2 * sin p.1.2 * w.1.2) * cos p.1.1 -
          (2 + p.2 * cos p.1.2) * sin p.1.1 * w.1.1,
        (w.2 * cos p.1.2 - p.2 * sin p.1.2 * w.1.2) * sin p.1.1 +
          (2 + p.2 * cos p.1.2) * cos p.1.1 * w.1.1,
        w.2 * sin p.1.2 + p.2 * cos p.1.2 * w.1.2] 0 := by
  have ha : HasDerivAt (fun t : ℝ => p.1.1 + t * w.1.1) w.1.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1.1).const_add p.1.1
  have hb : HasDerivAt (fun t : ℝ => p.1.2 + t * w.1.2) w.1.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1.2).const_add p.1.2
  have hc : HasDerivAt (fun t : ℝ => p.2 + t * w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add p.2
  have hR := (hc.mul hb.cos).const_add 2
  have key : ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3)},
      (∀ i, HasDerivAt (fun t => u t i) (d i) 0) → HasDerivAt u d 0 := fun h =>
    hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
      hasFDerivWithinAt_univ.2 ((h i).hasFDerivAt.congr_fderiv (by ext; simp))))
  refine key fun i => ?_
  fin_cases i
  · refine ((hR.mul ha.cos).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp; ring
    · simp [angleShell]
  · refine ((hR.mul ha.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp; ring
    · simp [angleShell]
  · refine ((hc.mul hb.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp; ring
    · simp [angleShell]

/-- The differential of the embedding in angle coordinates. -/
lemma fderiv_angleShell (p w : (ℝ × ℝ) × ℝ) :
    fderiv ℝ angleShell p w =
      !₂[(w.2 * cos p.1.2 - p.2 * sin p.1.2 * w.1.2) * cos p.1.1 -
          (2 + p.2 * cos p.1.2) * sin p.1.1 * w.1.1,
        (w.2 * cos p.1.2 - p.2 * sin p.1.2 * w.1.2) * sin p.1.1 +
          (2 + p.2 * cos p.1.2) * cos p.1.1 * w.1.1,
        w.2 * sin p.1.2 + p.2 * cos p.1.2 * w.1.2] := by
  have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h := (contDiff_angleShell.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  exact h.unique hasDerivAt_angleShell_line

/-! ### The orientation -/

/-- A linear map from angle coordinates and radius to space preserves the orientations if the
images of the three coordinate vectors have positive determinant. -/
lemma preservesOrientation_of_det (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : 0 < Matrix.det !![D ((1, 0), 0) 0, D ((0, 1), 0) 0, D ((0, 0), 1) 0;
      D ((1, 0), 0) 1, D ((0, 1), 0) 1, D ((0, 0), 1) 1;
      D ((1, 0), 0) 2, D ((0, 1), 0) 2, D ((0, 0), 1) 2]) :
    PreservesOrientation D (prodOrientation planeOrientation realOrientation)
      (euclideanOrientation 3) := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ ((ℝ × ℝ) × ℝ) := by simp
  let B₂ := (Basis.finTwoProd ℝ).reindex (finCongr h2.symm)
  let B₁ := (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b := (B₂.prod B₁).reindex (prodFrameEquiv (ℝ × ℝ) ℝ)
  have hb : (b : _ → (ℝ × ℝ) × ℝ) = prodFrame B₂ B₁ := by
    funext i
    obtain ⟨j, rfl⟩ := (prodFrameEquiv (ℝ × ℝ) ℝ).surjective i
    rcases j with j | j <;> simp [b, prodFrame]
  rw [planeOrientation, realOrientation, euclideanOrientation, Basis.orientation,
    Basis.orientation, Basis.orientation, prodOrientation_rayOfNeZero,
    preservesOrientation_rayOfNeZero_iff _ _ h3 b, hb, prodForm_apply, Basis.det_self,
    Basis.det_self, one_mul, one_mul, Basis.det_reindex, Basis.det_apply]
  have key : ∀ (k : Fin 3) (j : Fin (finrank ℝ (ℝ × ℝ)) ⊕ Fin (finrank ℝ ℝ)),
      (prodFrameEquiv (ℝ × ℝ) ℝ j : ℕ) = (k : ℕ) →
      (frameMap D h3 (prodFrame B₂ B₁) ∘ finCongr finrank_euclideanSpace_fin.symm) k =
        D (Sum.elim (fun i => (B₂ i, 0)) (fun l => (0, B₁ l)) j) := fun k j hj => by
    simp only [Function.comp_apply, frameMap, prodFrame]
    congr 2
    exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [hj]))
  have hv : frameMap D h3 (prodFrame B₂ B₁) ∘ finCongr finrank_euclideanSpace_fin.symm =
      ![D ((1, 0), 0), D ((0, 1), 0), D ((0, 0), 1)] := by
    funext k
    revert k
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [key 0 (.inl (Fin.cast h2.symm 0)) (by simp [prodFrameEquiv])]
      simp [B₂]
    · rw [show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl,
        key 1 (.inl (Fin.cast h2.symm 1)) (by simp [prodFrameEquiv])]
      simp [B₂]
    · rw [show Fin.succ (1 : Fin 2) = (2 : Fin 3) from rfl,
        key 2 (.inr (Fin.cast (finrank_self ℝ).symm 0)) (by simp [prodFrameEquiv, h2])]
      simp [B₁]
      rfl
  refine lt_of_lt_of_eq h (congrArg Matrix.det ?_)
  rw [show (⇑(finCongr finrank_euclideanSpace_fin.symm) : Fin 3 → _) = _ from rfl] at hv
  ext i k
  rw [Basis.toMatrix_apply]
  simp only [hv]
  fin_cases i <;> fin_cases k <;> simp

lemma differential_angleShell (p : (ℝ × ℝ) × ℝ) :
    differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) angleShell p = fderiv ℝ angleShell p := by
  rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

lemma contMDiff_angleShell : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ angleShell :=
  contDiff_angleShell.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

lemma preservesOrientationAt_angleShell (v : ℝ × ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) angleShell (v, r) := by
  show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) angleShell
    (v, r)).toLinearMap (prodOrientation planeOrientation realOrientation) (euclideanOrientation 3)
  rw [differential_angleShell]
  refine preservesOrientation_of_det _ (lt_of_lt_of_eq
    (show 0 < (2 + r * cos v.2) * r from
      mul_pos (by nlinarith [hr.1, hr.2, neg_one_le_cos v.2]) hr.1) ?_)
  simp only [ContinuousLinearMap.coe_coe, fderiv_angleShell, Matrix.det_fin_three]
  simp
  linear_combination -((2 + r * cos v.2) * r * (sin v.2 ^ 2 + cos v.2 ^ 2)) *
    sin_sq_add_cos_sq v.1 - (2 + r * cos v.2) * r * sin_sq_add_cos_sq v.2

/-- The embedding preserves the orientation of the thickened torus. -/
theorem isOrientationPreserving_spaceEmbedding :
    IsOrientationPreserving (thickeningOrientation orientation) (standardOrientation 3)
      spaceEmbedding := by
  rintro ⟨z, h⟩
  obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  refine PreservesOrientationAt.of_comp_right (f := angleCover) (x := (v, h))
    (o := thickeningOrientation planeManifoldOrientation)
    (isOrientationPreserving_angleCover (v, h)) ?_
    (contMDiff_spaceEmbedding.mdifferentiableAt (by simp))
    (contMDiff_angleCover.mdifferentiableAt (by simp))
  rw [show spaceEmbedding ∘ angleCover = angleShell ∘ Prod.map id Subtype.val from
    funext spaceEmbedding_angleCover]
  refine PreservesOrientationAt.comp (preservesOrientationAt_angleShell v h.2) ?_
    (contMDiff_angleShell.mdifferentiableAt (by simp))
    ((contMDiff_id.prodMap contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp))
  exact (isOrientationPreserving_id planeManifoldOrientation).prodMap
    (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real openUnitInterval)
    mdifferentiable_id (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (v, h)

/-- The differential of the embedding on a vertical vector. -/
lemma mfderiv_spaceEmbedding_vertical (v : ℝ × ℝ) (h : openUnitInterval) :
    mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) spaceEmbedding (angleMap 1 v, h)
        ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) =
      !₂[cos v.2 * cos v.1, cos v.2 * sin v.1, sin v.2] := by
  have hc := (contMDiff_angleCover.mdifferentiableAt (by simp) (x := (v, h)))
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hid : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) id v := mdifferentiableAt_id
  have e1 := mfderiv_comp_apply (v, h) (contMDiff_spaceEmbedding.mdifferentiableAt (by simp)) hc
    ((0 : ℝ × ℝ), (1 : ℝ))
  rw [show spaceEmbedding ∘ angleCover = angleShell ∘ Prod.map id Subtype.val from
    funext spaceEmbedding_angleCover] at e1
  have e0 := mfderiv_comp_apply (g := angleShell) (f := Prod.map id Subtype.val) (v, h)
    (contMDiff_angleShell.mdifferentiableAt (by simp)) (hid.prodMap hval)
    ((0 : ℝ × ℝ), (1 : ℝ))
  replace e1 := e0.symm.trans e1
  have e2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) angleCover (v, h)
      ((0 : ℝ × ℝ), (1 : ℝ)) =
      ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) := by
    rw [show angleCover = Prod.map (angleMap 1) id from rfl,
      mfderiv_prodMap ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v).map_zero rfl
  have e3 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map id (Subtype.val : openUnitInterval → ℝ)) (v, h) ((0 : ℝ × ℝ), (1 : ℝ)) =
      ((0 : ℝ × ℝ), (1 : ℝ)) := by
    rw [mfderiv_prodMap hid hval, mfderiv_id, differential_height]
    rfl
  rw [e2, e3] at e1
  refine Eq.trans e1.symm ?_
  show differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) angleShell (v, (h : ℝ)) ((0, 0), 1) = _
  rw [differential_angleShell, fderiv_angleShell]
  simp

end Canon.Skein.Torus

end

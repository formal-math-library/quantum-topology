import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.TubePieces
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceCriteria
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The collar of the thickened twice-punctured disc round a circle

The tori round the circle of radius `3` at the middle height give an orientation preserving
embedding of the thickened torus, the height being the size of the torus. Its lower half lies in
the inner tube, its upper half outside.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The point of the torus of size `r` with cosines `c₁`, `c₂` and sines `s₁`, `s₂`. -/
def shellPoint (c₁ s₁ c₂ s₂ r : ℝ) : (ℝ × ℝ) × ℝ :=
  (((3 + r * c₂ / 2) * c₁, (3 + r * c₂ / 2) * s₁), 1 / 2 + r * s₂ / 3)

/-- The tori in angle coordinates and size. -/
def shellAngle (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  shellPoint (cos q.1.1) (sin q.1.1) (cos q.1.2) (sin q.1.2) q.2

/-- The direction in which the tori grow. -/
def shellOut (v : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos v.2 / 2 * cos v.1, cos v.2 / 2 * sin v.1), sin v.2 / 3)

/-- The tori on the thickened torus. -/
def shellTorus (x : Torus × openUnitInterval) : (ℝ × ℝ) × ℝ :=
  shellPoint (x.1.1 : ℂ).re (x.1.1 : ℂ).im (x.1.2 : ℂ).re (x.1.2 : ℂ).im x.2

/-- The thickened punctured torus as a collar in the thickened disc. -/
def collar (x : punctured × openUnitInterval) : twicePuncturedDisc × openUnitInterval :=
  spaceToDisc (shellTorus (puncturedInclusion x))

lemma shellTorus_angleCover (y : (ℝ × ℝ) × openUnitInterval) :
    shellTorus (angleCover y) = shellAngle (planeToSpace y) := by
  simp [shellTorus, shellAngle, angleCover, planeToSpace, angleMap, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Membership in the disc and the place relative to the inner tube of a point of a torus. -/
lemma shellPoint_mem {c₁ s₁ c₂ s₂ r : ℝ} (e₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (e₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hr : r ∈ Icc (0 : ℝ) 1) : shellPoint c₁ s₁ c₂ s₂ r ∈ discRegion ∧
      (2 * (√(axisSq (shellPoint c₁ s₁ c₂ s₂ r)) - 3)) ^ 2 +
          (3 * ((shellPoint c₁ s₁ c₂ s₂ r).2 - 1 / 2)) ^ 2 = r ^ 2 ∧
      √(axisSq (shellPoint c₁ s₁ c₂ s₂ r)) = 3 + r * c₂ / 2 := by
  have hb : (-1 ≤ c₂ ∧ c₂ ≤ 1) ∧ -1 ≤ s₂ ∧ s₂ ≤ 1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  have hc : -1 ≤ r * c₂ ∧ r * c₂ ≤ 1 := by
    constructor <;> nlinarith [mul_nonneg hr.1 (sub_nonneg.2 b2), hr.2,
      mul_nonneg hr.1 (neg_le_iff_add_nonneg'.1 b1)]
  have hs : -1 ≤ r * s₂ ∧ r * s₂ ≤ 1 := by
    constructor <;> nlinarith [mul_nonneg hr.1 (sub_nonneg.2 b4), hr.2,
      mul_nonneg hr.1 (neg_le_iff_add_nonneg'.1 b3)]
  have hn : axisSq (shellPoint c₁ s₁ c₂ s₂ r) = (3 + r * c₂ / 2) ^ 2 := by
    simp only [axisSq, shellPoint]
    linear_combination (3 + r * c₂ / 2) ^ 2 * e₁
  have hq : √(axisSq (shellPoint c₁ s₁ c₂ s₂ r)) = 3 + r * c₂ / 2 := by
    rw [hn, sqrt_sq (by linarith)]
  refine ⟨⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, ?_⟩, ?_, hq⟩
  · show axisSq (shellPoint c₁ s₁ c₂ s₂ r) < 16
    rw [hn]; nlinarith
  iterate 2
    intro h
    have : axisSq (shellPoint c₁ s₁ c₂ s₂ r) = 4 := by simp [axisSq, h]; norm_num
    rw [hn] at this
    nlinarith
  · simp only [shellPoint]
    constructor <;> linarith
  · rw [hq]
    simp only [shellPoint]
    linear_combination r ^ 2 * e₂

lemma re_sq_add_im_sq_circle (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

lemma shellTorus_mem (x : Torus × openUnitInterval) : shellTorus x ∈ discRegion :=
  (shellPoint_mem (re_sq_add_im_sq_circle _) (re_sq_add_im_sq_circle _) ⟨x.2.2.1.le, x.2.2.2.le⟩).1

lemma contMDiff_shellTorus : ContMDiff torusModel spaceModel ∞ shellTorus := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ fun x : Torus × openUnitInterval => (x.1.1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have h2 : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ fun x : Torus × openUnitInterval => (x.1.2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)
  have h3 : ContMDiff torusModel 𝓘(ℝ) ∞ fun x : Torus × openUnitInterval => (x.2 : ℝ) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hP : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ =>
      shellPoint p.1.1.re p.1.1.im p.1.2.re p.1.2.im p.2 := by
    have r1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.re :=
      Complex.reCLM.contDiff.comp contDiff_fst.fst
    have i1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.im :=
      Complex.imCLM.contDiff.comp contDiff_fst.fst
    have r2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.re :=
      Complex.reCLM.contDiff.comp contDiff_fst.snd
    have i2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.im :=
      Complex.imCLM.contDiff.comp contDiff_fst.snd
    unfold shellPoint
    fun_prop
  exact hP.contMDiff.comp ((h1.prodMk_space h2).prodMk_space h3)

lemma injective_shellTorus : Injective shellTorus := by
  intro x y h
  have ex := shellPoint_mem (re_sq_add_im_sq_circle x.1.1) (re_sq_add_im_sq_circle x.1.2)
    (r := x.2) ⟨x.2.2.1.le, x.2.2.2.le⟩
  have ey := shellPoint_mem (re_sq_add_im_sq_circle y.1.1) (re_sq_add_im_sq_circle y.1.2)
    (r := y.2) ⟨y.2.2.1.le, y.2.2.2.le⟩
  have h' : shellPoint (x.1.1 : ℂ).re (x.1.1 : ℂ).im (x.1.2 : ℂ).re (x.1.2 : ℂ).im x.2 =
    shellPoint (y.1.1 : ℂ).re (y.1.1 : ℂ).im (y.1.2 : ℂ).re (y.1.2 : ℂ).im y.2 := h
  obtain ⟨-, hx, hx'⟩ := ex
  obtain ⟨-, hy, hy'⟩ := ey
  rw [h', hy] at hx
  rw [h', hy'] at hx'
  have hr : (y.2 : ℝ) = x.2 := (sq_eq_sq₀ y.2.2.1.le x.2.2.1.le).1 hx
  rw [hr] at hx' h'
  have hne : (x.2 : ℝ) ≠ 0 := x.2.2.1.ne'
  have hc : (x.1.2 : ℂ).re = (y.1.2 : ℂ).re := mul_left_cancel₀ hne (by linarith)
  simp only [shellPoint, Prod.mk.injEq, hc] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  have hR : 3 + (x.2 : ℝ) * (y.1.2 : ℂ).re / 2 ≠ 0 := by
    have := re_sq_add_im_sq_circle y.1.2
    nlinarith [x.2.2.1, x.2.2.2]
  exact Prod.ext
    (Prod.ext (Circle.ext (Complex.ext (mul_left_cancel₀ hR h1) (mul_left_cancel₀ hR h2)))
      (Circle.ext (Complex.ext hc (mul_left_cancel₀ hne (by linarith)))))
    (Subtype.ext hr.symm)

lemma hasFDerivAt_shellAngle (q : (ℝ × ℝ) × ℝ) :
    ∃ D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt shellAngle D q ∧
      (∀ c : ℝ, D (0, c) = c • shellOut q.1) ∧
      triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) =
        q.2 / 6 * (3 + q.2 * cos q.1.2 / 2) := by
  have h₁ : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1) (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) q :=
    hasFDerivAt_fst
  have hr : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.2) (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) q :=
    hasFDerivAt_snd
  have hρ : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => 3 + p.2 * cos p.1.2 * (2 : ℝ)⁻¹) _ q :=
    ((hr.mul h₁.snd.cos).mul_const (2 : ℝ)⁻¹).const_add 3
  have h : HasFDerivAt shellAngle _ q :=
    (((hρ.mul h₁.fst.cos).prodMk (hρ.mul h₁.fst.sin)).prodMk
      (((hr.mul h₁.snd.sin).mul_const (3 : ℝ)⁻¹).const_add (1 / 2))).congr_of_eventuallyEq
        (.of_forall fun p => by simp [shellAngle, shellPoint, div_eq_mul_inv])
  refine ⟨_, h, fun c => ?_, ?_⟩
  · simp [shellOut]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
  · simp [triple]
    linear_combination (q.2 / 6 * (3 + q.2 * cos q.1.2 / 2) *
        (sin q.1.2 ^ 2 + cos q.1.2 ^ 2)) * sin_sq_add_cos_sq q.1.1 +
      (q.2 / 6 * (3 + q.2 * cos q.1.2 / 2)) * sin_sq_add_cos_sq q.1.2

/-- The collar on the thickened torus. -/
def collarTorus (x : Torus × openUnitInterval) : twicePuncturedDisc × openUnitInterval :=
  spaceToDisc (shellTorus x)

lemma contMDiff_collarTorus : ContMDiff torusModel discModel ∞ collarTorus :=
  contMDiffOn_spaceToDisc.comp_contMDiff contMDiff_shellTorus shellTorus_mem

lemma contMDiff_collar : ContMDiff torusModel discModel ∞ collar :=
  contMDiff_collarTorus.comp contMDiff_puncturedInclusion

lemma collar_injective : Injective collar := fun _ _ h =>
  puncturedInclusion_injective
    (injective_shellTorus (injOn_spaceToDisc (shellTorus_mem _) (shellTorus_mem _) h))

lemma isOrientationPreserving_collarTorus :
    IsOrientationPreserving (thickeningOrientation Torus.orientation)
      (thickeningOrientation orientation) collarTorus := by
  intro x
  set v : ℝ × ℝ := (Complex.arg x.1.1, Complex.arg x.1.2)
  set y : (ℝ × ℝ) × openUnitInterval := (v, x.2)
  have hy : angleCover y = x :=
    Prod.ext (Prod.ext (by simp [y, v, angleCover, angleMap, Circle.exp_arg])
      (by simp [y, v, angleCover, angleMap, Circle.exp_arg])) rfl
  obtain ⟨D, hD, -, hT⟩ := hasFDerivAt_shellAngle (planeToSpace y)
  have hmem : shellAngle (planeToSpace y) ∈ discRegion := by
    rw [← shellTorus_angleCover]; exact shellTorus_mem _
  have hpos : 0 < triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) := by
    rw [hT]
    refine mul_pos (div_pos x.2.2.1 (by norm_num)) ?_
    show 0 < 3 + (x.2 : ℝ) * cos v.2 / 2
    nlinarith [neg_one_le_cos v.2, x.2.2.1, x.2.2.2]
  rw [← hy]
  refine PreservesOrientationAt.of_comp_right (f := angleCover)
    (isOrientationPreserving_angleCover y)
    ((preservesOrientationAt_spaceToDisc_comp hD hmem hpos).congr
      (Filter.Eventually.of_forall fun z => ?_))
    (contMDiff_collarTorus.mdifferentiableAt (by simp))
    (contMDiff_angleCover.mdifferentiableAt (by simp))
  simp [collarTorus, shellTorus_angleCover]

lemma isOrientationPreserving_collar :
    IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (thickeningOrientation orientation) collar := fun x => by
  show PreservesOrientationAt _ _ (collarTorus ∘ puncturedInclusion) x
  exact PreservesOrientationAt.comp (isOrientationPreserving_collarTorus _)
      (isOrientationPreserving_puncturedInclusion x)
    (contMDiff_collarTorus.mdifferentiableAt (by simp))
    (contMDiff_puncturedInclusion.mdifferentiableAt (by simp))

/-- The collar on a framed point in angle coordinates. -/
lemma tangentMap_collarTorus (c : ℝ) (v : ℝ × ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    tangentMap torusModel discModel collarTorus (framedPoint c v z) =
      spaceFramed (shellAngle (v, z)) (c • shellOut v) := by
  set y : (ℝ × ℝ) × openUnitInterval := (v, toHeight z)
  have hq : planeToSpace y = (v, z) := Prod.ext rfl (coe_toHeight hz)
  obtain ⟨D, hD, hDz, -⟩ := hasFDerivAt_shellAngle (planeToSpace y)
  have hmem : shellAngle (planeToSpace y) ∈ discRegion := by
    rw [← shellTorus_angleCover]; exact shellTorus_mem _
  have hcover : framedPoint c v z =
      tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) torusModel angleCover ⟨y, ((0 : ℝ × ℝ), c)⟩ := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), c) =
      mfderiv _ _ (Prod.map (angleMap 1) id) y ((0 : ℝ × ℝ), c)
    rw [mfderiv_prodMap ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    exact Prod.ext (ContinuousLinearMap.map_zero _).symm rfl
  rw [hcover, ← tangentMap_comp_at _ (contMDiff_collarTorus.mdifferentiableAt (by simp))
      (contMDiff_angleCover.mdifferentiableAt (by simp)),
    show collarTorus ∘ angleCover = spaceToDisc ∘ shellAngle ∘ planeToSpace from
      funext fun z => congrArg spaceToDisc (shellTorus_angleCover z)]
  refine Bundle.TotalSpace.ext (by show spaceToDisc (shellAngle (planeToSpace y)) = _; rw [hq]; rfl)
    (heq_of_eq ?_)
  refine (DFunLike.congr_fun (differential_spaceToDisc_comp hD hmem) ((0 : ℝ × ℝ), c)).trans ?_
  rw [hDz]
  exact (DFunLike.congr_fun (differential_spaceToDisc (hq ▸ hmem)) (c • shellOut v)).symm

/-- The collar carries a link given in angle coordinates to one given in space coordinates. -/
lemma image_support_collar {L : FramedLink torusModel (punctured × openUnitInterval)} {ι : Type*}
    {c : ℝ} {V : ι → ℝ → ℝ × ℝ} {Z : ι → ℝ → ℝ} (hZ : ∀ i t, Z i t ∈ Ioo (0 : ℝ) 1)
    (h : tangentMap torusModel torusModel puncturedInclusion '' L.support =
      ⋃ i, range fun t => framedPoint c (V i t) (Z i t)) :
    tangentMap torusModel discModel collar '' L.support =
      ⋃ i, range fun t => spaceFramed (shellAngle (V i t, Z i t)) (c • shellOut (V i t)) := by
  rw [show collar = collarTorus ∘ puncturedInclusion from rfl,
    tangentMap_comp (contMDiff_collarTorus.mdifferentiable (by simp))
      (contMDiff_puncturedInclusion.mdifferentiable (by simp)), image_comp, h, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext fun t => tangentMap_collarTorus c (V i t) (hZ i t))

/-- The upper half of the collar avoids the inner tube. -/
lemma collar_raise_notMem (x : punctured × openUnitInterval) :
    collar (raise x) ∉ spaceToDisc '' innerTube := by
  rintro ⟨p, hp, he⟩
  have hp' : (2 * (√(axisSq p) - 3)) ^ 2 + (3 * (p.2 - 1 / 2)) ^ 2 < 1 / 4 := hp
  rw [injOn_spaceToDisc (innerTube_subset hp) (shellTorus_mem _) he] at hp'
  have hr : (((raise x).2 : openUnitInterval) : ℝ) = 1 / 2 + (x.2 : ℝ) / 2 := by
    simp [raise_eq_vmap, Subinterval.vmap, Subinterval.toFun, upperHalf]
    ring
  obtain ⟨-, h, -⟩ := shellPoint_mem (re_sq_add_im_sq_circle (puncturedInclusion (raise x)).1.1)
    (re_sq_add_im_sq_circle (puncturedInclusion (raise x)).1.2)
    (r := ((puncturedInclusion (raise x)).2 : ℝ))
    ⟨(puncturedInclusion (raise x)).2.2.1.le, (puncturedInclusion (raise x)).2.2.2.le⟩
  rw [shellTorus, h, show ((puncturedInclusion (raise x)).2 : ℝ) = 1 / 2 + (x.2 : ℝ) / 2 from hr]
    at hp'
  nlinarith [x.2.2.1]

end Canon.Skein.TwicePuncturedDisc

end

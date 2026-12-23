import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HoleSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.NullSkein
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar.TopFace
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Puncture

/-!
# The thickened punctured plane in the collar of the handlebody of genus three

The plane without three points, pushed off discs about them and thickened, lies over the flat top
of the standard handlebody of genus three: the embedding in space comes from the upper half of its
boundary collar, after a diffeomorphism of space that puts the holes into small discs about the
three points. So a null skein vanishes in it beside any link on or beyond the planes of height
`±1` and on the vertical lines over the three points and the point `2`.

## Main definitions

* `Canon.FourPuncturedSphere.collarPlane`: the embedding in space.

## Main results

* `Canon.FourPuncturedSphere.unionMap_collarPlane_eq_zero`: null skeins vanish along it.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.FourPuncturedSphere

open HandlebodyProfile RegularFunction StandardCollar QuantumRep

/-- The height of the collar over the flat part of the top face, after rescaling. -/
def collarHeight (t : ℝ) : ℝ := √(1 - level 3 / edge * ((1 - t) / 2))

/-- The ratio of depth and edge lies between zero and one. -/
theorem level_div_edge_mem : level 3 / edge ∈ Ioc (0 : ℝ) 1 :=
  ⟨div_pos (level_spec 3).1 edge_pos, (div_le_one edge_pos).2 (level_le_edge 3)⟩

/-- The radicand of the height is positive on the interval of heights. -/
theorem collarHeight_radicand_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - level 3 / edge * ((1 - t) / 2) := by
  nlinarith [mul_le_mul_of_nonneg_right level_div_edge_mem.2
    (show (0 : ℝ) ≤ (1 - t) / 2 by linarith [ht.2]), ht.1, ht.2]

/-- The height lies strictly between zero and one. -/
theorem collarHeight_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : collarHeight t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.2 (collarHeight_radicand_pos ht), ?_⟩
  rw [collarHeight, Real.sqrt_lt' one_pos]
  nlinarith [mul_pos level_div_edge_mem.1 (show (0 : ℝ) < (1 - t) / 2 by linarith [ht.2])]

/-- The height is smooth. -/
theorem contDiffAt_collarHeight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ collarHeight t :=
  ((contDiff_const.sub (contDiff_const.mul ((contDiff_const.sub contDiff_id).div_const 2))
    ).contDiffAt).sqrt (collarHeight_radicand_pos ht).ne'

/-- The height increases with positive slope. -/
theorem deriv_collarHeight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < deriv collarHeight t := by
  have h : HasDerivAt (fun t => 1 - level 3 / edge * ((1 - t) / 2))
      (level 3 / edge * (1 / 2)) t := by
    refine (((((hasDerivAt_id' t).const_sub 1).div_const 2).const_mul
      (level 3 / edge)).const_sub 1).congr_deriv ?_
    ring
  have h' : HasDerivAt collarHeight _ t := h.sqrt (collarHeight_radicand_pos ht).ne'
  rw [h'.deriv]
  exact div_pos (mul_pos level_div_edge_mem.1 (by norm_num))
    (mul_pos two_pos (Real.sqrt_pos.2 (collarHeight_radicand_pos ht)))

/-- The height is injective. -/
theorem injOn_collarHeight : InjOn collarHeight (Ioo 0 1) :=
  (strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ ht => (contDiffAt_collarHeight ht).continuousAt.continuousWithinAt) fun _ ht =>
      deriv_collarHeight_pos (interior_subset ht)).injOn

/-- The thickened punctured plane in space: pushed off the discs, with the height of the
collar. -/
def collarPlane : puncturedOpens points × openUnitInterval → EuclideanSpace ℝ (Fin 3) :=
  pictureMap (puncturedOpens points) pushOff collarHeight

/-- The embedding is smooth. -/
theorem contMDiff_collarPlane : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ collarPlane :=
  contMDiff_pictureMap (fun _ hz => contDiffAt_pushOff (Finset.mem_coe.not.1 hz))
    fun _ ht => contDiffAt_collarHeight ht

/-- The embedding is injective. -/
theorem injective_collarPlane : Function.Injective collarPlane :=
  injective_pictureMap injOn_pushOff injOn_collarHeight

/-- The embedding preserves orientation. -/
theorem isOrientationPreserving_collarPlane :
    IsOrientationPreserving
      (Skein.thickeningOrientation (Manifold.planeOrientation.restrict (puncturedOpens points)))
      (standardOrientation 3) collarPlane :=
  isOrientationPreserving_pictureMap
    (fun _ hz => (contDiffAt_pushOff (Finset.mem_coe.not.1 hz)).differentiableAt (by simp))
    (fun _ ht => (contDiffAt_collarHeight ht).differentiableAt (by simp))
    (fun _ hz => det_fderiv_pushOff_pos (Finset.mem_coe.not.1 hz))
    fun _ ht => deriv_collarHeight_pos ht

/-- Space moved so that the middle slab is about height zero and the holes are small discs about
the three points. -/
def spacePicture : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := pictureEquiv (holeSqueeze ((planeCoord p - 6) / 3), 2 * p 2 - 1)
  invFun p := pictureEquiv (3 * holeSqueeze.symm (planeCoord p) + 6, (p 2 + 1) / 2)
  left_inv p := by
    refine pictureEquiv.symm.injective ?_
    have h := pictureEquiv_symm_apply
      (pictureEquiv (holeSqueeze ((planeCoord p - 6) / 3), 2 * p 2 - 1))
    rw [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.injEq] at h
    rw [ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply, ← h.1, ← h.2,
      Diffeomorph.symm_apply_apply]
    exact Prod.ext (by ring) (by ring)
  right_inv p := by
    refine pictureEquiv.symm.injective ?_
    have h := pictureEquiv_symm_apply
      (pictureEquiv (3 * holeSqueeze.symm (planeCoord p) + 6, (p 2 + 1) / 2))
    rw [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.injEq] at h
    rw [ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply, ← h.1, ← h.2,
      show (3 * holeSqueeze.symm (planeCoord p) + 6 - 6) / 3 = holeSqueeze.symm (planeCoord p) by
        ring, Diffeomorph.apply_symm_apply]
    exact Prod.ext rfl (by ring)
  contMDiff_toFun :=
    (pictureEquiv.contDiff.comp (((contMDiff_iff_contDiff.1 holeSqueeze.contMDiff).comp
      ((planeCoord.contDiff.sub contDiff_const).div_const 3)).prodMk
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub
        contDiff_const))).contMDiff
  contMDiff_invFun :=
    (pictureEquiv.contDiff.comp (((contDiff_const.mul
      ((contMDiff_iff_contDiff.1 holeSqueeze.symm.contMDiff).comp planeCoord.contDiff)).add
        contDiff_const).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const).div_const
        2))).contMDiff

/-- The values of the move of space. -/
theorem spacePicture_apply (p : EuclideanSpace ℝ (Fin 3)) :
    spacePicture p = pictureEquiv (holeSqueeze ((planeCoord p - 6) / 3), 2 * p 2 - 1) := rfl

/-- The move of space preserves orientation. -/
theorem isOrientationPreserving_spacePicture :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) spacePicture := by
  intro p
  have hQ : Differentiable ℝ holeSqueeze :=
    (contMDiff_iff_contDiff.1 holeSqueeze.contMDiff).differentiable (by simp)
  have hA : HasFDerivAt (fun v : ℂ => (v - 6) / 3) ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      (planeCoord p) := by
    refine (((hasFDerivAt_id (planeCoord p)).sub_const 6).const_smul (3⁻¹ : ℝ)
      ).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [Complex.real_smul, div_eq_inv_mul]
  have hlin : HasFDerivAt (fun v : ℂ × ℝ => (holeSqueeze ((v.1 - 6) / 3), 2 * v.2 - 1))
      (((fderiv ℝ holeSqueeze ((planeCoord p - 6) / 3)).comp
        ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)).prodMap
          ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) (planeCoord p, p 2) :=
    (((hQ _).hasFDerivAt.comp (planeCoord p) hA).comp (f := Prod.fst) (planeCoord p, p 2)
      hasFDerivAt_fst).prodMk
        ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.comp (planeCoord p, p 2)
          hasFDerivAt_snd).sub_const 1)
  have hD : HasFDerivAt spacePicture _ p :=
    ((pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp _
      (pictureEquiv_symm_apply p ▸ hlin)).comp p
      (pictureEquiv.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ).hasFDerivAt
        |>.congr_of_eventuallyEq (.of_forall fun q => by simp [spacePicture_apply])
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) spacePicture p).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [differential, mfderiv_eq_fderiv, hD.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show (((pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (((fderiv ℝ holeSqueeze ((planeCoord p - 6) / 3)).comp
        ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)).prodMap
          ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))).comp
        (pictureEquiv.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)).toLinearMap =
      pictureEquiv.toLinearEquiv.conj
        (((fderiv ℝ holeSqueeze ((planeCoord p - 6) / 3)).toLinearMap.comp
          ((3⁻¹ : ℝ) • LinearMap.id)).prodMap ((2 : ℝ) • LinearMap.id)) from rfl,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
    coe_holeSqueeze]
  exact mul_pos (mul_pos (det_fderiv_squeezeHoles_pos _) (by positivity)) (by positivity)

/-- The point of the top face under a point of the punctured plane. -/
theorem factor_topPoint {z : ℂ} (hz : z ∉ points) (s : ℝ) (k : Option (Fin 3)) :
    1 / 2 < factor 3 k (pictureEquiv (3 * holeSqueeze.symm (pushOff z) + 6, s)) := by
  obtain ⟨hu, hu'⟩ := pushOff_mem hz
  obtain ⟨hw, hw'⟩ := holeSqueeze_symm_mem hu hu'
  set w := holeSqueeze.symm (pushOff z)
  have hsq : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwsq : w.re ^ 2 + w.im ^ 2 < (33 / 20) ^ 2 := by
    rw [← hsq]; exact pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
  cases k with
  | none =>
    simp [factor]
    nlinarith [sq_nonneg (w.re - 33 / 20), sq_nonneg w.im]
  | some i =>
    have h1 := hw' (-1) (by simp [points])
    have h2 := hw' 0 (by simp [points])
    have h3 := hw' 1 (by simp [points])
    simp only [hsq, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im] at h1 h2 h3
    fin_cases i <;> simp [factor] <;> nlinarith

/-- The lift of the punctured plane to the top face of the surface of genus three. -/
def topPoint (z : puncturedOpens points) : Surface 3 :=
  ⟨pictureEquiv (3 * holeSqueeze.symm (pushOff z) + 6, √edge), by
    show rounded 3 _ = 0
    rw [rounded, profile_eq_edge fun k => (factor_topPoint (Finset.mem_coe.not.1 z.2) _ k).le]
    simp [Real.sq_sqrt edge_pos.le]⟩

/-- The lift is smooth. -/
theorem contMDiff_topPoint : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ topPoint :=
  RegularFunction.contMDiff_of_incl fun z => by
    have h : ContDiffAt ℝ ∞
        (fun w : ℂ => pictureEquiv (3 * holeSqueeze.symm (pushOff w) + 6, √edge)) (z : ℂ) :=
      pictureEquiv.contDiff.contDiffAt.comp _ (((contDiffAt_const.mul
        ((contMDiff_iff_contDiff.1 holeSqueeze.symm.contMDiff).contDiffAt.comp _
          (contDiffAt_pushOff (Finset.mem_coe.not.1 z.2)))).add contDiffAt_const).prodMk
            contDiffAt_const)
    exact h.contMDiffAt.comp z (contMDiff_subtype_val z)

/-- The lift is injective. -/
theorem injective_topPoint : Function.Injective topPoint := fun z w h => by
  have e := congrArg (fun x : Surface 3 => pictureEquiv.symm (incl x)) h
  simp only [topPoint, incl, ContinuousLinearEquiv.symm_apply_apply, Prod.mk.injEq, add_left_inj,
    mul_right_inj' (show (3 : ℂ) ≠ 0 by norm_num), and_true] at e
  exact Subtype.ext (injOn_pushOff z.2 w.2 (holeSqueeze.symm.injective e))

/-- Space moved carries the upper half of the collar over the lift to the embedding. -/
theorem spacePicture_comp_upperEmbedding :
    spacePicture ∘ Subtype.val ∘ IsBoundaryCollar.upperEmbedding (collar 3) topPoint =
      collarPlane := by
  funext x
  obtain ⟨z, t⟩ := x
  have hflat : ∀ k, 1 / 2 < factor 3 k (incl (topPoint z)) := fun k =>
    factor_topPoint (Finset.mem_coe.not.1 z.2) _ k
  show spacePicture (collar 3 (topPoint z, (Skein.raise (z, t)).2)).1 = _
  rw [collar_top hflat (by simp [topPoint, incl]), spacePicture_apply]
  have hh : 2 * (1 / 2 + √(edge - level 3 * (1 - ((Skein.raise (z, t)).2 : ℝ))) / (2 * √edge)) - 1 =
      collarHeight t := by
    have he := edge_pos
    have h : edge - level 3 * (1 - ((Skein.raise (z, t)).2 : ℝ)) =
        edge * (1 - level 3 / edge * ((1 - t) / 2)) := by
      show edge - level 3 * (1 - (1 + (t : ℝ)) / 2) = _
      field_simp
      ring
    rw [h, Real.sqrt_mul he.le, collarHeight]
    have := Real.sqrt_pos.2 he
    field_simp
    ring
  rw [collarPlane, pictureMap]
  refine congrArg pictureEquiv (Prod.ext ?_ ?_)
  · have hq : planeCoord (!₂[incl (topPoint z) 0, incl (topPoint z) 1,
        1 / 2 + √(edge - level 3 * (1 - ((Skein.raise (z, t)).2 : ℝ))) / (2 * √edge)]) =
        3 * holeSqueeze.symm (pushOff z) + 6 := by
      apply Complex.ext <;> simp [planeCoord_apply, topPoint, incl]
    show holeSqueeze ((planeCoord _ - 6) / 3) = pushOff z
    rw [hq, show (3 * holeSqueeze.symm (pushOff z) + 6 - 6) / 3 = holeSqueeze.symm (pushOff z) by
      ring, Diffeomorph.apply_symm_apply]
  · simpa using hh

/-- The lift preserves orientation. -/
theorem isOrientationPreserving_topPoint :
    IsOrientationPreserving (Manifold.planeOrientation.restrict (puncturedOpens points))
      (orientation 3) topPoint := by
  intro z
  have hc := isBoundaryCollar 3
  let t : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let o := Manifold.planeOrientation.restrict (puncturedOpens points)
  set B : Surface 3 × openUnitInterval → EuclideanSpace ℝ (Fin 3) :=
    spacePicture ∘ Subtype.val ∘ collar 3
  have hBs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ B :=
    spacePicture.contMDiff.comp (contMDiff_subtype_val.comp (contMDiff_collar 3))
  have hB : IsOrientationPreserving (Skein.thickeningOrientation (orientation 3))
      (standardOrientation 3) B :=
    isOrientationPreserving_spacePicture.comp
      ((isOrientationPreserving_standardHandlebodyOrientation [3]).comp
        hc.isOrientationPreserving (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
        ((contMDiff_collar 3).mdifferentiable (by simp)))
      (spacePicture.contMDiff.mdifferentiable (by simp))
      ((contMDiff_subtype_val.comp (contMDiff_collar 3)).mdifferentiable (n := ∞) (by simp))
  have hT := Skein.contMDiff_thicken (F := puncturedOpens points) contMDiff_topPoint
  have hBT : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) (B ∘ Prod.map topPoint id)
      (Skein.raise (z, t)) := (hBs.comp hT).mdifferentiableAt (by simp)
  have h1 : PreservesOrientationAt (Skein.thickeningOrientation o) (standardOrientation 3)
      (B ∘ Prod.map topPoint id) (Skein.raise (z, t)) := by
    refine PreservesOrientationAt.of_comp_right (Skein.isOrientationPreserving_raise o (z, t)) ?_
      hBT (Skein.contMDiff_raise.mdifferentiableAt (by simp))
    have e : (B ∘ Prod.map topPoint id) ∘ Skein.raise = collarPlane :=
      spacePicture_comp_upperEmbedding
    rw [e]
    exact isOrientationPreserving_collarPlane (z, t)
  have h2 := PreservesOrientationAt.of_comp_left (g := B) (f := Prod.map topPoint id) (hB _) h1
    (hBs.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
  set z' := (Skein.raise (z, t)).1
  have hz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) topPoint z :=
    contMDiff_topPoint.mdifferentiableAt (by simp)
  have hd : ∀ s : openUnitInterval,
      differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map topPoint id) (z, s) =
        (differential 𝓘(ℝ, ℂ) (𝓡 2) topPoint z).prodMap (ContinuousLinearMap.id ℝ ℝ) :=
    fun s => by
      rw [differential, mfderiv_prodMap hz mdifferentiableAt_id, mfderiv_id]
      rfl
  have h3 : PreservesOrientation ((differential 𝓘(ℝ, ℂ) (𝓡 2) topPoint z).toLinearMap.prodMap
      LinearMap.id) (prodOrientation (o.orient z)
        (Skein.heightOrientation.orient (Skein.raise (z, t)).2))
      (prodOrientation ((orientation 3).orient (topPoint z))
        (Skein.heightOrientation.orient (Skein.raise (z, t)).2)) := by
    have h : PreservesOrientationAt _ _ (Prod.map topPoint id) (z, (Skein.raise (z, t)).2) := h2
    unfold PreservesOrientationAt at h
    rw [hd] at h
    exact h
  have hinj : Function.Injective (differential 𝓘(ℝ, ℂ) (𝓡 2) topPoint z) := fun v w e => by
    have := h3.bijective.injective (a₁ := (v, 0)) (a₂ := (w, 0)) (by simp [e])
    exact congrArg Prod.fst this
  have hbij : Function.Bijective (differential 𝓘(ℝ, ℂ) (𝓡 2) topPoint z).toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj⟩
  refine (preservesOrientation_or_neg hbij _ _).resolve_right fun hneg => ?_
  have h4 := hneg.prodMap (preservesOrientation_id
    (Skein.heightOrientation.orient (Skein.raise (z, t)).2))
  rw [prodOrientation_neg_left] at h4
  exact h3.not_neg h4

/-- A link on or beyond the planes of height `±1`, or on the four vertical lines, misses the
handlebody moved into the picture. -/
theorem disjoint_symm_image_of_subset {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : S ⊆ {p | 1 ≤ |p 2|} ∪ {p | planeCoord p = 2 ∨ planeCoord p ∈ points}) :
    Disjoint (spacePicture.symm '' S)
      (range (Subtype.val : standardHandlebodyUnion [3] → EuclideanSpace ℝ (Fin 3))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, e⟩
  obtain ⟨hq, h0, h1⟩ := mem_handlebody.1 q.2
  have ep : spacePicture (q : EuclideanSpace ℝ (Fin 3)) = p := by
    rw [e]; exact spacePicture.apply_symm_apply p
  have ep' := congrArg pictureEquiv.symm ep
  rw [spacePicture_apply, ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply,
    Prod.mk.injEq] at ep'
  rcases h hp with hp | hp
  · have hp' : 1 ≤ |p 2| := hp
    rw [← ep'.2] at hp'
    rcases le_abs.1 hp' with h' | h' <;> linarith
  · have hp' : planeCoord p = 2 ∨ planeCoord p ∈ points := hp
    have hc : (planeCoord (q : EuclideanSpace ℝ (Fin 3)) - 6) / 3 = planeCoord p :=
      holeSqueeze.injective (ep'.1.trans (holeSqueeze_apply_point hp').symm)
    have hq' : planeCoord (q : EuclideanSpace ℝ (Fin 3)) = 3 * planeCoord p + 6 := by
      linear_combination 3 * hc
    have hf := profile_pos_iff.1 hq
    have r0 := congrArg Complex.re hq'
    have r1 := congrArg Complex.im hq'
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with hv | hv | hv | hv <;> rw [hv] at r0 r1 <;>
      simp [planeCoord_apply] at r0 r1
    · have := hf none; simp [factor, r0, r1] at this; norm_num at this
    · have := hf (some 0); simp [factor, r0, r1] at this; norm_num at this
    · have := hf (some 1); simp [factor, r0, r1] at this; norm_num at this
    · have := hf (some 2); simp [factor, r0, r1] at this; norm_num at this

/-- The embedding misses the planes of height `±1` and beyond, and the four vertical lines. -/
theorem disjoint_range_collarPlane {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : S ⊆ {p | 1 ≤ |p 2|} ∪ {p | planeCoord p = 2 ∨ planeCoord p ∈ points}) :
    Disjoint S (range collarPlane) := by
  rw [← spacePicture_comp_upperEmbedding, Set.disjoint_left]
  rintro p hp ⟨x, rfl⟩
  exact Set.disjoint_left.1 (disjoint_symm_image_of_subset h)
    ⟨_, hp, spacePicture.symm_apply_apply _⟩ ⟨_, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {k : F → puncturedOpens points}

/-- A null skein of a surface in the punctured plane vanishes in space along the embedding, beside
any link on or beyond the planes of height `±1` and on the four vertical lines. -/
theorem unionMap_collarPlane_eq_zero (hk : ContMDiff I 𝓘(ℝ, ℂ) ∞ k) (hki : Function.Injective k)
    (hko : IsOrientationPreserving o (Manifold.planeOrientation.restrict (puncturedOpens points))
      k) {x : SkeinAlgebra o R A} (hx : x ∈ nullSkeinIdeal o R A)
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : K.image ⊆ {p | 1 ≤ |p 2|} ∪ {p | planeCoord p = 2 ∨ planeCoord p ∈ points}) :
    SkeinModule.unionMap R A (contMDiff_collarPlane.comp (Skein.contMDiff_thicken hk))
      (injective_collarPlane.comp (hki.prodMap Function.injective_id))
      (isOrientationPreserving_collarPlane.comp (Skein.isOrientationPreserving_thicken hk hko)
        (contMDiff_collarPlane.mdifferentiable (by simp))
        ((Skein.contMDiff_thicken hk).mdifferentiable (by simp)))
      K ((disjoint_range_collarPlane hK).mono_right (range_comp_subset_range _ _)) x = 0 := by
  have hc := isBoundaryCollar 3
  have he : ContMDiff I (𝓡 2) ∞ (topPoint ∘ k) := contMDiff_topPoint.comp hk
  have hei : Function.Injective (topPoint ∘ k) := injective_topPoint.comp hki
  have heo : IsOrientationPreserving o (surface 3).orientation (topPoint ∘ k) :=
    isOrientationPreserving_topPoint.comp hko (contMDiff_topPoint.mdifferentiable (by simp))
      (hk.mdifferentiable (by simp))
  let K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    K.map spacePicture.symm.contMDiff spacePicture.symm.injective fun p =>
      (spacePicture.symm.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hK' : Disjoint K'.image
      (range (Subtype.val : standardHandlebodyUnion [3] → EuclideanSpace ℝ (Fin 3))) := by
    rw [show K'.image = spacePicture.symm '' K.image from FramedLink.image_map _ _ _ _]
    exact disjoint_symm_image_of_subset hK
  have h := (hc.operator_eq_zero_iff (Φ := (bhmvRepresentation R A hc).toLinearMap) he hei heo
    (isTQFTOperator_bhmvRepresentation R A hc) x).1
      ((mem_nullSkeinIdeal o R A).1 hx (surface 3) [3] _ hc _ he hei heo) (FramedLink.emptyLink _ _)
      (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]) K' hK'
  refine Eq.trans ?_ ((congrArg (SkeinModule.map R A spacePicture.contMDiff spacePicture.injective
    isOrientationPreserving_spacePicture) h).trans (map_zero _))
  refine LinearMap.congr_fun (g := (SkeinModule.map R A spacePicture.contMDiff
    spacePicture.injective isOrientationPreserving_spacePicture).comp _)
        (SkeinModule.hom_ext fun L => ?_) x
  rw [LinearMap.comp_apply, SkeinModule.unionMap_mk, SkeinModule.unionMap_mk, SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have hempty : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M], (FramedLink.emptyLink (𝓡 3) M).support = ∅ := by
    intros; simp [FramedLink.support, FramedLink.emptyLink]
  simp only [FramedLink.support_union, FramedLink.support_map, hempty, image_empty, empty_union,
    image_union]
  congr 1
  · rw [← image_comp, ← tangentMap_comp]
    · congr 2
      rw [← spacePicture_comp_upperEmbedding]
      rfl
    · exact spacePicture.contMDiff.mdifferentiable (by simp)
    · exact (contMDiff_subtype_val.comp (hc.contMDiff_upperEmbedding he)).mdifferentiable
        (n := ∞) (by simp)
  · rw [show K'.support = tangentMap (𝓡 3) (𝓡 3) spacePicture.symm '' K.support from
      FramedLink.support_map _ _ _ _, ← image_comp, ← tangentMap_comp]
    · rw [show (spacePicture ∘ spacePicture.symm : EuclideanSpace ℝ (Fin 3) → _) = id from
        funext spacePicture.apply_symm_apply, tangentMap_id, image_id]
    · exact spacePicture.contMDiff.mdifferentiable (by simp)
    · exact spacePicture.symm.contMDiff.mdifferentiable (by simp)

end Canon.FourPuncturedSphere

end

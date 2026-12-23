import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CollarLoops
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Plane

/-!
# The lowest curve of the collar

In the skein module of the thickened disc the meridian at the bottom of the collar is a trivial
circle. A relation between circles of radius `3` holds between the longitude and the diagonals at
the bottom of the collar, whatever lies above them.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (R A) in
/-- The skein module of the thickened punctured torus in that of the disc, by the collar. -/
def collarSkein : SkeinAlgebra puncturedOrientation R A →ₗ[R]
    SkeinModule (thickeningOrientation orientation) R A :=
  SkeinModule.map R A contMDiff_collar collar_injective isOrientationPreserving_collar

lemma contMDiff_collar_raise : ContMDiff torusModel discModel ∞ (collar ∘ raise) :=
  contMDiff_collar.comp contMDiff_raise

lemma collar_raise_injective : Injective (collar ∘ (raise : punctured × openUnitInterval → _)) :=
  collar_injective.comp raise_injective

lemma isOrientationPreserving_collar_raise :
    IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (thickeningOrientation orientation) (collar ∘ raise) := fun x =>
  PreservesOrientationAt.comp (isOrientationPreserving_collar _)
    (isOrientationPreserving_raise puncturedOrientation x)
    (contMDiff_collar.mdifferentiableAt (by simp)) (contMDiff_raise.mdifferentiableAt (by simp))

/-- The part of a product above the lowest factor. -/
def aboveLink (L : FramedLink torusModel (punctured × openUnitInterval)) :
    FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  L.map contMDiff_collar_raise collar_raise_injective
    isOrientationPreserving_collar_raise.injective_mfderiv

lemma aboveLink_disjoint (L : FramedLink torusModel (punctured × openUnitInterval)) :
    Disjoint (aboveLink L).image innerPart := by
  rw [aboveLink, FramedLink.image_map, disjoint_left]
  rintro _ ⟨x, -, rfl⟩ hx
  exact collar_raise_notMem x hx

/-- A product whose lowest factor is the flat lift of a curve, in the disc. -/
theorem collarSkein_mul {L K : FramedLink torusModel (punctured × openUnitInterval)}
    {W : ℝ → ℝ × ℝ}
    (hK : tangentMap torusModel torusModel puncturedInclusion '' K.support =
      range fun t => framedPoint 1 (W t) (1 / 2))
    (h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle (W t, 1 / 4))
      fun _ t => (1 / 2 : ℝ) • shellOut (W t))
    (hd : Disjoint h.link.image (aboveLink L).image) :
    collarSkein R A (SkeinAlgebra.mk puncturedOrientation R A L *
        SkeinAlgebra.mk puncturedOrientation R A K) =
      SkeinModule.mk (thickeningOrientation orientation) R A (h.link.union (aboveLink L) hd) := by
  rw [SkeinAlgebra.mk_mul_mk]
  refine (SkeinModule.map_mk ..).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map, FramedLink.stack, FramedLink.support_union, FramedLink.support_union,
    image_union, union_comm]
  congr 1
  · have hl : tangentMap torusModel torusModel puncturedInclusion ''
        (K.map contMDiff_lower lower_injective
          (isOrientationPreserving_lower puncturedOrientation).injective_mfderiv).support =
        ⋃ _ : Fin 1, range fun t => framedPoint (1 / 2) (W t) (1 / 4) := by
      have hd : MDifferentiable torusModel torusModel puncturedInclusion :=
        contMDiff_puncturedInclusion.mdifferentiable (by simp)
      rw [iUnion_const, FramedLink.support_map, image_image,
        show (fun t => framedPoint (1 / 2) (W t) (1 / 4)) =
          fun t => tangentMap torusModel torusModel lower (framedPoint 1 (W t) (1 / 2)) from
            funext fun t => by
              rw [lower_eq_vmap, tangentMap_vmap_framedPoint _ _ _ (by norm_num)]
              norm_num [lowerHalf],
        range_comp' (tangentMap torusModel torusModel lower), ← hK, image_image]
      refine image_congr fun p _ => ?_
      exact (tangentMap_comp_at p (hd _) (contMDiff_lower.mdifferentiable (by simp) _)).symm.trans
        (tangentMap_comp_at p (contMDiff_lower.mdifferentiable (by simp) _) (hd _))
    rw [IsDiscSpaceLink.support_link]
    exact image_support_collar (fun _ _ => by norm_num) hl
  · rw [aboveLink, FramedLink.support_map, FramedLink.support_map, image_image]
    exact image_congr fun p _ =>
        (tangentMap_comp_at p (contMDiff_collar.mdifferentiableAt (by simp))
      (contMDiff_raise.mdifferentiableAt (by simp))).symm

/-! ### The meridian -/

/-- The thickened plane in the small ball. -/
def ball : (ℝ × ℝ) × openUnitInterval → twicePuncturedDisc × openUnitInterval :=
  planeMapToDisc ballMapSpace

lemma contMDiff_ball : ContMDiff PlanarCircle.planeModel discModel ∞ ball :=
  contMDiff_planeMapToDisc contDiff_ballMapSpace fun p hp => innerTube_subset
      (ballMapSpace_mem p hp)

lemma ball_mem (y : (ℝ × ℝ) × openUnitInterval) : ball y ∈ innerPart :=
  mem_image_of_mem _ (ballMapSpace_mem _ y.2.2)

lemma ball_injective : Injective ball := fun x y h => by
  have := ballMapSpace_injective (injOn_spaceToDisc (innerTube_subset (ballMapSpace_mem _ x.2.2))
    (innerTube_subset (ballMapSpace_mem _ y.2.2)) h)
  exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))

lemma isOrientationPreserving_ball :
    IsOrientationPreserving (thickeningOrientation PlanarCircle.planeOrientation)
      (thickeningOrientation orientation) ball := by
  rw [WritheForm.planeOrientation_eq]
  exact isOrientationPreserving_planeMapToDisc contDiff_ballMapSpace
    (fun p hp => innerTube_subset (ballMapSpace_mem p hp)) fderiv_ballMapSpace_pos

lemma tangentMap_ball_circle (t : ℝ) :
    tangentMap PlanarCircle.planeModel discModel ball
        (PlanarCircle.circleBand PlanarCircle.half t) =
      spaceFramed (meridianShape 1 t) (meridianFrame 1 t) := by
  refine (tangentMap_planeMapToDisc contDiff_ballMapSpace
    (fun p hp => innerTube_subset (ballMapSpace_mem p hp))
    (PlanarCircle.circleCurve t, PlanarCircle.half) ((0 : ℝ × ℝ), (1 : ℝ))).trans ?_
  set p := planeToSpace (PlanarCircle.circleCurve t, PlanarCircle.half) with hp
  have hn : axisSq p = 1 := by
    simp only [hp, axisSq, planeToSpace, PlanarCircle.circleCurve]
    linear_combination sin_sq_add_cos_sq (2 * π * t)
  have hk : HasDerivAt ballFactor _ (axisSq p) :=
    (((hasDerivAt_id (axisSq p)).const_add 1).sqrt (by rw [hn]; norm_num)).inv
      (by simp only [id, hn]; norm_num)
  obtain ⟨D, hD, hDf, -⟩ := hasFDerivAt_squeezeSpace hk
  have hf : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) p := hasFDerivAt_snd
  have h : HasFDerivAt ballMapSpace _ p :=
    (((hD.fst.fst.const_mul (1 / 20)).const_add 3).prodMk
      ((hf.sub_const (1 / 2)).const_mul (1 / 20)).neg).prodMk
      ((hD.fst.snd.const_mul (1 / 20)).const_add (1 / 2))
  rw [h.fderiv]
  congr 1
  · have hb : ballFactor (axisSq p) = (√2)⁻¹ := by rw [hn, ballFactor]; norm_num
    simp only [ballMapSpace, squeezeSpace, hb]
    simp [meridianShape, spotRadius, hp, planeToSpace, PlanarCircle.circleCurve, PlanarCircle.half]
    constructor <;> ring
  · simp [hDf, meridianFrame]

/-- **The lowest meridian is a trivial circle.** -/
theorem collarSkein_mul_x₂ (w : SkeinAlgebra puncturedOrientation R A) :
    collarSkein R A (w * SkeinAlgebra.mk puncturedOrientation R A x₂.flatLift) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • collarSkein R A w := by
  induction w using SkeinAlgebra.induction_on with
  | h0 => simp only [zero_mul]; rw [LinearMap.map_zero, smul_zero]
  | hadd x y hx hy => rw [add_mul, map_add, map_add, hx, hy, smul_add]
  | hmk r L =>
  rw [smul_mul_assoc, map_smul, map_smul, smul_comm]
  refine congrArg (r • ·) ?_
  have hC := aboveLink_disjoint L
  have hm := isDiscSpaceLink_meridian (v := 0) (by simp)
  have h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((0, 2 * π * t), 1 / 4))
      fun _ t => (1 / 2 : ℝ) • shellOut (0, 2 * π * t) := by
    simpa only [meridianShape_zero] using hm
  have h' := isDiscSpaceLink_meridian (v := 1) (by simp)
  have hd := disjoint_image_of_mem_innerTube h
    (fun _ t => by rw [(meridianShape_zero t).1]; exact meridianShape_mem_innerTube (by simp) t) hC
  have hd' := disjoint_image_of_mem_innerTube h'
    (fun _ t => meridianShape_mem_innerTube (by simp) t) hC
  have hK : tangentMap torusModel torusModel puncturedInclusion '' x₂.flatLift.support =
      range fun t => framedPoint 1 (0, 2 * π * t) (1 / 2) := by
    rw [x₂, image_support_flatLift, flatLift_curve, support_angleLink, iUnion_fin_one]
    exact congrArg range (funext fun t => congrArg (framedPoint 1 · _) (by simp [mul_comm t]))
  rw [collarSkein_mul hK h hd,
    SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_meridian h h' _ hC hd hd')]
  have hfg : Disjoint (range ball)
      (range (collar ∘ (raise : punctured × openUnitInterval → _))) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
    exact collar_raise_notMem x (show (collar ∘ raise) x ∈ innerPart from hx ▸ ball_mem y)
  have key := congrArg (fun a => SkeinModule.union₂ R A contMDiff_ball ball_injective
    isOrientationPreserving_ball contMDiff_collar_raise collar_raise_injective
    isOrientationPreserving_collar_raise hfg a
    (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A L))
    (PlanarCircle.mk_circleKnot R A)
  simp only [map_smul, LinearMap.smul_apply, SkeinModule.union₂_mk] at key
  refine Eq.trans ?_ (key.trans (congrArg _ ?_))
  · refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map,
      IsDiscSpaceLink.support_link, iUnion_fin_one]
    refine congrArg (· ∪ _) ?_
    show _ = tangentMap PlanarCircle.planeModel discModel ball ''
      ⋃ _ : Fin 1, range (PlanarCircle.circleBand PlanarCircle.half)
    rw [iUnion_const, ← range_comp]
    exact congrArg range (funext fun t => (tangentMap_ball_circle t).symm)
  · rw [← mul_one (SkeinAlgebra.mk puncturedOrientation R A L), SkeinAlgebra.one_eq_mk,
      SkeinAlgebra.mk_mul_mk]
    refine (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
      (SkeinModule.map_mk ..).symm
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      FramedLink.support_map, FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map,
      show (FramedLink.emptyLink PlanarCircle.planeModel PlanarCircle.Space).support = ∅ by
        simp [FramedLink.support, FramedLink.emptyLink],
      show (FramedLink.emptyLink torusModel (punctured × openUnitInterval)).support = ∅ by
        simp [FramedLink.support, FramedLink.emptyLink],
      image_empty, image_empty, empty_union, union_empty, image_image]
    exact image_congr fun p _ => tangentMap_comp_at p (contMDiff_collar.mdifferentiableAt (by simp))
      (contMDiff_raise.mdifferentiableAt (by simp))

/-! ### The curves along the tube -/

/-- The thickened disc squeezed into the tube. -/
def tube : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc × openUnitInterval :=
  spaceMap discTubeMap

lemma mapsTo_discTubeMap : MapsTo discTubeMap discRegion discRegion := fun _ hp =>
  innerTube_subset (discTubeMap_mem hp)

lemma differentiableAt_discTubeMap : ∀ p ∈ discRegion, DifferentiableAt ℝ discTubeMap p :=
  fun _ hp => (contDiffOn_discTubeMap.contDiffAt (isOpen_discRegion.mem_nhds hp)).differentiableAt
    (by simp)

lemma contMDiff_tube : ContMDiff discModel discModel ∞ tube :=
  contMDiff_spaceMap contDiffOn_discTubeMap mapsTo_discTubeMap

lemma tube_injective : Injective tube := injective_spaceMap injOn_discTubeMap mapsTo_discTubeMap

lemma isOrientationPreserving_tube : IsOrientationPreserving (thickeningOrientation orientation)
    (thickeningOrientation orientation) tube :=
  isOrientationPreserving_spaceMap mapsTo_discTubeMap differentiableAt_discTubeMap fun p hp => by
    obtain ⟨D, hD, -, hT⟩ := hasFDerivAt_tubeMap (sub_mem_offAxis hp)
    rwa [fderiv_discTubeMap, hD.fderiv]

lemma disjoint_range_tube :
    Disjoint (range tube) (range (collar ∘ (raise : punctured × openUnitInterval → _))) := by
  rw [disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
  exact collar_raise_notMem x (show (collar ∘ raise) x ∈ innerPart from
    hx ▸ mem_image_of_mem _ (discTubeMap_mem (discToSpace_mem y)))

variable (R A) in
/-- The skeins of the disc squeezed into the tube, below a link in the upper half of the
collar. -/
def belowSkein (L : FramedLink torusModel (punctured × openUnitInterval)) :
    SkeinModule (thickeningOrientation orientation) R A →ₗ[R]
      SkeinModule (thickeningOrientation orientation) R A :=
  (SkeinModule.union₂ R A contMDiff_tube tube_injective isOrientationPreserving_tube
    contMDiff_collar_raise collar_raise_injective isOrientationPreserving_collar_raise
    disjoint_range_tube).flip (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A L)

/-- A round circle of radius `3` squeezed below a link is that circle beside it. -/
lemma belowSkein_round (L : FramedLink torusModel (punctured × openUnitInterval)) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (pa : Periodic a 1) (pb : Periodic b 1)
    (hne : ∀ t, a t ≠ 0 ∨ b t ≠ 0)
    (hd : Disjoint (isDiscSpaceLink_round ha hb pa pb hne).link.image (aboveLink L).image) :
    belowSkein R A L
        (SkeinModule.mk (thickeningOrientation orientation) R A
          (isDiscSpaceLink_round ha hb pa pb hne).link) =
      SkeinModule.mk (thickeningOrientation orientation) R A
        ((isDiscSpaceLink_round ha hb pa pb hne).link.union (aboveLink L) hd) := by
  have h₀ := isDiscSpaceLink_squeezed_start ha hb pa pb hne
  have hC := aboveLink_disjoint L
  have hd₀ := disjoint_image_of_mem_innerTube h₀
    (fun _ t => discTubeMap_mem ((isDiscSpaceLink_round ha hb pa pb hne).mem 0 t)) hC
  rw [belowSkein, LinearMap.flip_apply, SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
    (isIsotopic_squeezed_round ha hb pa pb hne h₀ _ _ hC hd₀ hd))
  rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map,
    IsDiscSpaceLink.support_link, IsDiscSpaceLink.support_link, image_iUnion]
  refine congrArg (· ∪ _) (iUnion_congr fun _ => ?_)
  rw [← range_comp]
  exact congrArg range (funext fun t => tangentMap_spaceMap mapsTo_discTubeMap
    differentiableAt_discTubeMap ((isDiscSpaceLink_round ha hb pa pb hne).mem 0 t) _)

lemma isDiscSpaceLink_roundVertical :
    IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame (fun _ => 0) fun _ => 1 :=
  isDiscSpaceLink_round contDiff_const contDiff_const (fun _ => rfl) (fun _ => rfl)
    fun _ => .inr one_ne_zero

lemma turning_ne_zero {e : ℝ} (he : e ≠ 0) (t : ℝ) :
    e * cos (2 * π * t) ≠ 0 ∨ sin (2 * π * t) ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not, mul_eq_zero, or_iff_right he] at h
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h.1, h.2] at this
  norm_num at this

lemma isDiscSpaceLink_roundTurning {e : ℝ} (he : e ≠ 0) :
    IsDiscSpaceLink (n := 1) (fun _ => roundPoint)
      fun _ => roundFrame (fun s => e * cos (2 * π * s)) fun s => sin (2 * π * s) :=
  isDiscSpaceLink_round (by fun_prop) (by fun_prop) (fun t => by simp only [cos_two_pi_mul_add_one])
    (fun t => by simp only [sin_two_pi_mul_add_one]) (turning_ne_zero he)

/-- The lowest longitude is the squeezed vertical circle. -/
lemma collarSkein_mul_longitude (L : FramedLink torusModel (punctured × openUnitInterval)) :
    collarSkein R A (SkeinAlgebra.mk puncturedOrientation R A L *
        SkeinAlgebra.mk puncturedOrientation R A x₁.flatLift) =
      belowSkein R A L (SkeinModule.mk (thickeningOrientation orientation) R A
        isDiscSpaceLink_roundVertical.link) := by
  have hC := aboveLink_disjoint L
  have hm := isDiscSpaceLink_longitude (r := 1 / 4) (c := 1 / 2) (v := 0) (by norm_num)
    (by norm_num) (by simp)
  have h : IsDiscSpaceLink (n := 1) (fun _ t => shellAngle ((2 * π * t, 0), 1 / 4))
      fun _ t => (1 / 2 : ℝ) • shellOut (2 * π * t, 0) := by
    have e1 := fun t => (longitudeShape_zero (1 / 4) t).1
    have e2 := fun t => (longitudeShape_zero (1 / 4) t).2 (1 / 2)
    simpa only [e1, e2] using hm
  have hr : (1 / 4 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := by norm_num
  have hd := disjoint_image_of_mem_innerTube h
    (fun _ t => by
      rw [(longitudeShape_zero (1 / 4) t).1]; exact longitudeShape_mem_innerTube hr (by simp) t) hC
  have hd' := disjoint_image_of_mem_innerTube isDiscSpaceLink_roundVertical
    (fun _ t => roundPoint_mem_innerTube t) hC
  have hK : tangentMap torusModel torusModel puncturedInclusion '' x₁.flatLift.support =
      range fun t => framedPoint 1 (2 * π * t, 0) (1 / 2) := by
    rw [x₁, image_support_flatLift, flatLift_curve, support_angleLink, iUnion_fin_one]
    exact congrArg range (funext fun t => congrArg (framedPoint 1 · _) (by simp [mul_comm t]))
  rw [collarSkein_mul hK h hd, SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_longitude
    ⟨hr.1, hr.2.le⟩ (by norm_num) h isDiscSpaceLink_roundVertical _ hC
    (fun v hv t => mem_image_of_mem _ (longitudeShape_mem_innerTube hr hv t)) hd hd')]
  exact (belowSkein_round (a := fun _ => 0) (b := fun _ => 1) L contDiff_const contDiff_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => .inr one_ne_zero) hd').symm

/-- The lowest diagonal is the squeezed circle with turning framing. -/
lemma collarSkein_mul_diagonal (e : ℤ) (he : (e : ℝ) = 1 ∨ (e : ℝ) = -1)
    (L : FramedLink torusModel (punctured × openUnitInterval)) :
    collarSkein R A (SkeinAlgebra.mk puncturedOrientation R A L *
        SkeinAlgebra.mk puncturedOrientation R A
          (restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
            (diagonalCurve_ne_puncture he)).flatLift) =
      belowSkein R A L (SkeinModule.mk (thickeningOrientation orientation) R A
        (isDiscSpaceLink_roundTurning (e := e) (by rcases he with h | h <;> simp [h])).link) := by
  have hC := aboveLink_disjoint L
  have he0 : (e : ℝ) ≠ 0 := by rcases he with h | h <;> simp [h]
  have hm := isDiscSpaceLink_diagonal (r := 1 / 4) (c := 1 / 2) (v := 0) he (by norm_num)
    (by norm_num) (by simp)
  have e1 := fun t => (diagonalShape_zero he (1 / 4) t).1
  have e2 := fun t => (diagonalShape_zero he (1 / 4) t).2 (1 / 2)
  have h : IsDiscSpaceLink (n := 1)
      (fun _ t => shellAngle ((2 * π * t, π + (e : ℝ) * (2 * π * t)), 1 / 4))
      fun _ t => (1 / 2 : ℝ) • shellOut (2 * π * t, π + (e : ℝ) * (2 * π * t)) := by
    simpa only [e1, e2] using hm
  have hr : (1 / 4 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) := by norm_num
  have hd := disjoint_image_of_mem_innerTube h
    (fun _ t => by rw [e1]; exact diagonalShape_mem_innerTube he hr (by simp) t) hC
  have hd' := disjoint_image_of_mem_innerTube (isDiscSpaceLink_roundTurning he0)
    (fun _ t => roundPoint_mem_innerTube t) hC
  have hK : tangentMap torusModel torusModel puncturedInclusion ''
      (restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
        (diagonalCurve_ne_puncture he)).flatLift.support =
      range fun t => framedPoint 1 (2 * π * t, π + (e : ℝ) * (2 * π * t)) (1 / 2) := by
    rw [image_support_flatLift, show ((1, Circle.exp π) : Torus) = angleMap 1 ((0, π) : ℝ × ℝ) by
      simp [angleMap], flatLift_curve_angleMap, support_angleLink, iUnion_fin_one]
    refine congrArg range (funext fun t => congrArg (framedPoint 1 · _) ?_)
    simp
    constructor <;> ring
  rw [collarSkein_mul hK h hd, SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_diagonal he
    ⟨hr.1, hr.2.le⟩ (by norm_num) h (isDiscSpaceLink_roundTurning he0) _ hC
    (fun v hv t => mem_image_of_mem _ (diagonalShape_mem_innerTube he hr hv t)) hd hd')]
  exact (belowSkein_round (a := fun s => (e : ℝ) * cos (2 * π * s))
    (b := fun s => sin (2 * π * s)) L (by fun_prop) (by fun_prop)
    (fun t => by simp only [cos_two_pi_mul_add_one])
    (fun t => by simp only [sin_two_pi_mul_add_one]) (turning_ne_zero he0) hd').symm

/-- If the turning circle is a multiple of the vertical one, so is the lowest diagonal of the
lowest longitude. -/
theorem collarSkein_mul_diagonal_eq (e : ℤ) (he : (e : ℝ) = 1 ∨ (e : ℝ) = -1) {k : R}
    (hk : SkeinModule.mk (thickeningOrientation orientation) R A
        (isDiscSpaceLink_roundTurning (e := e) (by rcases he with h | h <;> simp [h])).link =
      k • SkeinModule.mk (thickeningOrientation orientation) R A
        isDiscSpaceLink_roundVertical.link)
    (w : SkeinAlgebra puncturedOrientation R A) :
    collarSkein R A (w * SkeinAlgebra.mk puncturedOrientation R A
        (restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
          (diagonalCurve_ne_puncture he)).flatLift) =
      k • collarSkein R A (w * SkeinAlgebra.mk puncturedOrientation R A x₁.flatLift) := by
  induction w using SkeinAlgebra.induction_on with
  | h0 => simp only [zero_mul]; rw [LinearMap.map_zero, smul_zero]
  | hadd x y hx hy => rw [add_mul, add_mul, map_add, map_add, hx, hy, smul_add]
  | hmk r L =>
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, collarSkein_mul_longitude,
    collarSkein_mul_diagonal e he, hk, map_smul, smul_comm]

end Canon.Skein.TwicePuncturedDisc

end

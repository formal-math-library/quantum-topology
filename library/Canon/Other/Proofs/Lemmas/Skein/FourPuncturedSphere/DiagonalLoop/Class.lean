import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Coordinates
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CrossingTurn.Class

/-!
# The class of the diagonal loop in the upper handlebody

The loop at a small height round the ends `(-1, -1)` and `(1, 1)`, framed towards larger heights,
is in the thickened twice-punctured disc the figure eight with one negative turn of its framing.
So its class is `-A⁻⁴ y - A⁻² x₁ x₂`, with `y` the outer loop and `x₁`, `x₂` the inner ones.

## Main results

* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.isDiscSpaceLink_diagonalPoint`
* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.mk_diagonalLoop`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Module
open Canon.Skein.Closure (sn cn sn_add_one cn_add_one contDiff_sn contDiff_cn sn_sq_add_cn_sq
  exists_eq_add_int)
open Canon.PlatModel (handlebodyCoord)

namespace Canon.Skein.TwicePuncturedDisc.DiagonalLoop

private abbrev Pt := (ℝ × ℝ) × ℝ

variable {ε : ℝ}

/-- The loop in coordinates, framed towards larger heights, is a link. -/
theorem isDiscSpaceLink_diagonalPoint (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) :
    IsDiscSpaceLink (n := 1) (fun _ t => handlebodyCoord (diagonalPoint ε t))
      fun _ t => fderiv ℝ handlebodyCoord (diagonalPoint ε t) (EuclideanSpace.single 2 1) := by
  simp only [handlebodyCoord_diagonalPoint hε]
  exact (isStage_first ⟨hε.1, hε.2.le⟩ (left_mem_Icc.2 zero_le_one)).isDiscSpaceLink

lemma axisSq_eightStage (t : ℝ) :
    axisSq (eightStage t) = (1 - cn t ^ 2) * (9 + 4 * cn t ^ 2) := by
  simp only [axisSq, eightStage, stagePt]
  linear_combination (9 + 4 * cn t ^ 2) * sn_sq_add_cn_sq t

lemma shrinkSpace_eightStage_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    shrinkSpace l (eightStage t) ∈ discRegion := by
  have hC := sn_sq_add_cn_sq t
  have hn := axisSq_nonneg (eightStage t)
  have hn13 : axisSq (eightStage t) ≤ 13 := by rw [axisSq_eightStage]; nlinarith
  set n := axisSq (eightStage t) with hn'
  have h3 : 0 < 3 + n := by linarith
  have hs := sqrt_pos.2 h3
  have h1 : 1 ≤ 4 / √(3 + n) := by
    rw [one_le_div hs, sqrt_le_iff]
    constructor <;> linarith
  have hm : 1 ≤ radialFactor l n ∧ radialFactor l n ≤ 4 / √(3 + n) := by
    rw [radialFactor]
    constructor <;> nlinarith [hl.1, hl.2]
  have hsq : radialFactor l n ^ 2 * n < 16 := by
    calc radialFactor l n ^ 2 * n ≤ (4 / √(3 + n)) ^ 2 * n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hm.1]) hm.2 2) hn
      _ < 16 := by
          rw [div_pow, sq_sqrt h3.le, div_mul_eq_mul_div, div_lt_iff₀ h3]
          linarith
  have key : ∀ s : ℝ, s ^ 2 = 4 → ¬(radialFactor l n • (eightStage t).1 = (s, 0)) :=
      fun s hs2 h => by
    simp only [eightStage, stagePt, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_eq_zero,
      (show radialFactor l n ≠ 0 by linarith [hm.1]), false_or, OfNat.ofNat_ne_zero] at h
    obtain ⟨hu, hS | hS⟩ := h
    · simp only [hS, mul_zero, add_zero] at hu
      rw [← hu] at hs2
      norm_num at hs2
    · rw [hS] at hC hu
      simp only [mul_zero, zero_add] at hu
      have : s ^ 2 = 9 * radialFactor l n ^ 2 := by
        rw [← hu]; linear_combination (9 * radialFactor l n ^ 2) * hC
      nlinarith [hm.1]
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, key 2 (by norm_num), key (-2) (by norm_num)⟩,
    linearHeight_mem t⟩
  refine lt_of_eq_of_lt ?_ hsq
  simp only [shrinkSpace, squeezeSpace, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hn']
  rw [hn', axisSq]
  ring

/-- The figure eight with a framing independent of its velocity, at any radial stage. -/
lemma isDiscSpaceLink_eight {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {F : ℝ → Pt}
    (hF : ContDiff ℝ ∞ F) (hFp : Periodic F 1)
    (hind : ∀ t, LinearIndependent ℝ ![deriv eightStage t, F t]) :
    IsDiscSpaceLink (n := 1) (fun _ t => shrinkSpace l (eightStage t))
      fun _ t => fderiv ℝ (shrinkSpace l) (eightStage t) (F t) := by
  have hE : ContDiff ℝ ∞ eightStage := (isStage_turn (right_mem_Icc.2 zero_le_one)).smooth
  obtain ⟨hV, hW⟩ := contDiff_shrink_comp (contDiff_const (c := l)) hE hF
  have hper : Periodic eightStage 1 := (isStage_turn (right_mem_Icc.2 zero_le_one)).periodic
  refine ⟨fun _ => hV, fun _ => hW, fun _ t => shrinkSpace_eightStage_mem hl t,
    fun _ t => congrArg (shrinkSpace l) (hper t), fun _ t => ?_,
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · show fderiv ℝ (shrinkSpace l) (eightStage (t + 1)) (F (t + 1)) = _
    rw [hper t, hFp t]
  · have hz : linearHeight s = linearHeight t := congrArg Prod.snd h
    have hc : cn s = cn t := by simp only [linearHeight] at hz; linarith
    have hn : axisSq (eightStage s) = axisSq (eightStage t) := by
      rw [axisSq_eightStage, axisSq_eightStage, hc]
    have hu := congrArg (fun p : Pt => p.1.1) h
    simp only [shrinkSpace, squeezeSpace, hn, Prod.smul_fst, smul_eq_mul] at hu
    simp only [eightStage, stagePt, zero_mul, zero_add] at hu
    have := mul_left_cancel₀ (radialFactor_pos hl (axisSq_nonneg _)).1.ne' hu
    exact exists_eq_add_int (mul_left_cancel₀ three_ne_zero this) hc
  · have hd : HasFDerivAt (shrinkSpace l) (fderiv ℝ (shrinkSpace l) (eightStage t))
        (eightStage t) :=
      (((contDiff_shrinkSpace.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) _).hasFDerivAt
    have e : deriv (fun u => shrinkSpace l (eightStage u)) t =
        fderiv ℝ (shrinkSpace l) (eightStage t) (deriv eightStage t) :=
      (hd.comp_hasDerivAt t (hE.differentiable (by simp) t).hasDerivAt).deriv
    rw [e]
    exact independent_map (injective_fderiv_shrinkSpace hl _) (hind t)

lemma fderiv_shrinkSpace_one (p f : Pt) : fderiv ℝ (shrinkSpace 1) p f = f := by
  rw [show shrinkSpace 1 = id from funext shrinkSpace_one, fderiv_id]
  rfl

/-- The vertically framed figure eight in space coordinates. -/
lemma isDiscSpaceLink_upright : IsDiscSpaceLink (n := 1) (fun _ => eightStage)
    fun _ _ => ((0, 0), 1) := by
  have h := isDiscSpaceLink_eight (right_mem_Icc.2 zero_le_one) (F := fun _ => ((0, 0), 1))
    contDiff_const (fun _ => rfl) fun t => by
      rw [(hasDerivAt_eightStage t).deriv]
      refine independent_of_cross ?_ (.inr ⟨rfl, one_ne_zero⟩)
      intro h
      have hC := sn_sq_add_cn_sq t
      simp only [Prod.mk_eq_zero, mul_eq_zero, pi_ne_zero, OfNat.ofNat_ne_zero, false_or] at h
      rw [h.1] at hC h
      norm_num at h hC
      rcases hC with e | e <;> rw [h] at e <;> norm_num at e
  simpa only [shrinkSpace_one, fderiv_shrinkSpace_one] using h

/-- The horizontal normal to the right of the figure eight. -/
def rightNormal (t : ℝ) : Pt := ((2 * (cn t ^ 2 - sn t ^ 2), -(3 * cn t)), 0)

lemma triple_rightNormal_pos (t : ℝ) :
    0 < TwicePuncturedDisc.triple (deriv eightStage t) ((0, 0), 1) (rightNormal t) := by
  rw [(hasDerivAt_eightStage t).deriv]
  simp only [TwicePuncturedDisc.triple, rightNormal]
  have hC := sn_sq_add_cn_sq t
  have : 0 < π * (18 * cn t ^ 2 + 8 * (cn t ^ 2 - sn t ^ 2) ^ 2) := by
    refine mul_pos pi_pos ?_
    rcases eq_or_ne (cn t) 0 with h | h
    · rw [h] at hC ⊢
      nlinarith
    · positivity
  linarith

variable {R : Type*} [CommRing R] (A : Rˣ)

lemma mk_upright : SkeinModule.mk (thickeningOrientation orientation) R A
    isDiscSpaceLink_upright.link =
      SkeinModule.mk (thickeningOrientation orientation) R A figureEight := by
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  have h : ∀ t, spaceFramed (eightStage t) ((0, 0), 1) =
      bandLongitude discModel (eightBand (1 / 4) (by norm_num)) 0 t := fun t => by
    have hm : eightStage t ∈ discRegion := isDiscSpaceLink_upright.mem 0 t
    rw [show (((0, 0), 1) : Pt) = (0, 1) from rfl, spaceFramed_vertical hm]
    refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_)
      (heq_of_eq (mfderiv_eightBand_vertical _ _ t).symm)
    · refine Subtype.ext ((coe_toDisc hm.1).trans ?_)
      show (eightStage t).1 = eightPoint t
      simp [eightStage, stagePt, eightPoint, sn, cn, sin_two_mul]
    · refine Subtype.ext ((Skein.Torus.coe_toHeight hm.2).trans ?_)
      show linearHeight t = eightHeight (1 / 4) (t, 0)
      simp [linearHeight, eightHeight, cn]
      ring
  rw [IsDiscSpaceLink.support_link]
  ext x
  simp only [FramedLink.support, figureEight, eightKnot, IsSmoothBand.longitudes, mem_iUnion,
    mem_range, h]

/-- The framing that turns once is one negative turn of the vertical one. -/
lemma mk_turned (hturn : IsDiscSpaceLink (n := 1) (fun _ => eightStage)
    fun _ => turnFraming 1) :
    SkeinModule.mk (thickeningOrientation orientation) R A hturn.link =
      (-(↑A⁻¹ : R) ^ 3) •
        SkeinModule.mk (thickeningOrientation orientation) R A figureEight := by
  set hV := isDiscSpaceLink_upright
  set L := hV.link with hL
  let i : Fin L.numComponents := (0 : Fin 1)
  let U : ℝ → TangentBundle discModel (twicePuncturedDisc × openUnitInterval) := fun t =>
    spaceFramed (eightStage t) (rightNormal t)
  have hmem : ∀ t, eightStage t ∈ discRegion := fun t => hV.mem 0 t
  have hid : ∀ (t : ℝ) (v : Pt),
      (modelVec (I := discModel) (spaceFramed (eightStage t) v).2 : Pt) = v :=
    fun t v => DFunLike.congr_fun (differential_spaceToDisc (hmem t)) v
  have hvel : ∀ t, (modelVec (I := discModel)
      (curveVelocity discModel (fun s => (L.band i s).proj) t) : Pt) = deriv eightStage t :=
    fun t => by
    show mfderiv 𝓘(ℝ) discModel (spaceToDisc ∘ eightStage) t (1 : ℝ) = _
    rw [mfderiv_comp t (mdifferentiableAt_spaceToDisc (hmem t))
      ((hV.smooth 0).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (DFunLike.congr_fun (differential_spaceToDisc (hmem t)) _).trans ?_
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := eightStage) (x := t)
  have hN : ContDiff ℝ ∞ rightNormal :=
    ((contDiff_const.mul ((contDiff_cn.pow 2).sub (contDiff_sn.pow 2))).prodMk
      (contDiff_const.mul contDiff_cn).neg).prodMk contDiff_const
  have hu : IsNormalField L i U := by
    refine ⟨contMDiff_spaceFramed (hV.smooth 0) hN hmem, fun t => ?_, fun t => rfl, fun t => ?_⟩
    · show spaceFramed _ _ = spaceFramed _ _
      rw [hV.periodic 0 t]
      simp [rightNormal, sn_add_one, cn_add_one]
    · show LinearIndependent ℝ (M := Pt) ![modelVec (I := discModel)
          (curveVelocity discModel (fun s => (L.band i s).proj) t),
        modelVec (I := discModel) (spaceFramed (eightStage t) ((0, 0), 1)).2,
        modelVec (I := discModel) (spaceFramed (eightStage t) (rightNormal t)).2]
      rw [hvel t, hid t, hid t]
      have hp := CrossingTurn.isPositiveFrame_of_triple_pos (by simp) (triple_rightNormal_pos t)
      obtain ⟨f, -, -, hf⟩ := hp
      exact (linearIndependent_triple_iff _).1
        (Classical.byContradiction fun hdep => hf.ne' (f.map_linearDependent _ hdep))
  have hpos : IsPositiveFrame ((thickeningOrientation orientation).orient (L.band i 0).proj)
      (Skein.triple (show finrank ℝ Pt = 3 by simp)
        (curveVelocity discModel (fun s => (L.band i s).proj) 0 : Pt)
        ((L.band i 0).2 : Pt) ((U 0).2 : Pt)) := by
    rw [discOrientation_orient]
    show IsPositiveFrame spaceOrientation (Skein.triple _
      (modelVec (I := discModel) (curveVelocity discModel (fun s => (L.band i s).proj) 0))
      (modelVec (I := discModel) (spaceFramed (eightStage 0) ((0, 0), 1)).2)
      (modelVec (I := discModel) (spaceFramed (eightStage 0) (rightNormal 0)).2))
    rw [hvel, hid, hid]
    exact CrossingTurn.isPositiveFrame_of_triple_pos _ (triple_rightNormal_pos 0)
  have h₀ : IsAngle (fun _ => (0 : ℝ)) ((-1 : ℤ) + 1) := ⟨contDiff_const, fun t => by simp⟩
  have h₁ : IsAngle (fun t => π - 2 * π * t) (-1) :=
    ⟨contDiff_const.sub (contDiff_const.mul contDiff_id), fun t => by push_cast; ring⟩
  have key := mk_rotatedLink_add_one (thickeningOrientation orientation) R (A := A) (by simp) hu
    (BoundarylessManifold.isInteriorPoint' (I := discModel) _) hpos h₁ h₀
  have hrot : ∀ (θ : ℝ → ℝ) (t : ℝ), rotatedPoint (L.band i t) (U t) (θ t) =
      spaceFramed (eightStage t) (cos (θ t) • ((0, 0), 1) + sin (θ t) • rightNormal t) :=
    fun θ t => by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show cos (θ t) • differential spaceModel discModel spaceToDisc (eightStage t) ((0, 0), 1) +
          sin (θ t) • differential spaceModel discModel spaceToDisc (eightStage t) (rightNormal t) =
        differential spaceModel discModel spaceToDisc (eightStage t) _
      rw [← map_smul, ← map_smul, ← map_add]
  have e₀ : SkeinModule.mk (thickeningOrientation orientation) R A (rotatedLink hu h₀) =
      SkeinModule.mk (thickeningOrientation orientation) R A L := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    show spaceFramed _ _ = Function.update L.band i (fun t => rotatedPoint (L.band i t) (U t) 0) i t
    rw [Function.update_self, hrot (fun _ => 0)]
    congr 1
    simp
  have e₁ : SkeinModule.mk (thickeningOrientation orientation) R A hturn.link =
      SkeinModule.mk (thickeningOrientation orientation) R A (rotatedLink hu h₁) := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    show Function.update L.band i (fun t => rotatedPoint (L.band i t) (U t) (π - 2 * π * t)) i t =
      spaceFramed (eightStage t) (turnFraming 1 t)
    rw [Function.update_self, hrot (fun t => π - 2 * π * t)]
    congr 1
    simp only [cos_pi_sub, sin_pi_sub, rightNormal, turnFraming, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk]
    simp only [cn, sn, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
  rw [e₁, ← mk_upright, ← hL, ← e₀, key, smul_smul,
    show -(↑A⁻¹ : R) ^ 3 * -(A : R) ^ 3 = ((↑A⁻¹ : R) * A) ^ 3 by ring, Units.inv_mul, one_pow,
    one_smul]

/-- The loop round the ends `(-1, -1)` and `(1, 1)` at a small height, framed upwards, is
`-A⁻⁴` times the outer loop less `A⁻²` times the two inner ones. -/
theorem mk_diagonalLoop (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) :
    SkeinAlgebra.mk orientation R A (isDiscSpaceLink_diagonalPoint hε).link =
      (-(↑A⁻¹ : R) ^ 4) • SkeinAlgebra.mk orientation R A loopOuter.flatLift +
        (-(↑A⁻¹ : R) ^ 2) • (SkeinAlgebra.mk orientation R A loopLeft.flatLift *
          SkeinAlgebra.mk orientation R A loopRight.flatLift) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hε' : ε ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hε.1, hε.2.le⟩
  obtain ⟨hw, hz, hf⟩ := contDiff_first hε.1.ne'
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => cn q.2 := contDiff_cn.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => sn q.2 := contDiff_sn.comp contDiff_snd
  have hlin : ContDiff ℝ ∞ fun q : ℝ × ℝ => linearHeight q.2 :=
    contDiff_const.add (hc.div_const 4)
  have hsq : ContDiff ℝ ∞ fun q : ℝ × ℝ => squareShift q.2 :=
    (contDiff_const.mul (hc.pow 2)).sub contDiff_const
  have hlev : ContDiff ℝ ∞ fun q : ℝ × ℝ => levelFraming q.2 :=
    contDiff_levelFraming.comp contDiff_snd
  have s₁ := IsStage.isIsotopic (isStage_first hε' h01) (isStage_first hε' h11) (firstCurve ε)
    (firstFraming ε) ((((contDiff_const.mul hc).add (contDiff_const.mul hs)).prodMk hw).prodMk hz)
    hf (fun l hl => isStage_first hε' hl) (fun t => ⟨rfl, rfl⟩) fun t => ⟨rfl, rfl⟩
  have s₂ := IsStage.isIsotopic (isStage_first hε' h11) (isStage_widen h11)
    (fun l => stagePt (5 / 4) (1 / 2 + 5 / 2 * l) squareShift linearHeight) (fun _ => levelFraming)
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => (((5 / 4 : ℝ) * cn q.2 + (1 / 2 + 5 / 2 * q.1) * sn q.2,
        squareShift q.2), linearHeight q.2) from (((contDiff_const.mul hc).add
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul hs)).prodMk hsq).prodMk hlin)
    hlev (fun l hl => isStage_widen hl)
    (fun t => ⟨by simp [stagePt, firstCurve, firstW, firstHeight],
      by simp [levelFraming, firstFraming]⟩) fun t => ⟨rfl, rfl⟩
  have s₃ := IsStage.isIsotopic (isStage_widen h11) (isStage_straighten h11)
    (fun l => stagePt (5 / 4 * (1 - l)) 3
      (fun t => (1 - l) * squareShift t + l * (2 * sn t * cn t)) linearHeight)
    (fun _ => levelFraming)
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => (((5 / 4 : ℝ) * (1 - q.1) * cn q.2 + 3 * sn q.2,
        (1 - q.1) * squareShift q.2 + q.1 * (2 * sn q.2 * cn q.2)), linearHeight q.2) from
      (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).mul hc |>.add
      (contDiff_const.mul hs)).prodMk (((contDiff_const.sub contDiff_fst).mul hsq).add
        (contDiff_fst.mul ((contDiff_const.mul hs).mul hc)))).prodMk hlin)
    hlev (fun l hl => isStage_straighten hl)
    (fun t => ⟨by simp [stagePt]; norm_num, rfl⟩) fun t => ⟨rfl, rfl⟩
  have s₄ := IsStage.isIsotopic (isStage_straighten h11) (isStage_turn h11)
    (fun _ => eightStage) turnFraming ((isStage_turn h11).smooth.comp contDiff_snd)
    contDiff_turnFraming (fun l hl => isStage_turn hl)
    (fun t => ⟨by simp [eightStage, stagePt], by simp [turnFraming, levelFraming]⟩)
    fun t => ⟨rfl, rfl⟩
  have hind := (isStage_turn h11).independent
  have hfam : ∀ l ∈ Icc (0 : ℝ) 1, IsDiscSpaceLink (n := 1)
      (fun _ t => shrinkSpace l (eightStage t))
      fun _ t => fderiv ℝ (shrinkSpace l) (eightStage t) (turnFraming 1 t) := fun l hl =>
    isDiscSpaceLink_eight hl (isStage_turn h11).smooth_framing
      (isStage_turn h11).periodic_framing hind
  have hturn : IsDiscSpaceLink (n := 1) (fun _ => eightStage) fun _ => turnFraming 1 := by
    simpa only [shrinkSpace_one, fderiv_shrinkSpace_one] using hfam 1 h11
  obtain ⟨hW, hH⟩ := contDiff_shrink_comp (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
    ((isStage_turn h11).smooth.comp contDiff_snd)
    ((isStage_turn h11).smooth_framing.comp contDiff_snd)
  have s₅ := (isStage_turn h11).isDiscSpaceLink.isIsotopic hturn
    (fun _ q => shrinkSpace q.1 (eightStage q.2))
    (fun _ q => fderiv ℝ (shrinkSpace q.1) (eightStage q.2) (turnFraming 1 q.2)) (fun _ => hW)
    (fun _ => hH) hfam (fun _ t => ⟨rfl, rfl⟩)
    fun _ t => ⟨shrinkSpace_one _, fderiv_shrinkSpace_one _ _⟩
  have start : (isDiscSpaceLink_diagonalPoint hε).link.IsIsotopic (isStage_first hε' h01).link :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => by
      show spaceFramed _ _ = spaceFramed _ _
      obtain ⟨e1, e2⟩ := handlebodyCoord_diagonalPoint hε t
      simp only [e1, e2]
  have hiso : (isDiscSpaceLink_diagonalPoint hε).link.IsIsotopic hturn.link :=
    .trans _ _ _ start (.trans _ _ _ s₁ (.trans _ _ _ s₂
    (.trans _ _ _ s₃ (.trans _ _ _ s₄ s₅))))
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hiso]
  refine (mk_turned A hturn).trans ?_
  show (-(↑A⁻¹ : R) ^ 3) • SkeinAlgebra.mk orientation R A figureEight = _
  rw [mk_figureEight, smul_add, smul_smul, smul_smul, add_comm]
  congr 2
  · ring
  · rw [show -(↑A⁻¹ : R) ^ 3 * A = -(↑A⁻¹ : R) ^ 2 * ((↑A⁻¹ : R) * A) by ring, Units.inv_mul,
      mul_one]

end Canon.Skein.TwicePuncturedDisc.DiagonalLoop

end

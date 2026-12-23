import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Cap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The circle round the middle of an arch is a meridian

In the coordinates of its plane the arch is the graph of its height, and a small copy of space
about its middle, with the arch as axis, has the standard circle round the arch as its unit circle.

## Main results

* `Canon.DecoratedSurface.IsFingerPlanes.exists_meridianLoop_circle`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Arch

open SegmentMeridian (squeeze squeeze_apply planeLine planeLine_apply)

/-- The radius of the squeezed plane: its unit circle has the radius `1 / 6`. -/
private def width : ℝ := Real.sqrt 2 / 6

private lemma width_pos : 0 < width := div_pos (Real.sqrt_pos.2 two_pos) (by norm_num)

private lemma width_le : width ≤ 1 / 4 := by
  have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [width]
  linarith

/-- The short piece of the middle of an arch. -/
private def middleParam (z : ℝ) : ℝ := Real.arctan z / 16

private lemma abs_middleParam_lt (z : ℝ) : |middleParam z| < 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two z
  have h2 := Real.neg_pi_div_two_lt_arctan z
  have h3 := Real.pi_le_four
  rw [middleParam, abs_lt]
  constructor <;> linarith

/-- A copy of space about the middle of the arch, in the coordinates of the plane. -/
private def middleChart (x : E3) : E2 × ℝ :=
  (!₂[squeeze width !₂[x 0, x 1] 0, middleParam (x 2)],
    height (middleParam (x 2)) - squeeze width !₂[x 0, x 1] 1)

private lemma abs_squeeze_lt (x : E2) (j : Fin 2) : |squeeze width x j| < 1 / 4 :=
  calc |squeeze width x j| ≤ ‖squeeze width x‖ := by
        simpa using PiLp.norm_apply_le (squeeze width x) j
    _ < width := mem_ball_zero_iff.1 (SegmentMeridian.squeeze_mem_ball width_pos x)
    _ ≤ 1 / 4 := width_le

private lemma snd_middleChart_mem (x : E3) : (middleChart x).2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := abs_lt.1 (abs_squeeze_lt !₂[x 0, x 1] 1)
  have h2 := abs_lt.1 (abs_middleParam_lt (x 2))
  have h3 := height_le_half (middleParam (x 2))
  show height (middleParam (x 2)) - squeeze width !₂[x 0, x 1] 1 ∈ Ioo (0 : ℝ) 1
  constructor
  · rw [height]; nlinarith
  · linarith

private lemma injective_middleChart : Injective middleChart := fun x y h ↦ by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [middleChart] at h1 h2
  have hρ : middleParam (x 2) = middleParam (y 2) := by
    simpa using congrArg (fun v : E2 ↦ v 1) h1
  have hz : x 2 = y 2 := Real.arctan_injective (by simpa [middleParam] using hρ)
  have hq : squeeze width !₂[x 0, x 1] = squeeze width !₂[y 0, y 1] := by
    ext j
    fin_cases j
    · simpa using congrArg (fun v : E2 ↦ v 0) h1
    · simp only [hρ] at h2
      simpa using h2
  have hxy := SegmentMeridian.injective_squeeze width_pos.ne' hq
  have e0 := congrArg (fun v : E2 ↦ v 0) hxy
  have e1 := congrArg (fun v : E2 ↦ v 1) hxy
  ext j
  fin_cases j <;> simp at e0 e1 hz ⊢ <;> assumption

private lemma middleChart_mem_curve_iff (x : E3) :
    ((middleChart x).1, Set.projIcc 0 1 zero_le_one (middleChart x).2) ∈ curve ↔
      x 0 = 0 ∧ x 1 = 0 := by
  have hs := snd_middleChart_mem x
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  show ((middleChart x).1 0 = 0 ∧ (middleChart x).2 = height ((middleChart x).1 1)) ↔ _
  simp only [middleChart]
  have hne : width * (√(1 + ‖(!₂[x 0, x 1] : E2)‖ ^ 2))⁻¹ ≠ 0 :=
    mul_ne_zero width_pos.ne' (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  simp [squeeze_apply, hne]

/-- The axis of the chart runs along the arch. -/
private lemma middleChart_axis (z : ℝ) : middleChart !₂[0, 0, z] =
    (!₂[0, middleParam z], height (middleParam z)) := by
  have h0 : squeeze width (!₂[0, 0] : E2) = 0 := by
    rw [show (!₂[0, 0] : E2) = 0 by ext j; fin_cases j <;> simp, squeeze_apply, smul_zero]
  simp [middleChart, h0]

private lemma middleChart_circle (w : Circle) : middleChart !₂[(w : ℂ).re, (w : ℂ).im, 0] =
    ((circlePoint w).1, ((circlePoint w).2 : ℝ)) := by
  have hn : ‖(!₂[(w : ℂ).re, (w : ℂ).im] : E2)‖ = 1 := by
    have h := Circle.normSq_coe w
    rw [Complex.normSq_apply] at h
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pow_two, h]
  have hw : width * (√(1 + (1 : ℝ) ^ 2))⁻¹ = 1 / 6 := by
    norm_num [width]
    field_simp
  have hq : squeeze width (!₂[(w : ℂ).re, (w : ℂ).im] : E2) =
      (1 / 6 : ℝ) • !₂[(w : ℂ).re, (w : ℂ).im] := by
    rw [squeeze_apply, hn, hw]
  rw [coe_circlePoint]
  simp [middleChart, hq, middleParam, circlePoint, radius, height]

/-- The chart as a map of `E2 × ℝ`. -/
private def middleShear (p : E2 × ℝ) : E2 × ℝ :=
  (!₂[p.1 0, p.2], height p.2 - p.1 1)

private lemma isLocalDiffeomorph_middleShear :
    IsLocalDiffeomorph 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ, E2 × ℝ) ∞ middleShear := fun p ↦ by
  refine InvOn.isLocalDiffeomorphAt (g := fun q : E2 × ℝ ↦ (!₂[q.1 0, height (q.1 1) - q.2], q.1 1))
    (U := univ) (V := univ) ⟨fun q _ ↦ ?_, fun q _ ↦ ?_⟩ isOpen_univ isOpen_univ (mapsTo_univ _ _)
    (mapsTo_univ _ _) ?_ ?_ (mem_univ p)
  · refine Prod.ext ?_ (by simp [middleShear])
    ext j; fin_cases j <;> simp [middleShear]
  · refine Prod.ext ?_ (by simp [middleShear])
    ext j; fin_cases j <;> simp [middleShear]
  all_goals
    refine (contDiff_iff_contDiffAt.2 fun q ↦ ContDiffAt.prodMk ?_ ?_).contMDiff.contMDiffOn
    · exact contDiffAt_euclidean.2 fun j ↦ by fin_cases j <;> simp [height] <;> fun_prop
    · simp only [height]; fun_prop

private lemma isLocalDiffeomorph_middleParam :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ middleParam := fun z ↦ by
  have hd : HasDerivAt middleParam (1 / (1 + z ^ 2) / 16) z :=
    (Real.hasDerivAt_arctan z).div_const 16
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    ((Real.contDiff_arctan.div_const 16).contMDiff.contMDiffOn) (mem_univ z) ?_
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  have hne : (1 / (1 + z ^ 2) / 16 : ℝ) ≠ 0 := by positivity
  have hb := (ContinuousLinearEquiv.smulLeft (M₁ := ℝ) (R₁ := ℝ) (Units.mk0 _ hne)).bijective
  show Bijective
    ((ContinuousLinearMap.toSpanSingleton ℝ (1 / (1 + z ^ 2) / 16 : ℝ) : ℝ →L[ℝ] ℝ) : ℝ → ℝ)
  convert hb using 1
  funext x
  simp [mul_comm]

/-- Cutting space into the plane and the line. -/
private def splitSpace : E3 ≃L[ℝ] E2 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (!₂[x 0, x 1], x 2)
      map_add' := fun x y ↦ Prod.ext (by ext j; fin_cases j <;> simp) rfl
      map_smul' := fun c x ↦ Prod.ext (by ext j; fin_cases j <;> simp) rfl
      invFun := fun p ↦ !₂[p.1 0, p.1 1, p.2]
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp
      right_inv := fun p ↦ Prod.ext (by ext j; fin_cases j <;> simp) rfl }

private lemma middleChart_eq :
    middleChart = middleShear ∘ Prod.map (squeeze width) middleParam ∘ splitSpace := by
  funext x
  rfl

private lemma isLocalDiffeomorph_middleChart :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, E2 × ℝ) ∞ middleChart := fun x ↦ by
  rw [middleChart_eq]
  have h1 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, E2 × ℝ) ∞ splitSpace x :=
    splitSpace.toDiffeomorph.isLocalDiffeomorph x
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E2 × ℝ) 𝓘(ℝ, E2 × ℝ) ∞
      (Prod.map (squeeze width) middleParam) (splitSpace x) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (SegmentMeridian.isLocalDiffeomorph_squeeze width_pos.ne' _).prodMap
      (isLocalDiffeomorph_middleParam _)
  exact (h1.comp _ _ h2).comp _ _ (isLocalDiffeomorph_middleShear _)

private lemma det_middleChart :
    0 < LinearMap.det (planeLine.toLinearMap ∘ₗ (fderiv ℝ middleChart 0).toLinearMap) := by
  have hq : HasFDerivAt (fun x : E3 ↦ squeeze width (splitSpace x).1)
      ((width • ContinuousLinearMap.id ℝ E2).comp
        ((ContinuousLinearMap.fst ℝ E2 ℝ).comp splitSpace.toContinuousLinearMap)) 0 := by
    have hg : HasFDerivAt (fun x : E2 ↦ width * (√(1 + ‖x‖ ^ 2))⁻¹) (0 : E2 →L[ℝ] ℝ) 0 := by
      have h1 := ((hasFDerivAt_id (0 : E2)).norm_sq.const_add 1).sqrt (by simp)
      have h2 := ((hasDerivAt_inv (x := √(1 + ‖(0 : E2)‖ ^ 2))
        (by simp)).comp_hasFDerivAt (0 : E2) h1).const_mul width
      refine h2.congr_fderiv ?_
      ext v; simp
    have hd : HasFDerivAt (squeeze width) (width • ContinuousLinearMap.id ℝ E2) 0 := by
      rw [show squeeze width = fun x ↦ (width * (√(1 + ‖x‖ ^ 2))⁻¹) • x from
        funext (squeeze_apply width)]
      refine (hg.smul (hasFDerivAt_id 0)).congr_fderiv ?_
      ext v; simp
    exact HasFDerivAt.comp (g := squeeze width) (f := fun x : E3 ↦ (splitSpace x).1) (0 : E3)
      (by simpa using hd)
      ((ContinuousLinearMap.fst ℝ E2 ℝ).comp splitSpace.toContinuousLinearMap).hasFDerivAt
  have hρ : HasFDerivAt (fun x : E3 ↦ middleParam (x 2))
      ((1 / 16 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) 0 := by
    have h1 : HasDerivAt middleParam (1 / 16) ((0 : E3) 2) :=
      ((Real.hasDerivAt_arctan _).div_const 16).congr_deriv (by simp)
    exact h1.comp_hasFDerivAt (0 : E3) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hd : HasFDerivAt middleChart
      (fderiv ℝ middleChart 0) 0 := by
    have hl := (isLocalDiffeomorph_middleChart (0 : E3)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.1 hl).hasFDerivAt
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have hv : ∀ v : E3, fderiv ℝ middleChart 0 v =
      (!₂[width * v 0, v 2 / 16], -(width * v 1)) := fun v ↦ by
    have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (0 : E3) hq)
    have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (0 : E3) hq)
    have hh : HasDerivAt height 0 (middleParam ((0 : E3) 2)) := by
      unfold height
      exact (((hasDerivAt_id' _).pow 2).const_sub 1).div_const 2 |>.congr_deriv
        (by simp [middleParam])
    have hs := (hh.comp_hasFDerivAt (0 : E3) hρ).sub hb
    have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp (0 : E3) hd
    have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp (0 : E3) hd
    have hp2 := (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt.comp (0 : E3) hd
    have e0 := DFunLike.congr_fun (hp0.unique (ha.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [middleChart, splitSpace]))) v
    have e1 := DFunLike.congr_fun (hp1.unique (hρ.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [middleChart]))) v
    have e2 := DFunLike.congr_fun (hp2.unique (hs.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [middleChart, splitSpace]))) v
    simp [splitSpace] at e0 e1 e2
    refine Prod.ext ?_ e2
    ext j
    fin_cases j <;> simp [e0, e1, div_eq_inv_mul]
  simp [LinearMap.toMatrix_apply, hv,
    show ∀ q : E2 × ℝ, planeLine q = !₂[q.1 0, q.1 1, q.2] from
      fun q ↦ planeLine_apply q.1 q.2]
  nlinarith [width_pos]

end Arch

namespace DecoratedSurface

open SegmentMeridian (planeLine planeLine_apply)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {n : ℕ}
  {κ : Fin n → E2 → S.surface.carrier}

namespace IsFingerPlanes

/-- The standard circle round an arch is a meridian of it. -/
theorem exists_meridianLoop_circle (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)
    (i : Fin n) : ∃ γ : C(Circle, ↥(hκ.fingerGraph V).imageᶜ),
      IsMeridianLoop S.surface.cylinderOrientation (hκ.fingerGraph V).image
        ((hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inr i)))) (Icc 0 1) γ ∧
      ∀ w, (γ w : S.Tube) = Arch.planted κ i (Arch.circlePoint w) := by
  set K := (hκ.fingerGraph V).image
  have hK : K = Arch.obstacle S.points κ := hκ.image_fingerGraph V
  have hmem : ∀ p : E2 × Icc (0 : ℝ) 1, Arch.planted κ i p ∈ K ↔ p ∈ Arch.curve := fun p ↦ by
    rw [hK]
    exact Arch.planted_mem_obstacle hκ.isOpenEmbedding hκ.disjoint_points hκ.pairwise_disjoint
  let M : E3 → E2 × Icc (0 : ℝ) 1 := fun x ↦
    ((Arch.middleChart x).1, projIcc 0 1 zero_le_one (Arch.middleChart x).2)
  let φ : E3 → S.Tube := fun x ↦ Arch.planted κ i (M x)
  let γ : C(Circle, ↥Kᶜ) :=
    ⟨fun w ↦ ⟨Arch.planted κ i (Arch.circlePoint w),
      fun h ↦ Arch.circlePoint_notMem_curve w ((hmem _).1 h)⟩,
      ((Arch.isOpenEmbedding_planted hκ.isOpenEmbedding i).continuous.comp
        Arch.continuous_circlePoint).subtype_mk _⟩
  have hcirc : ∀ w : Circle, M !₂[(w : ℂ).re, (w : ℂ).im, 0] = Arch.circlePoint w := fun w ↦ by
    simp only [M, Arch.middleChart_circle]
    exact Prod.ext rfl (projIcc_val zero_le_one _)
  have hproj : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
      (Arch.middleChart x).2 := fun x ↦
    InvOn.isLocalDiffeomorphAt (g := Subtype.val) (U := Ioo (0 : ℝ) 1)
      (V := Subtype.val ⁻¹' Ioo (0 : ℝ) 1)
      ⟨fun z hz ↦ congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hz)),
        fun z _ ↦ projIcc_val _ z⟩ isOpen_Ioo (isOpen_Ioo.preimage continuous_subtype_val)
      (fun z hz ↦ by
        simp only [mem_preimage]
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
        exact hz)
      (fun z hz ↦ hz)
      ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).mono Ioo_subset_Icc_self)
      contMDiff_subtypeVal_Icc.contMDiffOn (Arch.snd_middleChart_mem x)
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ φ x := fun x ↦ by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ Arch.middleChart x := by
      have := Arch.isLocalDiffeomorph_middleChart x
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
      exact this
    exact (h1.comp _ _ (((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _).prodMap
      (hproj x))).comp _ _ ((hκ.isLocalDiffeomorph i _).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _))
  refine ⟨γ, ⟨φ, hloc, ?_, ?_, fun x ↦ (hmem (M x)).trans (Arch.middleChart_mem_curve_iff x),
    ⟨fun z ↦ (Arch.middleParam z + 1) / 2, fun a b hab ↦ ?_, ?_, fun z ↦ ⟨?_, ?_⟩⟩, fun w ↦ ?_⟩,
    fun w ↦ rfl⟩
  · intro x y h
    have hM : M x = M y :=
      (Arch.isOpenEmbedding_planted hκ.isOpenEmbedding i).injective h
    refine Arch.injective_middleChart (Prod.ext (by simpa [M] using congrArg Prod.fst hM) ?_)
    have h2 := congrArg (fun p : E2 × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) hM
    simpa [M, projIcc_of_mem _ (Ioo_subset_Icc_self (Arch.snd_middleChart_mem _))] using h2
  · refine fun x ↦ PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
      (fun y _ ↦ (hloc y).contMDiffAt.of_le (by simp))
      (fun y _ ↦ bijective_differential (hloc y) (by simp)) (mem_univ 0) ?_ (mem_univ x)
    obtain ⟨Kx, hKd, hKo⟩ := hκ.exists_coordinates i (M 0).1
    -- read in the coordinates of the plane and the line
    let R : S.Tube → E2 × ℝ := fun p ↦ (invFun (κ i) p.1, (p.2 : ℝ))
    have hRd : HasMFDerivAt (collarModel 2) 𝓘(ℝ, E2 × ℝ) R (φ 0)
        (Kx.prodMap (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2)) := by
      have hv : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2
          (differential (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (φ 0).2) :=
        (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero).hasMFDerivAt
      have hk : HasMFDerivAt (𝓡 2) (𝓡 2) (invFun (κ i)) (φ 0).1 Kx := hKd
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hk.comp (φ 0) (hasMFDerivAt_fst (φ 0))).prodMk
        (hv.comp (φ 0) (hasMFDerivAt_snd (φ 0)))
    have hcomp : R ∘ φ = Arch.middleChart := funext fun x ↦ Prod.ext
      (leftInverse_invFun (hκ.injective i) _)
      (congrArg Subtype.val
        (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (Arch.snd_middleChart_mem x))))
    have hD := (hRd.comp 0 ((hloc 0).mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [hcomp] at hD
    have hD' : HasFDerivAt Arch.middleChart _ (0 : E3) := hD.hasFDerivAt
    have hA : PreservesOrientation (fderiv ℝ Arch.middleChart 0).toLinearMap
        (euclideanOrientation 3) (prodOrientation (euclideanOrientation 2) realOrientation) := by
      have hP := Skein.preservesOrientation_plane_line one_pos planeLine.toLinearMap fun x t ↦ by
        simp [planeLine_apply]
      refine (preservesOrientation_or_neg
        (bijective_differential (Arch.isLocalDiffeomorph_middleChart (0 : E3)) (by simp) |>
          fun h ↦ by rwa [differential, mfderiv_eq_fderiv] at h) _ _).resolve_right fun hn ↦ ?_
      have h1 : PreservesOrientation (planeLine.toLinearMap ∘ₗ
          (fderiv ℝ Arch.middleChart 0).toLinearMap)
          (euclideanOrientation 3) (-euclideanOrientation 3) :=
        hn.comp (preservesOrientation_neg_iff.2 hP)
      exact ((preservesOrientation_self_iff_det_pos _ _).2 Arch.det_middleChart).not_neg h1
    refine PreservesOrientationAt.of_comp_left (g := R)
      (o'' := ManifoldOrientation.ofVectorSpace
        (prodOrientation (euclideanOrientation 2) realOrientation)) ?_ ?_
      hRd.mdifferentiableAt ((hloc 0).mdifferentiableAt (by simp))
    · show PreservesOrientation (differential (collarModel 2) 𝓘(ℝ, E2 × ℝ) R (φ 0)).toLinearMap _ _
      rw [differential, hRd.mfderiv]
      exact (show PreservesOrientation Kx.toLinearMap (S.surface.orientation.orient (φ 0).1)
        (euclideanOrientation 2) from hKo).prodMap (isOrientationPreserving_intervalVal _)
    · show PreservesOrientation (differential (𝓡 3) 𝓘(ℝ, E2 × ℝ) (R ∘ φ) 0).toLinearMap _ _
      rw [hcomp, differential, mfderiv_eq_fderiv]
      exact hA
  · have := Real.arctan_strictMono hab
    simp only [Arch.middleParam]
    linarith
  · exact (((Real.continuous_arctan.div_const 16).add continuous_const).div_const 2)
  · obtain ⟨h1, h2⟩ := abs_lt.1 (Arch.abs_middleParam_lt z)
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := abs_lt.1 (Arch.abs_middleParam_lt z)
    have ht : (Arch.middleParam z + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show (hκ.fingerGraph V).curve (Sum.inr (finSumFinEquiv (Sum.inr i)))
      ((Arch.middleParam z + 1) / 2) = (κ i (archPlace ((Arch.middleParam z + 1) / 2)),
        archTime ((Arch.middleParam z + 1) / 2)) from
      congrArg Bundle.TotalSpace.proj (congrFun (hκ.edge_arch i) _)]
    refine Prod.ext (congrArg (κ i) ?_) (Subtype.ext ?_)
    · simp only [Arch.middleChart_axis, archPlace]
      ext j; fin_cases j <;> simp; ring
    · show (projIcc (0 : ℝ) 1 zero_le_one (Arch.middleChart !₂[0, 0, z]).2 : ℝ) = _
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self (Arch.snd_middleChart_mem _)),
        coe_archTime_eq_height ht]
      show (Arch.middleChart !₂[0, 0, z]).2 = _
      rw [Arch.middleChart_axis]
      show Arch.height _ = _
      congr 1; ring
  · show Arch.planted κ i (Arch.circlePoint w) = φ _
    simp only [φ, hcirc]

end IsFingerPlanes

end DecoratedSurface

end Canon

end

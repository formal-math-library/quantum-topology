import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.CollarPlane
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.HorizontalLoop
import Canon.Other.Proofs.Skein.CurveLift

/-!
# The circle round two of the three punctures

The round circle about `-1/2` of radius `9/10` encloses the punctures `-1` and `0`. Its flat lift
goes, along the embedding of the thickened punctured plane in space, to a horizontal circle with
vertical framing strictly between the heights zero and one.

## Main definitions

* `Canon.FourPuncturedSphere.encirclingCurve`: the circle.

## Main results

* `Canon.FourPuncturedSphere.exists_link_unionMap_encircling`: the image of its skein in space.
-/

noncomputable section

open Set Function
open scoped Manifold Topology ContDiff

namespace Canon.FourPuncturedSphere

open QuantumRep Skein.PlanePicture
open Skein.Closure (sn cn contDiff_sn contDiff_cn sn_add_one cn_add_one hasDerivAt_sn hasDerivAt_cn
  sn_sq_add_cn_sq)

/-- The point at the parameter `t` of the circle about `-1/2` of radius `9/10`. -/
def encirclingPoint (t : ℝ) : ℂ := ⟨-(1 / 2) + 9 / 10 * cn t, 9 / 10 * sn t⟩

/-- The circle stays in the disc of radius `31 / 20`, away from the three points. -/
theorem encirclingPoint_bounds (t : ℝ) :
    ‖encirclingPoint t‖ ≤ 31 / 20 ∧ ∀ p ∈ points, 1 / 5 ≤ ‖encirclingPoint t - p‖ := by
  have h := sn_sq_add_cn_sq t
  have hc := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
    (show cn t * cn t ≤ 1 by nlinarith [sq_nonneg (sn t)]))
  refine ⟨?_, fun p hp => ?_⟩
  · rw [Complex.norm_def, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp [encirclingPoint, Complex.normSq_apply]
    nlinarith
  · rw [Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _)]
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [encirclingPoint, Complex.normSq_apply] <;> nlinarith

/-- The circle avoids the punctures. -/
theorem encirclingPoint_mem (t : ℝ) : encirclingPoint t ∈ puncturedOpens points := fun h => by
  have := (encirclingPoint_bounds t).2 _ (Finset.mem_coe.1 h)
  rw [sub_self, norm_zero] at this
  norm_num at this

/-- The push keeps the circle. -/
theorem pushOff_encirclingPoint (t : ℝ) : pushOff (encirclingPoint t) = encirclingPoint t :=
  pushOff_eq_self (encirclingPoint_bounds t).1 (encirclingPoint_bounds t).2

/-- The circle is smooth. -/
theorem contDiff_encirclingPoint : ContDiff ℝ ∞ encirclingPoint :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_cn)).prodMk (contDiff_const.mul contDiff_sn))

/-- The circle about `-1/2` of radius `9/10` as a simple closed curve of the punctured plane. -/
def encirclingCurve : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points) where
  toFun t := ⟨encirclingPoint t, encirclingPoint_mem t⟩
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (puncturedOpens points) _).1 contDiff_encirclingPoint.contMDiff
  periodic t := Subtype.ext (by simp [encirclingPoint, sn_add_one, cn_add_one])
  injective_mod s t h := by
    have h' := Complex.ext_iff.1 (congrArg Subtype.val h)
    simp [encirclingPoint] at h'
    exact Skein.Closure.exists_eq_add_int h'.2 h'.1
  immersion t h0 := by
    have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
        fun u => (⟨encirclingPoint u, encirclingPoint_mem u⟩ : puncturedOpens points) :=
      (ContMDiff.subtypeVal_comp_iff (puncturedOpens points) _).1 contDiff_encirclingPoint.contMDiff
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) encirclingPoint t (1 : ℝ) = (0 : ℂ) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val ∘ fun u =>
        (⟨encirclingPoint u, encirclingPoint_mem u⟩ : puncturedOpens points)) t (1 : ℝ) = 0
      rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))]
      exact (congrArg (fun v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (Subtype.val : puncturedOpens points → ℂ) _ v) h0).trans (ContinuousLinearMap.map_zero _)
    have h2 : HasDerivAt encirclingPoint
        ⟨9 / 10 * -(2 * Real.pi * sn t), 9 / 10 * (2 * Real.pi * cn t)⟩ t :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_cn t).const_mul (9 / 10)).const_add (-(1 / 2))).prodMk
          ((hasDerivAt_sn t).const_mul (9 / 10)))
    rw [mfderiv_eq_fderiv] at h1
    have h3 := h2.deriv.symm.trans (fderiv_apply_one_eq_deriv.symm.trans h1)
    simp [Complex.ext_iff, Real.pi_ne_zero] at h3
    simpa [h3] using sn_sq_add_cn_sq t

/-- A map of the thickening over the push with the height `f` carries the unit vertical vector at
the middle height of a curve to the vertical vector of length the slope of `f`. -/
theorem tangentMap_flatBand_of_eq
    {g : puncturedOpens points × openUnitInterval → EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → ℝ} (hg : ∀ x, g x = pictureEquiv (pushOff x.1, f x.2))
    (hf : DifferentiableAt ℝ f (middleHeight : ℝ))
    (γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)) (t : ℝ) :
    tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) g (γ.flatBand t) =
      ⟨pictureEquiv (pushOff (γ t : ℂ), f (1 / 2)),
        pictureEquiv ((0 : ℂ), deriv f (1 / 2))⟩ := by
  set x : puncturedOpens points × openUnitInterval := (γ t, middleHeight) with hx
  let F : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w => pictureEquiv (pushOff w.1, f w.2)
  have hφ : DifferentiableAt ℝ pushOff (γ t : ℂ) :=
    (contDiffAt_pushOff (Finset.mem_coe.not.1 (γ t).2)).differentiableAt (by simp)
  have hD : HasFDerivAt F ((pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((fderiv ℝ pushOff (γ t : ℂ)).prodMap (fderiv ℝ f (middleHeight : ℝ))))
      ((γ t : ℂ), (middleHeight : ℝ)) :=
    (pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp
      ((γ t : ℂ), (middleHeight : ℝ))
      (hφ.hasFDerivAt.prodMap ((γ t : ℂ), (middleHeight : ℝ)) hf.hasFDerivAt)
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : puncturedOpens points → ℂ)
      (γ t) := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) middleHeight :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hv : mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) middleHeight (1 : ℝ) =
      (1 : ℝ) := by
    rw [mfderiv_opens_val openUnitInterval middleHeight]
    rfl
  have hder : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) g x ((0 : ℂ), (1 : ℝ)) =
      pictureEquiv ((0 : ℂ), deriv f (middleHeight : ℝ)) := by
    have hM : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) F
        (Prod.map Subtype.val Subtype.val x) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hD.hasMFDerivAt.mdifferentiableAt
    rw [show g = F ∘ Prod.map Subtype.val Subtype.val from funext hg,
      mfderiv_comp x hM (h₁.prodMap h₂), hx, mfderiv_prodMap h₁ h₂]
    have e : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) F ((γ t : ℂ), (middleHeight : ℝ)) =
        (pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((fderiv ℝ pushOff (γ t : ℂ)).prodMap (fderiv ℝ f (middleHeight : ℝ))) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hD.fderiv
    show mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) F ((γ t : ℂ), (middleHeight : ℝ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : puncturedOpens points → ℂ) (γ t) 0,
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) middleHeight (1 : ℝ)) = _
    rw [e, map_zero, hv]
    show pictureEquiv (fderiv ℝ pushOff (γ t : ℂ) 0, fderiv ℝ f (middleHeight : ℝ) 1) = _
    rw [map_zero, fderiv_apply_one_eq_deriv]
  refine Bundle.TotalSpace.ext (hg x) (heq_of_eq ?_)
  exact hder

/-- The differential of the embedding carries the unit vertical vector to a positive multiple of
the unit vertical vector of space. -/
theorem tangentMap_collarPlane_flatBand (t : ℝ) :
    tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) collarPlane (encirclingCurve.flatBand t) =
      ⟨levelLoop (-(1 / 2)) (9 / 10) (collarHeight (1 / 2)) 0 t,
        deriv collarHeight (1 / 2) • levelFrame 0 t⟩ := by
  refine (tangentMap_flatBand_of_eq (g := collarPlane) (f := collarHeight) (fun _ => rfl)
    ((contDiffAt_collarHeight middleHeight.2).differentiableAt (by simp)) _ t).trans ?_
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show pictureEquiv (pushOff (encirclingPoint t), collarHeight (1 / 2)) = _
    rw [pushOff_encirclingPoint]
    ext k
    fin_cases k <;> simp [levelLoop, encirclingPoint]
  · show pictureEquiv ((0 : ℂ), deriv collarHeight (1 / 2)) =
      deriv collarHeight (1 / 2) • levelFrame 0 t
    ext k
    fin_cases k <;> simp [levelFrame]

/-- **The encircling skein in space.** Beside any link that misses the embedded thickening it is
the class of that link with the horizontal circle added. -/
theorem exists_link_unionMap_encircling {R : Type*} [CommRing R] {A : Rˣ}
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range collarPlane)) :
    ∃ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      L.support = K.support ∪
        loopPoints (levelLoop (-(1 / 2)) (9 / 10) (collarHeight (1 / 2)) 0) (levelFrame 0) ∧
      SkeinModule.unionMap R A contMDiff_collarPlane injective_collarPlane
          isOrientationPreserving_collarPlane K hK
          (SkeinModule.mk _ R A encirclingCurve.flatLift) =
        SkeinModule.mk (standardOrientation 3) R A L := by
  have hd : 0 < deriv collarHeight (1 / 2) := deriv_collarHeight_pos ⟨by norm_num, by norm_num⟩
  have hc := collarHeight_mem (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [SkeinModule.unionMap_mk]
  set x := levelLoop (-(1 / 2)) (9 / 10) (collarHeight (1 / 2)) 0
  have hloop : IsFramedLoop x (levelFrame 0) :=
    isFramedLoop_level _ _ (by norm_num) ⟨le_rfl, zero_le_one⟩
  let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s t =>
    ((1 - s) * deriv collarHeight (1 / 2) + s) • levelFrame 0 t
  obtain ⟨L', hL', hmk⟩ := exists_mk_eq_moving_loop (x := fun _ => x) (v := v)
    (hloop.contDiff.comp contDiff_snd)
    ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).smul
      (hloop.contDiff_frame.comp contDiff_snd))
    (fun s hs => hloop.smul_frame (show (1 - s) * deriv collarHeight (1 / 2) + s ≠ 0 from
      ne_of_gt (by
        rcases hs.2.eq_or_lt with rfl | h
        · simp
        · nlinarith [mul_pos (sub_pos.2 h) hd, hs.1])))
    (L₀ := K) (fun s _ t h => hK.notMem_of_mem_left h
      ⟨(encirclingCurve t, middleHeight),
        congrArg Bundle.TotalSpace.proj (tangentMap_collarPlane_flatBand t)⟩)
    (L := (encirclingCurve.flatLift.map contMDiff_collarPlane injective_collarPlane
      isOrientationPreserving_collarPlane.injective_mfderiv).union K
      (encirclingCurve.flatLift.disjoint_image_map _ _ _ hK))
    (by
      rw [FramedLink.support_union, FramedLink.support_map, union_comm]
      congr 1
      simp only [FramedLink.support, SimpleClosedCurve.flatLift, iUnion_const, loopPoints,
        ← range_comp]
      refine congrArg range (funext fun t => ?_)
      rw [comp_apply, tangentMap_collarPlane_flatBand]
      simp [v, x]) A
  refine ⟨L', ?_, hmk⟩
  rw [hL']
  congr 2
  funext t
  simp [v]

end Canon.FourPuncturedSphere

end

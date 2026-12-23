import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.EncirclingSkein
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureFunctional
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.SphereSlide
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Colour

/-!
# Circles round one or three punctures in the picture functional

The closure of two states consists of the four vertical strands between the heights `±1`. So a
flat circle round one of the three punctures, or round all three, multiplies every value of the
picture functional by `-(A⁴ + A⁻⁴)`, wherever it stands in a product.

## Main results

* `Canon.FourPuncturedSphere.pictureFunctional_mul_circle_mul`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.FourPuncturedSphere

open QuantumRep Skein Skein.PlanePicture Skein.FrameParity
open Skein.Closure (sn cn)

/-- A round circle which avoids the three points, as a curve of the punctured plane. -/
def puncturedCircle (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (h : ∀ t, SimpleClosedCurve.roundCircle c ρ hρ t ∈ puncturedOpens points) :
    SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points) where
  toFun t := ⟨SimpleClosedCurve.roundCircle c ρ hρ t, h t⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (puncturedOpens points) _).1
    (SimpleClosedCurve.roundCircle c ρ hρ).contMDiff_toFun
  periodic t := Subtype.ext ((SimpleClosedCurve.roundCircle c ρ hρ).periodic t)
  injective_mod s t e :=
    (SimpleClosedCurve.roundCircle c ρ hρ).injective_mod s t (congrArg Subtype.val e)
  immersion t h0 := by
    refine (SimpleClosedCurve.roundCircle c ρ hρ).immersion t ?_
    have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
        fun u => (⟨SimpleClosedCurve.roundCircle c ρ hρ u, h u⟩ : puncturedOpens points) :=
      (ContMDiff.subtypeVal_comp_iff (puncturedOpens points) _).1
        (SimpleClosedCurve.roundCircle c ρ hρ).contMDiff_toFun
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val ∘ fun u =>
      (⟨SimpleClosedCurve.roundCircle c ρ hρ u, h u⟩ : puncturedOpens points)) t (1 : ℝ) = 0
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))]
    exact (congrArg (fun v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Subtype.val : puncturedOpens points → ℂ) _ v) h0).trans (ContinuousLinearMap.map_zero _)

/-- The coordinates of a round circle about a real centre. -/
theorem roundCircle_apply (c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    SimpleClosedCurve.roundCircle (c : ℂ) ρ hρ t = ⟨c + ρ * cn t, ρ * sn t⟩ := by
  have harg : (2 * (Real.pi : ℂ) * t * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  show (c : ℂ) + ρ * Complex.exp (2 * Real.pi * t * Complex.I) = _
  rw [harg]
  apply Complex.ext <;>
    simp [Complex.exp_re, Complex.exp_im, Closure.sn, Closure.cn, mul_comm, mul_left_comm]

/-- Each of the four abscissae carries a half line of each state. -/
theorem exists_topPiece_eq (i : Fin 2) {x : ℝ} (hx : x ∈ strandAbscissae) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1) : ∃ b, ⟨x, y⟩ ∈ topPiece i b '' Icc (-4) 4 := by
  obtain ⟨b, pos, e⟩ : ∃ (b : Fin 2) (pos : Bool),
      capCentre i b + capWidth i b * cond pos (1 / 2) (-(1 / 2)) = x := by
    simp only [strandAbscissae, mem_insert_iff, mem_singleton_iff] at hx
    fin_cases i <;> rcases hx with rfl | rfl | rfl | rfl <;>
      first
      | (refine ⟨0, false, ?_⟩; norm_num [capCentre, capWidth]; done)
      | (refine ⟨0, true, ?_⟩; norm_num [capCentre, capWidth]; done)
      | (refine ⟨1, false, ?_⟩; norm_num [capCentre, capWidth]; done)
      | (refine ⟨1, true, ?_⟩; norm_num [capCentre, capWidth])
  refine ⟨b, cond pos (4 - y) (-(4 - y)), ?_, ?_⟩
  · cases pos <;> constructor <;> simp <;> linarith [hy.1, hy.2]
  · have habs : |cond pos (4 - y) (-(4 - y))| = 4 - y := by
      cases pos <;> simp [abs_of_pos (show 0 < 4 - y by linarith [hy.2]), abs_sub_comm y 4]
    rw [topPiece_far _ _ (by rw [habs]; linarith [hy.2]), habs]
    cases pos <;> simp only [cond_true, cond_false] at e ⊢
    · rw [if_neg (by linarith [hy.2]), e]
      apply Complex.ext <;> simp
    · rw [if_pos (by linarith [hy.2]), e]
      apply Complex.ext <;> simp

/-- Strictly between the heights `±1` the closure of two states is the four vertical lines. -/
theorem mem_closedState_iff {i j : Fin 2} {w : ℂ} (h : |w.im| < 1) :
    w ∈ closedState i j ↔ w.re ∈ strandAbscissae := by
  refine ⟨fun hw => closedState_re hw h, fun hre => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases le_or_gt 0 w.im with him | him
  · obtain ⟨b, hb⟩ := exists_topPiece_eq i hre ⟨him, h2⟩
    exact .inl (mem_iUnion.2 ⟨b, hb⟩)
  · obtain ⟨b, hb⟩ := exists_topPiece_eq j hre (y := -w.im) ⟨by linarith, by linarith⟩
    exact .inr ⟨⟨w.re, -w.im⟩, mem_iUnion.2 ⟨b, hb⟩, by apply Complex.ext <;> simp⟩

/-- A closure beside anything outside the slab has four strands in it. -/
theorem hasFourStrands_of_support_eq {i j : Fin 2} {L : FramedLink (𝓡 3) E3} {S : Set _}
    (hL : L.support = S ∪ (closureLink i j).support) {h μ : ℝ}
    (hlow : -1 ≤ h - μ) (hhigh : h + μ ≤ 1) (hS : ∀ z ∈ S, μ ≤ |z.proj 2 - h|) :
    HasFourStrands L h μ := by
  have him : ∀ {y : ℝ}, |y - h| < μ → |y| < 1 := fun hy => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [HasFourStrands, hL, support_closureLink]
  ext z
  constructor
  · rintro ⟨hz | ⟨w, hw, rfl⟩, hzh⟩
    · exact absurd hzh (not_lt.2 (hS z hz))
    · have hy : |w.im - h| < μ := by simpa [spacePoint] using hzh
      exact ⟨w, ⟨(mem_closedState_iff (him hy)).1 hw, hy⟩, rfl⟩
  · rintro ⟨w, ⟨hre, hy⟩, rfl⟩
    exact ⟨.inr ⟨w, (mem_closedState_iff (him hy)).2 hre, rfl⟩, by simpa [spacePoint] using hy⟩

/-- The height is monotone. -/
theorem collarHeight_le {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : s ≤ t) :
    collarHeight s ≤ collarHeight t :=
  (strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ hu => (contDiffAt_collarHeight hu).continuousAt.continuousWithinAt) fun _ hu =>
      deriv_collarHeight_pos (interior_subset hu)).monotoneOn hs ht h

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Three links stacked, the middle one a circle or nothing, beside a closure. -/
theorem spaceBracket_stack_circle (i j : Fin 2)
    (La Lb : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (puncturedOpens points × openUnitInterval))
    {c ρ : ℝ} {γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)}
    (hγ : ∀ t, pushOff (γ t : ℂ) = ⟨c + ρ * cn t, ρ * sn t⟩)
    (hcase : (c ∈ strandAbscissae ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (c = 0 ∧ ρ = 3 / 2))
    {L L₀ : FramedLink (𝓡 3) E3}
    (hL : L.support = tangentMap _ (𝓡 3) collarPlane ''
      ((La.stack γ.flatLift).stack Lb).support ∪ (closureLink i j).support)
    (hL₀ : L₀.support = tangentMap _ (𝓡 3) collarPlane ''
      ((La.stack (FramedLink.emptyLink _ _)).stack Lb).support ∪ (closureLink i j).support) :
    SkeinModule.mk (standardOrientation 3) R A L =
      meridianEigenvalue A 1 • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  set h := collarHeight (5 / 8)
  set μ := min (collarHeight (3 / 4) - h) (h - collarHeight (1 / 2)) with hμdef
  have hmem : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → collarHeight u ∈ Ioo (0 : ℝ) 1 := collarHeight_mem
  have hinj := injOn_collarHeight
  have hlt : ∀ {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → s < t →
      collarHeight s < collarHeight t := fun hs ht hst =>
    lt_of_le_of_ne (collarHeight_le hs ht hst.le) fun e => hst.ne (hinj hs ht e)
  have hμ : 0 < μ := lt_min (sub_pos.2 (hlt ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num))) (sub_pos.2 (hlt ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)))
  have hμa : μ ≤ collarHeight (3 / 4) - h := min_le_left _ _
  have hμb : μ ≤ h - collarHeight (1 / 2) := min_le_right _ _
  have h34 := hmem (u := 3 / 4) ⟨by norm_num, by norm_num⟩
  have h12 := hmem (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  set T := tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) collarPlane
  set Ra := tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ))
    (raise : puncturedOpens points × openUnitInterval → _)
  set Lo := tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ))
    (lower : puncturedOpens points × openUnitInterval → _)
  set S := T '' (Ra '' (Ra '' La.support) ∪ Lo '' Lb.support)
  have hL₀' : L₀.support = S ∪ (closureLink i j).support := by
    rw [hL₀]
    have hempty : (FramedLink.emptyLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ))
        (puncturedOpens points × openUnitInterval)).support = ∅ := by
      simp [FramedLink.support, FramedLink.emptyLink]
    simp [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, hempty, S, T, Ra, Lo]
  have hproj : ∀ x : puncturedOpens points × openUnitInterval,
      collarPlane x 2 = collarHeight x.2 := fun x => by simp [collarPlane, pictureMap]
  have hS : ∀ z ∈ S, μ ≤ |z.proj 2 - h| := by
    rintro _ ⟨_, (⟨_, ⟨z, -, rfl⟩, rfl⟩ | ⟨z, -, rfl⟩), rfl⟩
    · show μ ≤ |collarPlane (raise (raise z.proj)) 2 - h|
      rw [hproj]
      obtain ⟨h0, h1⟩ := z.proj.2.2
      have := collarHeight_le (s := 3 / 4) ⟨by norm_num, by norm_num⟩
        (raise (raise z.proj)).2.2 (show (3 / 4 : ℝ) ≤ (1 + (1 + (z.proj.2 : ℝ)) / 2) / 2 by
          linarith)
      exact le_trans (by linarith) (le_abs_self _)
    · show μ ≤ |collarPlane (lower z.proj) 2 - h|
      rw [hproj]
      obtain ⟨h0, h1⟩ := z.proj.2.2
      have := collarHeight_le (lower z.proj).2.2 (t := 1 / 2) ⟨by norm_num, by norm_num⟩
        (show (z.proj.2 : ℝ) / 2 ≤ 1 / 2 by linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  have hfour : HasFourStrands L₀ h μ :=
    hasFourStrands_of_support_eq hL₀' (by linarith [h12.1]) (by linarith [h34.2]) hS
  let f : ℝ → ℝ := fun u => collarHeight ((1 + u / 2) / 2)
  have hf : HasDerivAt f (deriv collarHeight (5 / 8) * (1 / 2 / 2)) (1 / 2) := by
    have h1 : HasDerivAt collarHeight (deriv collarHeight (5 / 8))
        ((fun u : ℝ => (1 + u / 2) / 2) (1 / 2)) := by
      rw [show ((fun u : ℝ => (1 + u / 2) / 2) (1 / 2)) = 5 / 8 by norm_num]
      exact ((contDiffAt_collarHeight ⟨by norm_num, by norm_num⟩).differentiableAt
        (by simp)).hasDerivAt
    exact HasDerivAt.comp (h := fun u : ℝ => (1 + u / 2) / 2) (h₂ := collarHeight) (1 / 2 : ℝ) h1
      ((((hasDerivAt_id' (1 / 2 : ℝ)).div_const 2).const_add 1).div_const 2)
  have hc : 0 < deriv f (1 / 2) := by
    rw [hf.deriv]
    exact mul_pos (deriv_collarHeight_pos ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hcircle : T '' (Ra '' (Lo '' γ.flatLift.support)) =
      loopPoints (tiltLoop c h ρ 0 ρ) (tiltFrame 0 (deriv f (1 / 2)) 0) := by
    rw [show γ.flatLift.support = range γ.flatBand by
      simp [FramedLink.support, SimpleClosedCurve.flatLift, iUnion_const], image_image, image_image,
      ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show T (Ra (Lo (γ.flatBand t))) = _
    have hcp := contMDiff_collarPlane.mdifferentiable (n := ∞) (by simp)
    have hra := (Skein.contMDiff_raise (I := 𝓘(ℝ, ℂ))
      (F := puncturedOpens points)).mdifferentiable (n := ∞) (by simp)
    have hlo := (Skein.contMDiff_lower (I := 𝓘(ℝ, ℂ))
      (F := puncturedOpens points)).mdifferentiable (n := ∞) (by simp)
    show tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) collarPlane
      (tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) raise
        (tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) lower (γ.flatBand t))) = _
    rw [← tangentMap_comp_at _ (hcp _) (hra _), ← tangentMap_comp_at _ ((hcp _).comp _ (hra _))
      (hlo _)]
    refine (tangentMap_flatBand_of_eq (g := (collarPlane ∘ raise) ∘ lower) (f := f) (fun _ => rfl)
      hf.differentiableAt γ t).trans ?_
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show pictureEquiv (pushOff (γ t : ℂ), f (1 / 2)) = _
      rw [hγ]
      ext k
      fin_cases k <;> simp [tiltLoop, f, h]
      norm_num
    · show pictureEquiv ((0 : ℂ), deriv f (1 / 2)) = tiltFrame 0 (deriv f (1 / 2)) 0 t
      ext k
      fin_cases k <;> simp [tiltFrame]
  have hL' : L.support = L₀.support ∪
      loopPoints (tiltLoop c h ρ 0 ρ) (tiltFrame 0 (deriv f (1 / 2)) 0) := by
    rw [hL, hL₀', ← hcircle]
    simp only [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, image_union, S,
      T, Ra, Lo]
    ext z
    simp only [mem_union]
    tauto
  have hev : meridianEigenvalue A 1 = -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) := by
    rw [meridianEigenvalue, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  rw [hev]
  rcases hcase with ⟨hc', hρ⟩ | ⟨rfl, rfl⟩
  · exact mk_strand_meridian hμ hfour hc' hρ hc.ne' hL'
  · exact mk_triple_meridian hμ hfour hc hL'

/-- **A circle round one puncture or round all three** multiplies the picture functional by the
meridian eigenvalue of colour one. -/
theorem pictureFunctional_mul_circle_mul {c ρ : ℝ}
    {γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)}
    (hγ : ∀ t, pushOff (γ t : ℂ) = ⟨c + ρ * cn t, ρ * sn t⟩)
    (hcase : (c ∈ strandAbscissae ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (c = 0 ∧ ρ = 3 / 2))
    (a b : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A) :
    pictureFunctional A (a * SkeinAlgebra.mk _ R A γ.flatLift * b) =
      meridianEigenvalue A 1 • pictureFunctional A (a * b) := by
  induction a using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy, smul_add]
  | hmk r La =>
  induction b using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add]
  | hmk s Lb =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_comm (meridianEigenvalue A 1)]
  refine congrArg (s • r • ·) ?_
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk,
    show SkeinAlgebra.mk _ R A La * SkeinAlgebra.mk _ R A Lb =
      SkeinAlgebra.mk _ R A La * 1 * SkeinAlgebra.mk _ R A Lb by rw [mul_one],
    SkeinAlgebra.one_eq_mk, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  ext i j
  rw [Matrix.smul_apply, pictureFunctional_apply, pictureFunctional_apply, ← map_smul]
  refine congrArg _ ?_
  rw [show ∀ K, SkeinAlgebra.mk (Manifold.planeOrientation.restrict (puncturedOpens points)) R A K =
    SkeinModule.mk _ R A K from fun _ => rfl]
  rw [SkeinModule.unionMap_mk]
  erw [SkeinModule.unionMap_mk]
  exact spaceBracket_stack_circle i j La Lb hγ hcase
    (by rw [FramedLink.support_union, FramedLink.support_map])
    (by rw [FramedLink.support_union, FramedLink.support_map])

end Canon.FourPuncturedSphere

end

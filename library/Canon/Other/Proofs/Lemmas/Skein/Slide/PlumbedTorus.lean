import Canon.Other.Proofs.Lemmas.Skein.Slide.CrossSquash
import Canon.Other.Proofs.Lemmas.Skein.Slide.Plumbing
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding

/-!
# The thickened punctured torus in two plumbed tubes

Two plumbed tubes give an orientation preserving embedding of the thickened punctured torus into
any neighbourhood of their middles: the punctured torus is squashed into a thin cross, the two
angles are read as lengths along the tubes and the height as the coordinate along the framings.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter

namespace Canon.Skein.Slide

open Torus

variable {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}

/-- The plumbing read in angles and a height between zero and one. -/
def plumbAngles (ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) (p : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  plumb ψ₁ ψ₂ δ ((p.1.1 / (2 * π), p.1.2 / (2 * π)), δ * (2 * p.2 - 1))

/-- The plumbing as a map of the thickened torus. -/
def plumbTorus (ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : Torus × openUnitInterval) : EuclideanSpace ℝ (Fin 3) :=
  plumbAngles ψ₁ ψ₂ δ ((Complex.arg x.1.1, Complex.arg x.1.2), x.2)

/-- The thickened punctured torus squashed into the plumbing. -/
def plumbEmbedding (ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ)
    (x : punctured × openUnitInterval) : EuclideanSpace ℝ (Fin 3) :=
  plumbTorus ψ₁ ψ₂ δ (crossSquash (4 * π * δ / 3) x.1, x.2)

/-- The signed distance to the nearest integer is no more than the size. -/
lemma abs_nearInt_le_abs (x : ℝ) : |nearInt x| ≤ |x| := by
  simpa [nearInt] using round_le x 0

/-- Angles in the band about an axis give lengths in the thin cross. -/
lemma plumbDomain_of_band (hδ : 0 < δ) {v : ℝ × ℝ}
    (hv : |v.1| < 2 * π * δ ∨ |v.2| < 2 * π * δ) (h : openUnitInterval) :
    ((v.1 / (2 * π), v.2 / (2 * π)), δ * (2 * (h : ℝ) - 1)) ∈ plumbDomain δ := by
  have hdiv : ∀ a : ℝ, |a| < 2 * π * δ → |nearInt (a / (2 * π))| < δ := fun a ha => by
    refine (abs_nearInt_le_abs _).trans_lt ?_
    rw [abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith
  refine ⟨hv.imp (hdiv _) (hdiv _), ?_⟩
  rw [abs_mul, abs_of_pos hδ]
  have : |2 * (h : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  nlinarith

variable (hp : IsPlumbed ψ₁ ψ₂)
include hp

/-- The plumbing has every integer as a period in both lengths. -/
lemma IsPlumbed.plumb_add_int (δ a c b : ℝ) (m n : ℤ) :
    plumb ψ₁ ψ₂ δ ((a + m, c + n), b) = plumb ψ₁ ψ₂ δ ((a, c), b) := by
  simp only [plumb, nearInt_add_intCast, hp.periodic₁_int, hp.periodic₂_int]

/-- In angles the plumbing of the thickened torus is the plumbing. -/
lemma IsPlumbed.plumbTorus_angleCover (y : (ℝ × ℝ) × openUnitInterval) :
    plumbTorus ψ₁ ψ₂ δ (angleCover y) = plumbAngles ψ₁ ψ₂ δ (y.1, (y.2 : ℝ)) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 (angleMap_one_arg (angleMap 1 y.1))
  simp only at hm hn
  show plumbAngles ψ₁ ψ₂ δ ((Complex.arg (angleMap 1 y.1).1, Complex.arg (angleMap 1 y.1).2),
    (y.2 : ℝ)) = _
  rw [hm, hn, plumbAngles, plumbAngles]
  have e : ∀ (a : ℝ) (k : ℤ), (a + k * (2 * π)) / (2 * π) = a / (2 * π) + k := fun a k => by
    field_simp
  rw [e, e, hp.plumb_add_int]

/-- Where the plumbing is smooth with positive determinant, so is it on the thickened torus. -/
lemma IsPlumbed.plumbTorus_regular (hδ : 0 < δ)
    (hs : ContDiffOn ℝ ∞ (plumb ψ₁ ψ₂ δ) (plumbDomain δ))
    (hdet : ∀ p ∈ plumbDomain δ, 0 < coordDet (fderiv ℝ (plumb ψ₁ ψ₂ δ) p)) {v : ℝ × ℝ}
    (hv : |v.1| < 2 * π * δ ∨ |v.2| < 2 * π * δ) (h : openUnitInterval) :
    ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (plumbTorus ψ₁ ψ₂ δ) (angleMap 1 v, h) ∧
      PreservesOrientationAt (thickeningOrientation orientation) (standardOrientation 3)
        (plumbTorus ψ₁ ψ₂ δ) (angleMap 1 v, h) := by
  set q : (ℝ × ℝ) × ℝ := ((v.1 / (2 * π), v.2 / (2 * π)), δ * (2 * (h : ℝ) - 1))
  have ho : IsOpen (plumbDomain δ) := by
    have hn : ∀ x : ℝ, |nearInt x| < δ ↔ ∃ k : ℤ, |x - k| < δ :=
      fun x => ⟨fun hx => ⟨round x, hx⟩, fun ⟨k, hk⟩ => (round_le x k).trans_lt hk⟩
    have : IsOpen {x : ℝ | |nearInt x| < δ} := by
      rw [show {x : ℝ | |nearInt x| < δ} = ⋃ k : ℤ, {x : ℝ | |x - (k : ℝ)| < δ} by
        ext x; simp [hn]]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    exact ((this.preimage (continuous_fst.comp continuous_fst)).union
      (this.preimage (continuous_snd.comp continuous_fst))).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hq : q ∈ plumbDomain δ := plumbDomain_of_band hδ hv h
  have hP : ContDiffAt ℝ ∞ (plumb ψ₁ ψ₂ δ) q := hs.contDiffAt (ho.mem_nhds hq)
  set S : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun p => ((p.1.1 / (2 * π), p.1.2 / (2 * π)), δ * (2 * p.2 - 1)) with hS
  set D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (((2 * π)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      ((2 * π)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
      ((δ * 2) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) with hDdef
  have hSs : ContDiff ℝ ∞ S := by simp only [hS]; fun_prop
  have hSd : HasFDerivAt S D (v, (h : ℝ)) := by
    refine (((hasFDerivAt_fst.fst.const_mul (2 * π)⁻¹).congr_of_eventuallyEq ?_).prodMk
      ((hasFDerivAt_fst.snd.const_mul (2 * π)⁻¹).congr_of_eventuallyEq ?_)).prodMk ?_
    · exact Eventually.of_forall fun p => by simp [div_eq_inv_mul]
    · exact Eventually.of_forall fun p => by simp [div_eq_inv_mul]
    · exact ((((hasFDerivAt_snd (p := (v, (h : ℝ)))).const_mul 2).sub_const 1).const_mul
        δ).congr_fderiv (by rw [smul_smul])
  have hF : ContDiffAt ℝ ∞ (plumbAngles ψ₁ ψ₂ δ) (v, (h : ℝ)) :=
    hP.comp (v, (h : ℝ)) hSs.contDiffAt
  have hsm : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (plumbTorus ψ₁ ψ₂ δ)
      (angleMap 1 v, h) := by
    set z₀ := angleMap 1 v with hz₀
    set s : Torus → ℝ × ℝ := fun z => v + (Complex.arg ((z₀.1⁻¹ * z.1 : Circle) : ℂ),
      Complex.arg ((z₀.2⁻¹ * z.2 : Circle) : ℂ)) with hsdef
    have hsm' : ∀ z, angleMap 1 (s z) = z := fun z => by
      refine Prod.ext ?_ ?_ <;>
      · simp only [hsdef, angleMap, Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one, one_mul,
          Circle.exp_add, Circle.exp_arg]
        simp [hz₀, angleMap]
    have he : plumbTorus ψ₁ ψ₂ δ =
        plumbAngles ψ₁ ψ₂ δ ∘ fun x : Torus × openUnitInterval => (s x.1, (x.2 : ℝ)) :=
      funext fun x => by
        conv_lhs => rw [show x = angleCover (s x.1, x.2) from Prod.ext (hsm' x.1).symm rfl]
        exact hp.plumbTorus_angleCover _
    have hss : ContMDiffAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ s z₀ :=
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp z₀
        (((contMDiffAt_arg_mul z₀.1).comp z₀ contMDiffAt_fst).prodMk_space
          ((contMDiffAt_arg_mul z₀.2).comp z₀ contMDiffAt_snd))
    rw [he]
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, (ℝ × ℝ) × ℝ)) (z₀, h) ?_ ((hss.comp (z₀, h)
      contMDiffAt_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt)
    have h0 : s z₀ = v := by simp [hsdef]
    rw [h0]
    exact hF.contMDiffAt
  refine ⟨hsm, ?_⟩
  have hD : HasFDerivAt (plumbAngles ψ₁ ψ₂ δ) ((fderiv ℝ (plumb ψ₁ ψ₂ δ) q).comp D)
      (v, (h : ℝ)) :=
    (hP.differentiableAt (by simp)).hasFDerivAt.comp (v, (h : ℝ)) hSd
  have hA : PreservesOrientationAt (planeManifoldOrientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (plumbAngles ψ₁ ψ₂ δ) (v, (h : ℝ)) := by
    show PreservesOrientation (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
      (plumbAngles ψ₁ ψ₂ δ) (v, (h : ℝ))).toLinearMap
      (prodOrientation planeOrientation realOrientation) (euclideanOrientation 3)
    rw [show differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) (plumbAngles ψ₁ ψ₂ δ) (v, (h : ℝ)) =
        (fderiv ℝ (plumb ψ₁ ψ₂ δ) q).comp D by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv.trans hD.fderiv]
    refine preservesOrientation_of_det _ (lt_of_lt_of_eq
      (mul_pos (show (0 : ℝ) < (2 * π)⁻¹ * (2 * π)⁻¹ * (δ * 2) by positivity) (hdet q hq)) ?_)
    have e₁ : D ((1, 0), 0) = (2 * π)⁻¹ • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) := by simp [hDdef]
    have e₂ : D ((0, 1), 0) = (2 * π)⁻¹ • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by simp [hDdef]
    have e₃ : D ((0, 0), 1) = (δ * 2) • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by simp [hDdef]
    simp only [coordDet, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, e₁, e₂, e₃,
      map_smul, PiLp.smul_apply, smul_eq_mul, Matrix.det_fin_three]
    simp
    ring
  refine PreservesOrientationAt.of_comp_right (f := angleCover) (x := (v, h))
    (o := thickeningOrientation planeManifoldOrientation)
    (isOrientationPreserving_angleCover (v, h)) ?_ (hsm.mdifferentiableAt (by simp))
    (contMDiff_angleCover.mdifferentiableAt (by simp))
  rw [show plumbTorus ψ₁ ψ₂ δ ∘ angleCover = plumbAngles ψ₁ ψ₂ δ ∘ Prod.map id Subtype.val from
    funext fun y => hp.plumbTorus_angleCover y]
  refine PreservesOrientationAt.comp hA ?_ ?_
    ((contMDiff_id.prodMap contMDiff_subtype_val).mdifferentiableAt (n := ∞) (by simp))
  · exact (isOrientationPreserving_id planeManifoldOrientation).prodMap
      (ManifoldOrientation.isOrientationPreserving_restrict ManifoldOrientation.real
        openUnitInterval)
      mdifferentiable_id (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (v, h)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiffAt.mdifferentiableAt (by simp)

/-- Two plumbed tubes carry the thickened punctured torus into any neighbourhood of their middles,
preserving orientation. -/
theorem IsPlumbed.exists_plumbEmbedding {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hU₁ : ∀ t, ψ₁ (t, 0) ∈ U) (hU₂ : ∀ t, ψ₂ (t, 0) ∈ U) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 8 ∧ ∀ δ ∈ Ioc 0 δ₀,
      ContMDiff ((((𝓡 1).prod (𝓡 1))).prod 𝓘(ℝ)) (𝓡 3) ∞ (plumbEmbedding ψ₁ ψ₂ δ) ∧
      Function.Injective (plumbEmbedding ψ₁ ψ₂ δ) ∧
      IsOrientationPreserving (thickeningOrientation puncturedOrientation) (standardOrientation 3)
        (plumbEmbedding ψ₁ ψ₂ δ) ∧
      range (plumbEmbedding ψ₁ ψ₂ δ) ⊆ U ∧
      ∀ p : (ℝ × ℝ) × ℝ, |p.2| < δ →
        (|nearInt p.1.2| < δ → plumb ψ₁ ψ₂ δ p = ψ₁ (p.1.1, ![p.2, -nearInt p.1.2])) ∧
        (|nearInt p.1.1| < δ → plumb ψ₁ ψ₂ δ p = ψ₂ (p.1.2, ![p.2, nearInt p.1.1])) := by
  obtain ⟨δ₁, hδ₁, -, hall⟩ := hp.exists_plumb hU hU₁ hU₂
  refine ⟨min δ₁ (1 / 8), lt_min hδ₁ (by norm_num), min_le_right _ _, fun δ ⟨hδ, hle⟩ => ?_⟩
  obtain ⟨hs, hdet, hmem, hinj, hval⟩ := hall δ ⟨hδ, hle.trans (min_le_left _ _)⟩
  have h8 : δ ≤ 1 / 8 := hle.trans (min_le_right _ _)
  set ρ := 4 * π * δ / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ' : ρ ≤ 1 := by
    rw [hρdef]
    nlinarith [pi_lt_four, pi_pos]
  have hw : 3 * ρ / 2 = 2 * π * δ := by rw [hρdef]; ring
  have hcross : ∀ z, ∃ v : ℝ × ℝ, (|v.1| < 2 * π * δ ∨ |v.2| < 2 * π * δ) ∧
      angleMap 1 v = crossSquash ρ z := fun z => by
    obtain ⟨v, hv, e⟩ := range_crossSquash_subset hρ ⟨z, rfl⟩
    exact ⟨v, hw ▸ hv, e⟩
  have hsq : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (Prod.map (crossSquash ρ) (id : openUnitInterval → openUnitInterval)) :=
    (contMDiff_crossSquash ρ).prodMap contMDiff_id
  have hloc : ∀ x : punctured × openUnitInterval,
      ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (plumbTorus ψ₁ ψ₂ δ)
          (crossSquash ρ x.1, x.2) ∧
        PreservesOrientationAt (thickeningOrientation Torus.orientation) (standardOrientation 3)
          (plumbTorus ψ₁ ψ₂ δ) (crossSquash ρ x.1, x.2) := fun x => by
    obtain ⟨v, hv, e⟩ := hcross x.1
    rw [← e]
    exact hp.plumbTorus_regular hδ hs hdet hv x.2
  refine ⟨fun x => (hloc x).1.comp x hsq.contMDiffAt, ?_, fun x => ?_, ?_, hval⟩
  · rintro ⟨z, h⟩ ⟨z', h'⟩ e
    obtain ⟨v, hv, ev⟩ := hcross z
    obtain ⟨v', hv', ev'⟩ := hcross z'
    replace e : plumbTorus ψ₁ ψ₂ δ (crossSquash ρ z, h) =
        plumbTorus ψ₁ ψ₂ δ (crossSquash ρ z', h') := e
    rw [← ev, ← ev'] at e
    change plumbTorus ψ₁ ψ₂ δ (angleCover (v, h)) =
      plumbTorus ψ₁ ψ₂ δ (angleCover (v', h')) at e
    rw [hp.plumbTorus_angleCover, hp.plumbTorus_angleCover] at e
    obtain ⟨e₁, e₂, e₃⟩ := hinj _ (plumbDomain_of_band hδ hv h) _
      (plumbDomain_of_band hδ hv' h') e
    have hh : h = h' := Subtype.ext (by
      have := mul_left_cancel₀ hδ.ne' e₁
      linarith)
    have back : ∀ a a' : ℝ, nearInt (a' / (2 * π) - a / (2 * π)) = 0 →
        ∃ k : ℤ, a = a' + k * (2 * π) := fun a a' e => by
      rw [nearInt, sub_eq_zero, ← sub_div, div_eq_iff two_pi_pos.ne'] at e
      exact ⟨-round ((a' - a) / (2 * π)), by
        rw [← sub_div] at *
        push_cast
        linarith⟩
    have hv2 : angleMap 1 v = angleMap 1 v' :=
      angleMap_one_eq_iff.2 ⟨back _ _ e₂, back _ _ e₃⟩
    rw [ev, ev'] at hv2
    exact Prod.ext (crossSquash_injective hρ hρ' hv2) hh
  · refine PreservesOrientationAt.comp (hloc x).2 ?_ ((hloc x).1.mdifferentiableAt (by simp))
      (hsq.mdifferentiableAt (by simp))
    exact (isOrientationPreserving_crossSquash hρ hρ').prodMap
      (isOrientationPreserving_id heightOrientation)
      ((contMDiff_crossSquash ρ).mdifferentiable (by simp)) mdifferentiable_id x
  · rintro _ ⟨⟨z, h⟩, rfl⟩
    obtain ⟨v, hv, ev⟩ := hcross z
    show plumbTorus ψ₁ ψ₂ δ (crossSquash ρ z, h) ∈ U
    rw [← ev]
    show plumbTorus ψ₁ ψ₂ δ (angleCover (v, h)) ∈ U
    rw [hp.plumbTorus_angleCover]
    exact hmem _ (plumbDomain_of_band hδ hv h)

end Canon.Skein.Slide

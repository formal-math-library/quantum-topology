import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Invariant
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation

/-!
# The punctured torus plumbed into the thickened twice-punctured disc

The surface `(3/2 (e^{iθ} - e^{iφ}), 1/2 + a (sin θ + sin φ))` maps the two axes of the torus to
circles around one puncture each that touch at the origin. Near the part of the torus where
`tan² (θ/2) tan² (φ/2) ≤ 1/16` it is embedded and misses the punctures, so with its normal it
gives an embedding of the thickened punctured torus.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The surface at the point with cosines `c₁`, `c₂` and sines `s₁`, `s₂`. -/
def plumbSurface (a c₁ s₁ c₂ s₂ : ℝ) : (ℝ × ℝ) × ℝ :=
  ((3 / 2 * (c₁ - c₂), 3 / 2 * (s₁ - s₂)), 1 / 2 + a * (s₁ + s₂))

/-- Two thirds of the cross product of the two partial derivatives of the surface. -/
def plumbNormal (a c₁ s₁ c₂ s₂ : ℝ) : (ℝ × ℝ) × ℝ :=
  ((2 * a * c₁ * c₂, a * (s₁ * c₂ + c₁ * s₂)), 3 / 2 * (s₁ * c₂ - c₁ * s₂))

/-- The surface in angle coordinates. -/
def plumbSurfaceAngle (a : ℝ) (v : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  plumbSurface a (cos v.1) (sin v.1) (cos v.2) (sin v.2)

/-- Its normal in angle coordinates. -/
def plumbNormalAngle (a : ℝ) (v : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  plumbNormal a (cos v.1) (sin v.1) (cos v.2) (sin v.2)

/-- The thickened surface in angle coordinates and heights, of thickness `d`. -/
def plumbAngle (a d : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  plumbSurfaceAngle a q.1 + (d * (q.2 - 1 / 2)) • plumbNormalAngle a q.1

/-- The thickened surface on the thickened torus. -/
def plumbTorus (a d : ℝ) (x : Torus × openUnitInterval) : (ℝ × ℝ) × ℝ :=
  plumbSurface a (x.1.1 : ℂ).re (x.1.1 : ℂ).im (x.1.2 : ℂ).re (x.1.2 : ℂ).im +
    (d * ((x.2 : ℝ) - 1 / 2)) •
      plumbNormal a (x.1.1 : ℂ).re (x.1.1 : ℂ).im (x.1.2 : ℂ).re (x.1.2 : ℂ).im

/-- The thickened surface as a map of the thickened punctured torus into the thickened disc. -/
def plumbMap (a d : ℝ) (x : punctured × openUnitInterval) :
    twicePuncturedDisc × openUnitInterval :=
  spaceToDisc (plumbTorus a d (puncturedInclusion x))

/-- The part of the punctured torus where the product of the squared tangents of the half angles
is at most `1/16`. -/
def plumbCore : Set punctured :=
  {p | (1 - ((p : Torus).1 : ℂ).re) * (1 - ((p : Torus).2 : ℂ).re) ≤
    1 / 16 * ((1 + ((p : Torus).1 : ℂ).re) * (1 + ((p : Torus).2 : ℂ).re))}

lemma re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith

lemma abs_re_le (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
  have h := re_sq_add_im_sq z
  constructor <;> nlinarith [sq_nonneg (z : ℂ).im]

lemma plumbTorus_angleCover (a d : ℝ) (y : (ℝ × ℝ) × openUnitInterval) :
    plumbTorus a d (angleCover y) = plumbAngle a d (planeToSpace y) := by
  simp [plumbTorus, plumbAngle, plumbSurfaceAngle, plumbNormalAngle, angleCover, planeToSpace,
    angleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma plumbTorus_flatten (a : ℝ) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (x : punctured × openUnitInterval) :
    plumbTorus a 1 (puncturedInclusion (Plumbing.flatten d x)) =
      plumbTorus a d (puncturedInclusion x) := by
  simp only [plumbTorus, puncturedInclusion, Prod.map_snd, Prod.map_fst, id_eq,
    Plumbing.coe_flatten hd]
  rw [show (1 : ℝ) * (1 / 2 + d * ((x.2 : ℝ) - 1 / 2) - 1 / 2) = d * ((x.2 : ℝ) - 1 / 2) by ring]
  rfl

lemma contMDiff_plumbTorus (a d : ℝ) : ContMDiff torusModel spaceModel ∞ (plumbTorus a d) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ fun x : Torus × openUnitInterval => (x.1.1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_fst)
  have h2 : ContMDiff torusModel 𝓘(ℝ, ℂ) ∞ fun x : Torus × openUnitInterval => (x.1.2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_fst)
  have h3 : ContMDiff torusModel 𝓘(ℝ) ∞ fun x : Torus × openUnitInterval => (x.2 : ℝ) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hP : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ =>
      plumbSurface a p.1.1.re p.1.1.im p.1.2.re p.1.2.im +
        (d * (p.2 - 1 / 2)) • plumbNormal a p.1.1.re p.1.1.im p.1.2.re p.1.2.im := by
    have r1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.re :=
      Complex.reCLM.contDiff.comp contDiff_fst.fst
    have i1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1.im :=
      Complex.imCLM.contDiff.comp contDiff_fst.fst
    have r2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.re :=
      Complex.reCLM.contDiff.comp contDiff_fst.snd
    have i2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2.im :=
      Complex.imCLM.contDiff.comp contDiff_fst.snd
    unfold plumbSurface plumbNormal
    fun_prop
  exact hP.contMDiff.comp ((h1.prodMk_space h2).prodMk_space h3)

lemma hasFDerivAt_plumbAngle (a d : ℝ) (q : (ℝ × ℝ) × ℝ) :
    ∃ D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt (plumbAngle a d) D q ∧
      (∀ c : ℝ, D (0, c) = (c * d) • plumbNormalAngle a q.1) ∧
      (q.2 = 1 / 2 →
        D ((1, 0), 0) = ((-(3 / 2 * sin q.1.1), 3 / 2 * cos q.1.1), a * cos q.1.1) ∧
        D ((0, 1), 0) = ((3 / 2 * sin q.1.2, -(3 / 2 * cos q.1.2)), a * cos q.1.2)) := by
  have hf : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q.1 :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q.1 :=
    hasFDerivAt_snd
  have hS : HasFDerivAt (plumbSurfaceAngle a) _ q.1 :=
    (((hf.cos.sub hs.cos).const_mul (3 / 2)).prodMk ((hf.sin.sub hs.sin).const_mul (3 / 2))).prodMk
      (((hf.sin.add hs.sin).const_mul a).const_add (1 / 2))
  have hN : DifferentiableAt ℝ (plumbNormalAngle a) q.1 := by
    unfold plumbNormalAngle plumbNormal
    fun_prop
  have h : HasFDerivAt (plumbAngle a d) _ q :=
    (hS.comp q hasFDerivAt_fst).add
      (((hasFDerivAt_snd.sub_const (1 / 2)).const_mul d).smul
          (hN.hasFDerivAt.comp q hasFDerivAt_fst))
  refine ⟨_, h, fun c => ?_, fun hq => ?_⟩
  · simp [smul_smul, mul_comm c d]
  · simp [hq]

lemma preservesOrientationAt_plumbMap {a : ℝ} (ha : a ≠ 0) {p : punctured} (hp : p ∈ plumbCore)
    (hmem : plumbTorus a 1 (puncturedInclusion (p, middleHeight)) ∈ discRegion) :
    PreservesOrientationAt (thickeningOrientation puncturedOrientation)
      (thickeningOrientation orientation) (plumbMap a 1) (p, middleHeight) := by
  set v : ℝ × ℝ := (Complex.arg (p : Torus).1, Complex.arg (p : Torus).2)
  have hv : angleMap 1 v = p :=
    Prod.ext (by simp [v, angleMap, Circle.exp_arg]) (by simp [v, angleMap, Circle.exp_arg])
  set y : (ℝ × ℝ) × openUnitInterval := (v, middleHeight)
  have hy : angleCover y = puncturedInclusion (p, middleHeight) := Prod.ext hv rfl
  have hq : (planeToSpace y).2 = 1 / 2 := rfl
  obtain ⟨D, hD, hz, hxy⟩ := hasFDerivAt_plumbAngle a 1 (planeToSpace y)
  have hmem' : plumbAngle a 1 (planeToSpace y) ∈ discRegion := by
    rwa [← plumbTorus_angleCover, hy]
  have hpos : 0 < triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) := by
    rw [(hxy hq).1, (hxy hq).2, show (((0, 0), 1) : (ℝ × ℝ) × ℝ) = (0, 1) from rfl, hz]
    simp only [plumbNormalAngle, plumbNormal, planeToSpace, y, triple, one_mul, one_smul]
    have hc : cos v.1 ≠ 0 ∨ cos v.2 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have h1 : ((p : Torus).1 : ℂ).re = cos v.1 := by
        rw [← hv]; simp [angleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have h2 : ((p : Torus).2 : ℂ).re = cos v.2 := by
        rw [← hv]; simp [angleMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have := hp
      simp only [plumbCore, Set.mem_ofPred_eq, h1, h2, hcon.1, hcon.2] at this
      norm_num at this
    have e1 := sin_sq_add_cos_sq v.1
    have e2 := sin_sq_add_cos_sq v.2
    set c₁ := cos v.1
    set c₂ := cos v.2
    set s₁ := sin v.1
    set s₂ := sin v.2
    have key : 0 < (2 * a * c₁ * c₂) ^ 2 + (a * (s₁ * c₂ + c₁ * s₂)) ^ 2 +
        (3 / 2 * (s₁ * c₂ - c₁ * s₂)) ^ 2 := by
      by_contra hk
      have z1 : a * (c₁ * c₂) = 0 := by
        nlinarith [sq_nonneg (a * (s₁ * c₂ + c₁ * s₂)),
          sq_nonneg (3 / 2 * (s₁ * c₂ - c₁ * s₂))]
      have z2 : a * (s₁ * c₂ + c₁ * s₂) = 0 := by
        nlinarith [sq_nonneg (2 * a * c₁ * c₂),
          sq_nonneg (3 / 2 * (s₁ * c₂ - c₁ * s₂))]
      have z3 : s₁ * c₂ - c₁ * s₂ = 0 := by
        nlinarith [sq_nonneg (2 * a * c₁ * c₂),
          sq_nonneg (a * (s₁ * c₂ + c₁ * s₂))]
      have z1' := (mul_eq_zero.1 z1).resolve_left ha
      have z2' := (mul_eq_zero.1 z2).resolve_left ha
      rcases hc with hc | hc
      · have h0 : c₂ = 0 := (mul_eq_zero.1 z1').resolve_left hc
        have h0' : s₂ = 0 :=
            (mul_eq_zero.1 (show c₁ * s₂ = 0 by rw [h0] at z2'; linarith)).resolve_left hc
        rw [h0, h0'] at e2
        norm_num at e2
      · have h0 : c₁ = 0 := (mul_eq_zero.1 z1').resolve_right hc
        have h0' : s₁ = 0 :=
            (mul_eq_zero.1 (show s₁ * c₂ = 0 by rw [h0] at z2'; linarith)).resolve_right hc
        rw [h0, h0'] at e1
        norm_num at e1
    calc (0 : ℝ) < 3 / 2 * ((2 * a * c₁ * c₂) ^ 2 + (a * (s₁ * c₂ + c₁ * s₂)) ^ 2 +
          (3 / 2 * (s₁ * c₂ - c₁ * s₂)) ^ 2) := mul_pos (by norm_num) key
      _ = _ := by ring
  have hG := preservesOrientationAt_spaceToDisc_comp hD hmem' hpos
  have hT : PreservesOrientationAt (thickeningOrientation Torus.orientation)
      (thickeningOrientation orientation) (spaceToDisc ∘ plumbTorus a 1) (angleCover y) := by
    refine PreservesOrientationAt.of_comp_right (f := angleCover)
      (isOrientationPreserving_angleCover y) (hG.congr (Filter.Eventually.of_forall fun z => ?_))
      ((mdifferentiableAt_spaceToDisc (by rw [hy]; exact hmem)).comp _
        ((contMDiff_plumbTorus a 1).mdifferentiableAt (by simp)))
      (contMDiff_angleCover.mdifferentiableAt (by simp))
    simp [plumbTorus_angleCover]
  rw [hy] at hT
  show PreservesOrientationAt _ _ ((spaceToDisc ∘ plumbTorus a 1) ∘ puncturedInclusion) _
  exact hT.comp (isOrientationPreserving_puncturedInclusion _)
    ((mdifferentiableAt_spaceToDisc hmem).comp _
      ((contMDiff_plumbTorus a 1).mdifferentiableAt (by simp)))
    (contMDiff_puncturedInclusion.mdifferentiableAt (by simp))

lemma plumbTorus_middle (a d : ℝ) (p : punctured) :
    plumbTorus a d (puncturedInclusion (p, middleHeight)) =
      plumbSurface a ((p : Torus).1 : ℂ).re ((p : Torus).1 : ℂ).im ((p : Torus).2 : ℂ).re
        ((p : Torus).2 : ℂ).im := by
  simp [plumbTorus, puncturedInclusion, show (middleHeight : ℝ) = 1 / 2 from rfl]

/-- Over the core the surface lies in the disc, away from the punctures. -/
lemma plumbTorus_middle_mem {a : ℝ} (ha : a ^ 2 ≤ 1 / 100) {p : punctured} (hp : p ∈ plumbCore)
    (d : ℝ) : plumbTorus a d (puncturedInclusion (p, middleHeight)) ∈ discRegion := by
  rw [plumbTorus_middle]
  have e1 := re_sq_add_im_sq (p : Torus).1
  have e2 := re_sq_add_im_sq (p : Torus).2
  have hp' := hp
  simp only [plumbCore, Set.mem_ofPred_eq] at hp'
  set c₁ := ((p : Torus).1 : ℂ).re
  set s₁ := ((p : Torus).1 : ℂ).im
  set c₂ := ((p : Torus).2 : ℂ).re
  set s₂ := ((p : Torus).2 : ℂ).im
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [plumbSurface]
    nlinarith [sq_nonneg (c₁ + c₂), sq_nonneg (s₁ + s₂)]
  iterate 2
    intro h
    simp only [plumbSurface, Prod.mk.injEq] at h
    obtain ⟨hx, hy⟩ := h
    have hs : s₁ = s₂ := by linarith
    rw [hs] at e1
    have hc : (c₁ - c₂) * (c₁ + c₂) = 0 := by linarith
    rcases mul_eq_zero.1 hc with h0 | h0
    · nlinarith
    · rw [show c₂ = -c₁ by linarith] at hp' hx
      nlinarith
  all_goals
    have hb : |a * (s₁ + s₂)| ≤ 1 / 5 := by
      rw [← sqrt_sq_eq_abs, sqrt_le_left (by norm_num), mul_pow]
      nlinarith [sq_nonneg (s₁ - s₂), sq_nonneg c₁, sq_nonneg c₂, sq_nonneg a,
        mul_le_mul_of_nonneg_right ha (sq_nonneg (s₁ + s₂))]
    rw [abs_le] at hb
    simp only [plumbSurface]
    linarith

lemma injOn_plumbMap {a : ℝ} (ha : a ^ 2 ≤ 1 / 100) (ha0 : a ≠ 0) :
    InjOn (plumbMap a 1) (plumbCore ×ˢ {middleHeight}) := by
  rintro ⟨p, _⟩ ⟨hp, rfl⟩ ⟨q, _⟩ ⟨hq, rfl⟩ h
  refine Prod.ext (Subtype.ext ?_) rfl
  have h' := injOn_spaceToDisc (plumbTorus_middle_mem ha hp 1) (plumbTorus_middle_mem ha hq 1) h
  rw [plumbTorus_middle, plumbTorus_middle] at h'
  simp only [plumbSurface, Prod.mk.injEq] at h'
  obtain ⟨⟨hc, hs⟩, hh⟩ := h'
  have hh' : ((p : Torus).1 : ℂ).im + ((p : Torus).2 : ℂ).im =
      ((q : Torus).1 : ℂ).im + ((q : Torus).2 : ℂ).im :=
    mul_left_cancel₀ ha0 (by linarith)
  have hs1 : ((p : Torus).1 : ℂ).im = ((q : Torus).1 : ℂ).im := by linarith
  have hs2 : ((p : Torus).2 : ℂ).im = ((q : Torus).2 : ℂ).im := by linarith
  have e1 := re_sq_add_im_sq (p : Torus).1
  have e2 := re_sq_add_im_sq (p : Torus).2
  have f1 := re_sq_add_im_sq (q : Torus).1
  have f2 := re_sq_add_im_sq (q : Torus).2
  rw [hs1] at e1
  rw [hs2] at e2
  obtain ⟨hr1, hr2⟩ : ((p : Torus).1 : ℂ).re = ((q : Torus).1 : ℂ).re ∧
      ((p : Torus).2 : ℂ).re = ((q : Torus).2 : ℂ).re := by
    have hp' := hp
    have hq' := hq
    simp only [plumbCore, Set.mem_ofPred_eq] at hp' hq'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show ((q : Torus).1 : ℂ).re ^ 2 =
      ((p : Torus).1 : ℂ).re ^ 2 by linarith) with h1 | h1
    · exact ⟨h1.symm, by linarith⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show ((q : Torus).2 : ℂ).re ^ 2 =
        ((p : Torus).2 : ℂ).re ^ 2 by linarith) with h2 | h2
      · exact ⟨by linarith, h2.symm⟩
      · have h12 : ((p : Torus).1 : ℂ).re = ((p : Torus).2 : ℂ).re := by linarith
        rw [h1, h2, ← h12] at hq'
        rw [← h12] at hp'
        exfalso
        nlinarith [sq_nonneg (((p : Torus).1 : ℂ).re)]
  exact Prod.ext (Subtype.ext (Complex.ext hr1 hs1)) (Subtype.ext (Complex.ext hr2 hs2))

lemma isCompact_plumbCore : IsCompact plumbCore := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' plumbCore = {z : Torus | (1 - (z.1 : ℂ).re) * (1 - (z.2 : ℂ).re) ≤
      1 / 16 * ((1 + (z.1 : ℂ).re) * (1 + (z.2 : ℂ).re))} := by
    refine Subset.antisymm
        (by rintro _ ⟨p, hp, rfl⟩; exact hp) fun z hz => ⟨⟨z, fun h => ?_⟩, hz, rfl⟩
    rw [mem_singleton_iff] at h
    subst h
    simp [puncture, Circle.coe_exp] at hz
    norm_num at hz
  rw [he]
  exact (isClosed_le (by fun_prop) (by fun_prop)).isCompact

lemma axes_subset_plumbCore : Plumbing.axes ⊆ plumbCore := fun p hp => by
  simp only [plumbCore, Set.mem_ofPred_eq]
  have h1 := abs_re_le (p : Torus).1
  have h2 := abs_re_le (p : Torus).2
  have h : (0 : ℝ) ≤ 1 / 16 * ((1 + ((p : Torus).1 : ℂ).re) * (1 + ((p : Torus).2 : ℂ).re)) := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 + ((p : Torus).1 : ℂ).re by linarith)
      (show (0 : ℝ) ≤ 1 + ((p : Torus).2 : ℂ).re by linarith)
    positivity
  rcases hp with hp | hp <;> simp [hp] <;> simpa [hp] using h

lemma mapsTo_onPunctured_plumbCore (P : Plumbing.Push) (s : ℝ) :
    MapsTo (P.onPunctured s) plumbCore plumbCore := fun p hp => by
  obtain ⟨m1, m2⟩ := P.re_le_re_onPunctured s p
  simp only [plumbCore, Set.mem_ofPred_eq] at hp ⊢
  have h1 := abs_re_le (p : Torus).1
  have h2 := abs_re_le (p : Torus).2
  have g1 := abs_re_le (P.onPunctured s p : Torus).1
  have g2 := abs_re_le (P.onPunctured s p : Torus).2
  refine (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)).trans (hp.trans ?_)
  gcongr <;> linarith

/-- **The plumbing.** For `a = ±1/10` some thickness `d` gives an orientation preserving embedding
of the thickened punctured torus into the thickened disc that takes links over the core to the
links of the thickened surface, up to isotopy. -/
theorem exists_plumbing {a : ℝ} (ha : a ^ 2 = 1 / 100) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃
        (Φ : punctured × openUnitInterval → twicePuncturedDisc × openUnitInterval)
      (hΦ : ContMDiff torusModel discModel ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (thickeningOrientation orientation) Φ),
      ∀ (n : ℕ) (V : Fin n → ℝ → ℝ × ℝ) (Z : Fin n → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
        (h : IsAngleLink V Z) (hp : ∀ i t, angleMap 1 (V i t) ∈ punctured),
        (∀ i t, (⟨_, hp i t⟩ : punctured) ∈ plumbCore) →
        ∀ hW : IsDiscSpaceLink (fun i t => plumbAngle a d (V i t, Z i t))
          fun i t => (c * d) • plumbNormalAngle a (V i t),
        ((puncturedLink c hc h hp).map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic hW.link := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
  let O : Set (punctured × openUnitInterval) :=
    (fun x => plumbTorus a 1 (puncturedInclusion x)) ⁻¹' discRegion
  have hinc : ContMDiff torusModel spaceModel ∞
      fun x : punctured × openUnitInterval => plumbTorus a 1 (puncturedInclusion x) :=
    (contMDiff_plumbTorus a 1).comp contMDiff_puncturedInclusion
  have hO : IsOpen O := isOpen_discRegion.preimage hinc.continuous
  have hs : ContMDiffOn torusModel discModel ∞ (plumbMap a 1) O :=
    contMDiffOn_spaceToDisc.comp hinc.contMDiffOn fun x hx => hx
  obtain ⟨d, hd, Φ, hΦ, hΦinj, hΦo, hiso⟩ := Plumbing.exists_embedding_of_invariant
    (o := thickeningOrientation orientation) isCompact_plumbCore axes_subset_plumbCore
    mapsTo_onPunctured_plumbCore hO
    (by rintro ⟨p, _⟩ ⟨hp, rfl⟩; exact plumbTorus_middle_mem ha.le hp 1) hs
    (injOn_plumbMap ha.le ha0)
    (by rintro ⟨p, _⟩ ⟨hp, rfl⟩
        exact preservesOrientationAt_plumbMap ha0 hp (plumbTorus_middle_mem ha.le hp 1))
  refine ⟨d, hd, Φ, hΦ, hΦinj, hΦo, fun n V Z c hc h hp hK hW => hiso _ ?_ _ ?_⟩
  · intro x hx
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    show (toPunctured (V i t) : punctured) ∈ plumbCore
    rw [show toPunctured (V i t) = ⟨_, hp i t⟩ from Subtype.ext (coe_toPunctured (hp i t))]
    exact hK i t
  · rw [IsDiscSpaceLink.support_link, FramedLink.support]
    simp only [image_iUnion, ← range_comp]
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show spaceFramed _ _ = tangentMap torusModel discModel (plumbMap a 1)
      (tangentMap torusModel torusModel (Plumbing.flatten d) (puncturedPoint c (V i t) (Z i t)))
    set y : (ℝ × ℝ) × openUnitInterval := (V i t, toHeight (Z i t))
    have hz : planeToSpace y = (V i t, Z i t) := Prod.ext rfl (coe_toHeight (h.height_mem i t))
    obtain ⟨D, hD, hDz, -⟩ := hasFDerivAt_plumbAngle a d (planeToSpace y)
    have hy : plumbAngle a d (planeToSpace y) ∈ discRegion := hz ▸ hW.mem i t
    have hinc' : puncturedInclusion (toPunctured (V i t), toHeight (Z i t)) = angleCover y :=
      Prod.ext (coe_toPunctured (hp i t)) rfl
    have hmem : plumbTorus a d (angleCover y) ∈ discRegion := by rwa [plumbTorus_angleCover]
    have hflat : ContMDiff torusModel torusModel ∞ (Plumbing.flatten d) := by
      refine contMDiff_fst.prodMk ?_
      rw [Skein.contMDiff_iff_val]
      simp only [fun x : punctured × openUnitInterval => Plumbing.coe_squeezeHeight hd 1 x.2]
      exact (contDiff_const.add (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).contMDiff.comp
          (contMDiff_subtype_val.comp contMDiff_snd)
    have hmem1 : Plumbing.flatten d (puncturedPoint c (V i t) (Z i t)).proj ∈ O := by
      show plumbTorus a 1 (puncturedInclusion _) ∈ discRegion
      rw [plumbTorus_flatten a hd]
      show plumbTorus a d (puncturedInclusion (toPunctured (V i t), toHeight (Z i t))) ∈ _
      rwa [hinc']
    rw [← tangentMap_comp_at _ ((hs.contMDiffAt (hO.mem_nhds hmem1)).mdifferentiableAt (by simp))
      (hflat.mdifferentiableAt (by simp)),
      show plumbMap a 1 ∘ Plumbing.flatten d =
        (spaceToDisc ∘ plumbTorus a d) ∘ puncturedInclusion from
          funext fun x => congrArg spaceToDisc (plumbTorus_flatten a hd x),
      tangentMap_comp_at _ ((mdifferentiableAt_spaceToDisc
          (show plumbTorus a d (puncturedInclusion
            (toPunctured (V i t), toHeight (Z i t))) ∈ discRegion by rwa [hinc'])).comp _
          ((contMDiff_plumbTorus a d).mdifferentiableAt (by simp)))
        (contMDiff_puncturedInclusion.mdifferentiableAt (by simp)),
      tangentMap_puncturedPoint c (Z i t) (hp i t)]
    have hcover : framedPoint c (V i t) (Z i t) =
        tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) torusModel angleCover ⟨y, ((0 : ℝ × ℝ), c)⟩ := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), c) =
        mfderiv _ _ (Prod.map (angleMap 1) id) y ((0 : ℝ × ℝ), c)
      rw [mfderiv_prodMap ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      exact Prod.ext (ContinuousLinearMap.map_zero _).symm rfl
    rw [hcover, ← tangentMap_comp_at _ ((mdifferentiableAt_spaceToDisc hmem).comp _
        ((contMDiff_plumbTorus a d).mdifferentiableAt (by simp)))
      (contMDiff_angleCover.mdifferentiableAt (by simp)),
      show (spaceToDisc ∘ plumbTorus a d) ∘ angleCover = spaceToDisc ∘ plumbAngle a d ∘ planeToSpace
        from funext fun z => congrArg spaceToDisc (plumbTorus_angleCover a d z)]
    refine Bundle.TotalSpace.ext
      (by show spaceToDisc _ = spaceToDisc (plumbAngle a d (planeToSpace y)); rw [hz])
      (heq_of_eq ?_)
    refine ((DFunLike.congr_fun (differential_spaceToDisc (hW.mem i t))
      ((c * d) • plumbNormalAngle a (V i t))).trans ?_)
    refine ((DFunLike.congr_fun (differential_spaceToDisc_comp hD hy)
        ((0 : ℝ × ℝ), c)).trans ?_).symm
    rw [hDz, hz]
    rfl

end Canon.Skein.TwicePuncturedDisc

end

import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.PlanarTrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CoreSqueeze
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneTransport

/-!
# Straightened curves are integral as soon as the core is

If the class of the core of the region of genus one is integral in the quotient algebra of that
region, then so is the class of every simple closed curve of a planar region that some
diffeomorphism of the plane makes round.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein.Torus (planeManifoldOrientation)
open Skein.Plumbing (radiusSq contDiff_radiusSq)

/-- The core of the region of genus one as a map to the plane. -/
def coreMap (t : ℝ) : ℝ × ℝ :=
  holeCentre + (3 / 2 : ℝ) • Skein.PlanarCircle.circleCurve t

lemma radiusSq_coreMap (t : ℝ) : radiusSq (coreMap t - holeCentre) = 9 / 4 := by
  simp [coreMap, radiusSq, Skein.PlanarCircle.circleCurve, Prod.smul_def]
  linear_combination (9 / 4 : ℝ) * Real.sin_sq_add_cos_sq (2 * π * t)

lemma exists_coreMap_eq {q : ℝ × ℝ} (h : radiusSq (q - holeCentre) = 9 / 4) :
    ∃ t, coreMap t = q := by
  set z : ℂ := ⟨(q.1 - 3) * (2 / 3), q.2 * (2 / 3)⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp [radiusSq, holeCentre] at h
    simp [z]
    linear_combination (4 / 9 : ℝ) * h
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have e : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by field_simp
  refine Prod.ext ?_ ?_ <;>
    simp [coreMap, holeCentre, Skein.PlanarCircle.circleCurve, e, Complex.cos_arg hz0,
      Complex.sin_arg, hz, z] <;> ring

lemma coreMap_mem (t : ℝ) : coreMap t ∈ planarRegion 1 := by
  have h : ((coreMap t).1 - 3) ^ 2 + (coreMap t).2 ^ 2 = 9 / 4 := by
    simpa [radiusSq, holeCentre] using radiusSq_coreMap t
  have h1 : (coreMap t).1 ≤ 9 / 2 := by nlinarith [sq_nonneg (coreMap t).2]
  refine mem_planarRegion.2 ⟨by norm_num; nlinarith, fun i => ?_⟩
  simp only [Fin.val_eq_zero, Nat.cast_zero, zero_add, mul_one]
  nlinarith

/-- The core of the region of genus one. -/
def coreCurve : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion 1) where
  toFun t := ⟨coreMap t, coreMap_mem t⟩
  contMDiff_toFun t := (ContMDiffWithinAt.subtypeVal_comp_iff _
      (fun t => (⟨coreMap t, coreMap_mem t⟩ : planarRegion 1)) univ t).1
    ((contDiff_const.add (Skein.PlanarCircle.contDiff_circleCurve.const_smul _)).contMDiff t)
  periodic t := Subtype.ext (by simp [coreMap, Skein.PlanarCircle.circleCurve, mul_add])
  injective_mod s t h := by
    have h' : (3 / 2 : ℝ) • Skein.PlanarCircle.circleCurve s =
        (3 / 2 : ℝ) • Skein.PlanarCircle.circleCurve t :=
      add_left_cancel (congrArg Subtype.val h :)
    have h'' := smul_right_injective (ℝ × ℝ) (by norm_num : (3 / 2 : ℝ) ≠ 0) h'
    simp only [Skein.PlanarCircle.circleCurve, Prod.mk.injEq] at h''
    obtain ⟨k, hk⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub (ψ := 2 * π * s) (θ := 2 * π * t)).1
      (Real.Angle.cos_sin_inj h''.1.symm h''.2.symm)
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩
  immersion t h := by
    set f : ℝ → planarRegion 1 := fun t => ⟨coreMap t, coreMap_mem t⟩
    have hf' : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f t :=
      (ContMDiffWithinAt.subtypeVal_comp_iff _ f univ t).1
        ((contDiff_const.add (Skein.PlanarCircle.contDiff_circleCurve.const_smul
          (3 / 2 : ℝ))).contMDiff t)
    have hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) f t := hf'.mdifferentiableAt (by simp)
    have hd := mfderiv_comp_apply (g := (Subtype.val : planarRegion 1 → ℝ × ℝ)) (f := f) t
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hf (1 : ℝ)
    rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) f t (1 : ℝ) = 0 from h, map_zero] at hd
    have hd' : HasDerivAt (Subtype.val ∘ f) ((3 / 2 : ℝ) •
        ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) : ℝ × ℝ)) t :=
      ((Skein.PlanarCircle.hasDerivAt_circleCurve t).const_smul (3 / 2 : ℝ)).const_add holeCentre
    rw [hd'.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
    replace hd : (1 : ℝ) • ((3 / 2 : ℝ) •
        ((-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) : ℝ × ℝ)) = 0 := hd
    simp [Prod.ext_iff, Real.pi_ne_zero] at hd
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp [hd] at this

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- If the core is integral in the quotient algebra of the region of genus one, so is every
simple closed curve of a planar region that an orientation preserving diffeomorphism of the plane
makes round. -/
theorem isIntegral_flatLift_of_positive
    (hcore : IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift)))
    {n : ℕ} (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion n)) {h l : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ ∞ h) (hl : ContDiff ℝ ∞ l) (hlh : Function.LeftInverse l h)
    (hhl : Function.RightInverse l h)
    (hho : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation h)
    (hγ : h '' {q | radiusSq (q - holeCentre) = 9 / 4} = Subtype.val '' γ.range) :
    IsIntegral R (Ideal.Quotient.mk (regionIdeal n R A) (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  -- a band around the core is carried into the region
  have hV : IsOpen (h ⁻¹' planarRegion n) := (planarRegion n).isOpen.preimage hh.continuous
  have hr : Continuous fun q : ℝ × ℝ => radiusSq (q - holeCentre) :=
    (contDiff_radiusSq.comp (contDiff_id.sub contDiff_const)).continuous
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0,
      {q | |radiusSq (q - holeCentre) - 9 / 4| < δ} ⊆ h ⁻¹' planarRegion n := by
    let K := {q : ℝ × ℝ | radiusSq (q - holeCentre) ≤ 4} \ h ⁻¹' planarRegion n
    have hK : IsCompact K := by
      refine (Metric.isCompact_of_isClosed_isBounded (isClosed_le hr continuous_const) ?_).diff hV
      refine (Metric.isBounded_closedBall (x := holeCentre) (r := 2)).subset fun q hq => ?_
      simp only [radiusSq, mem_ofPred_eq] at hq
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        max_le_iff, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    have hpos : ∀ q ∈ K, 0 < |radiusSq (q - holeCentre) - 9 / 4| := fun q hq => by
      refine abs_pos.2 (sub_ne_zero.2 fun he => hq.2 ?_)
      obtain ⟨x, -, hx⟩ : h q ∈ Subtype.val '' γ.range := hγ ▸ mem_image_of_mem h he
      show h q ∈ planarRegion n
      exact hx ▸ x.2
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · refine ⟨7 / 4, by norm_num, fun q hq => by_contra fun hn => ?_⟩
      have hq' : |radiusSq (q - holeCentre) - 9 / 4| < 7 / 4 := hq
      exact (hKe ▸ notMem_empty q) ⟨by show _ ≤ (4 : ℝ); linarith [(abs_lt.1 hq').2], hn⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hKn
        ((hr.sub (continuous_const (y := (9 / 4 : ℝ)))).abs.continuousOn)
      refine ⟨min (7 / 4) |radiusSq (q₀ - holeCentre) - 9 / 4|,
        lt_min (by norm_num) (hpos q₀ hq₀), fun q hq => by_contra fun hn => ?_⟩
      have hq' : |radiusSq (q - holeCentre) - 9 / 4| <
          min (7 / 4) |radiusSq (q₀ - holeCentre) - 9 / 4| := hq
      obtain ⟨hl', hr'⟩ := lt_min_iff.1 hq'
      have h4 : radiusSq (q - holeCentre) ≤ 4 := by linarith [(abs_lt.1 hl').2]
      exact hr'.not_ge (isMinOn_iff.1 hmin q ⟨h4, hn⟩)
  obtain ⟨s, u, hs, hu, hus, hsu, hso, hfix, hmaps⟩ := exists_coreSqueeze hδ
  -- the composite carries the whole region of genus one into the region, and the core to `γ`
  have hk : ContDiff ℝ ∞ (h ∘ s) := hh.comp hs
  have hkl : ContDiff ℝ ∞ (u ∘ l) := hu.comp hl
  have hk1 : Function.LeftInverse (u ∘ l) (h ∘ s) := hlh.comp hus
  have hk2 : Function.RightInverse (u ∘ l) (h ∘ s) := hhl.comp hsu
  have hko : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation (h ∘ s) :=
    hho.comp hso (hh.contMDiff.mdifferentiable (by simp)) (hs.contMDiff.mdifferentiable (by simp))
  have hM : MapsTo (h ∘ s) (planarRegion 1) (planarRegion n) := fun q hq => hband (hmaps hq)
  have himm := (isOrientationPreserving_regionLift hk hko hM).injective_mfderiv
  let γ' : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion n) :=
    { toFun := regionLift hM ∘ coreCurve.toFun
      contMDiff_toFun := (contMDiff_regionLift hk hM).comp coreCurve.contMDiff_toFun
      periodic := coreCurve.periodic.comp _
      injective_mod := fun a b e =>
        coreCurve.injective_mod a b (regionLift_injective hk1 hM e)
      immersion := fun t e => coreCurve.immersion t (himm _ (((mfderiv_comp_apply t
        ((contMDiff_regionLift hk hM).mdifferentiableAt (by simp))
        (coreCurve.contMDiff_toFun.mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans e).trans
          (map_zero _).symm)) }
  have hrange : γ'.range = γ.range := by
    refine Subtype.val_injective.image_injective ?_
    rw [← hγ]
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨coreMap t, radiusSq_coreMap t, ?_⟩
      show h (coreMap t) = h (s (coreMap t))
      rw [hfix _ (radiusSq_coreMap t)]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, rfl⟩ := exists_coreMap_eq hq
      refine ⟨γ' t, ⟨t, rfl⟩, ?_⟩
      show h (s (coreMap t)) = h (coreMap t)
      rw [hfix _ hq]
  have := isIntegral_regionAlgHom hk hkl hk1 hk2 hko hM R A hcore
  rwa [regionAlgHom, SkeinAlgebra.map_mk_flatLift R A (contMDiff_regionLift hk hM) _ _ coreCurve γ'
      (fun t => rfl), SkeinAlgebra.mk_eq_of_isIsotopic _ R A
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange)] at this

/-- If the core is integral in the quotient algebra of the region of genus one, so is every
simple closed curve of a planar region that a diffeomorphism of the plane makes round. -/
theorem isIntegral_flatLift_of_diffeomorphism
    (hcore : IsIntegral R (Ideal.Quotient.mk (regionIdeal 1 R A)
      (SkeinAlgebra.mk _ R A coreCurve.flatLift)))
    {n : ℕ} (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (planarRegion n)) {h l : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ ∞ h) (hl : ContDiff ℝ ∞ l) (hlh : Function.LeftInverse l h)
    (hhl : Function.RightInverse l h)
    (hγ : h '' {q | radiusSq (q - holeCentre) = 9 / 4} = Subtype.val '' γ.range) :
    IsIntegral R (Ideal.Quotient.mk (regionIdeal n R A) (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  let ρ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -q.2)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_fst.prodMk contDiff_snd.neg
  have hρρ : Function.LeftInverse ρ ρ := fun q => by simp [ρ]
  have hb : ∀ y, Function.Bijective (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h y) := fun y =>
    bijective_differential_of_leftInverse (hh.contMDiff.mdifferentiableAt (by simp))
      (hl.contMDiff.mdifferentiableAt (by simp)) hlh
  rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation)
      (o' := planeManifoldOrientation) (hb 0) with h0 | h0
  · exact isIntegral_flatLift_of_positive hcore γ hh hl hlh hhl (fun y =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun z _ => (hh.contMDiff.of_le (by simp)).contMDiffAt) (fun z _ => hb z) (mem_univ _) h0
        (mem_univ y)) hγ
  · have hneg : ∀ y, PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation)
        h y := fun y =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun z _ => (hh.contMDiff.of_le (by simp)).contMDiffAt) (fun z _ => hb z) (mem_univ _) h0
        (mem_univ y)
    let e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hρo : ∀ y, PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation)
        ρ y := fun y => by
      refine (preservesOrientationAt_or_neg (bijective_differential_of_leftInverse
        (hρ.contMDiff.mdifferentiableAt (by simp)) (hρ.contMDiff.mdifferentiableAt (by simp))
        hρρ)).resolve_left fun hp => ?_
      have hd : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ρ y = e := by
        show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _ = _
        rw [mfderiv_eq_fderiv]
        exact e.fderiv
      have hp' : PreservesOrientation (e : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) Skein.Torus.planeOrientation
          Skein.Torus.planeOrientation := by
        rw [← hd]
        exact hp
      have hdet := (preservesOrientation_self_iff_det_pos _ _).1 hp'
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at hdet
      simp [LinearMap.toMatrix_apply, e] at hdet
      linarith
    refine isIntegral_flatLift_of_positive hcore γ (hh.comp hρ) (hρ.comp hl) (hlh.comp hρρ)
      (hhl.comp hρρ) (fun y => ?_) ?_
    · exact (preservesOrientationAt_neg_left_iff.2 (hneg (ρ y))).comp (hρo y)
        (hh.contMDiff.mdifferentiableAt (by simp)) (hρ.contMDiff.mdifferentiableAt (by simp))
    · rw [image_comp, ← hγ]
      congr 1
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        simpa [ρ, radiusSq, holeCentre] using hp
      · exact fun hq => ⟨ρ q, by simpa [ρ, radiusSq, holeCentre] using hq, hρρ q⟩

end Canon.BHMVPlanar

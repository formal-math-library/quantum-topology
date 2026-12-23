/-
Tests for smooth monopoles and gauge equivalence of smooth configurations.
-/
import Canon.SeibergWitten.MonopoleGaugeEquivalent
import Canon.SeibergWitten.Count.Sanity
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.MonopoleEquations
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.Lemmas.SeibergWitten.PillowFieldHalfSpace
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Tests for monopoles and gauge equivalence

On every closed three-manifold with a frame and a smooth field without zeros:

* gauge equivalence is an equivalence relation on all smooth configurations, it keeps the length
  of the spinor, and it carries monopoles to monopoles, for every perturbation;
* smooth gauge equivalence gives gauge equivalence of the configurations of class `L²_1`
  (`SeibergWitten.GaugeEquivalent`), and for a continuous perturbation the smooth monopoles are
  the monopoles of class `L²_1` (`SeibergWitten.IsMonopole`) which are smooth;
* a monopole determines its perturbation.

On the flat three-torus, for the third coordinate field:

* two reducible configurations with constant gauge fields are unperturbed monopoles, gauge
  equivalent exactly when the difference lies in `4 π ℤ³`;
* the spinor `1` goes to `conj γ` under a character `γ`, and is not equivalent to `1 / 2`;
* for `(t² / 4) • θ⁰ ∧ θ¹` with `t ≠ 0` the constant spinor `t` is a monopole, every monopole is
  gauge equivalent to it, and it is not an unperturbed monopole;
* the spinor `1` with a gauge field `A₀ + i θ⁰` is a monopole for no perturbation.

For the pillowcase field, a turning field of the torus and the half-turn manifold, perturbed
equations pin the curvature of `A₀`, the spin connection and the sign of `η`.
-/

namespace SeibergWitten

open scoped Manifold ContDiff ComplexConjugate Real
open Set Quaternion Manifold MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  {hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))}
  {hu0 : ∀ x, u x ≠ 0} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {c c' c'' : SmoothConfiguration I M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Gauge equivalence does not look at the perturbation. -/
theorem monopoleGaugeEquivalence_snd_congr :
    (monopoleGaugeEquivalence he u hu hu0 η).2 = (monopoleGaugeEquivalence he u hu hu0 η').2 :=
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **Gauge equivalence is an equivalence relation** on all smooth configurations: the constant
`1`, the conjugate and the product of gauge transformations witness the three laws. -/
theorem monopoleGaugeEquivalence_snd_equivalence :
    Equivalence (monopoleGaugeEquivalence he u hu hu0 η).2 := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, contMDiff_const, fun x => by simp, fun x => ⟨?_, fun i => ?_⟩⟩
    · simp [spinorSMul]
    · simp [frameDeriv_fun_const]
  · rintro c c' ⟨γ, hγ, h1, h⟩
    refine ⟨fun x => conj (γ x), (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ,
      fun x => by simpa using h1 x, fun x => ?_⟩
    have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj (h1 x)
    have hinv' : (conj (γ x))⁻¹ = γ x := by rw [← hinv, inv_inv]
    have hd : ∀ i, frameDeriv e i (fun y => conj (γ y)) x = conj (frameDeriv e i γ x) := fun i =>
      frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ.mdifferentiableAt (by simp))
    refine ⟨?_, fun i => ?_⟩
    · have hn := direction_sq_add_sq_add_sq he u (hu0 x)
      have hq : ‖(γ x)⁻¹‖ = 1 := by rw [norm_inv, h1 x, inv_one]
      have h3 := spinorSMul_inv_cancel hn hq (c x).1
      rw [inv_inv] at h3
      rw [(h x).1, hinv', h3]
    · rw [(h x).2 i, hd i, hinv, hinv']
      have : (γ x * conj (frameDeriv e i γ x)).im = -(conj (γ x) * frameDeriv e i γ x).im := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [this]
      ring
  · rintro c c' c'' ⟨γ, hγ, h1, h⟩ ⟨δ, hδ, g1, g⟩
    refine ⟨fun x => γ x * δ x, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hγ hδ,
      fun x => by simp [h1 x, g1 x], fun x => ?_⟩
    have hn := direction_sq_add_sq_add_sq he u (hu0 x)
    have hd : ∀ i, frameDeriv e i (fun y => γ y * δ y) x =
        γ x * frameDeriv e i δ x + frameDeriv e i γ x * δ x := fun i =>
      frameDeriv_fun_mul e i (hγ.mdifferentiableAt (by simp)) (hδ.mdifferentiableAt (by simp))
    have hγ0 : γ x ≠ 0 := fun h0 => by simpa [h0] using h1 x
    have hδ0 : δ x ≠ 0 := fun h0 => by simpa [h0] using g1 x
    refine ⟨?_, fun i => ?_⟩
    · rw [(g x).1, (h x).1, mul_inv, mul_comm, spinorSMul_mul _ hn]
    · rw [(g x).2 i, (h x).2 i, hd i]
      have : (γ x * δ x)⁻¹ * (γ x * frameDeriv e i δ x + frameDeriv e i γ x * δ x) =
          (δ x)⁻¹ * frameDeriv e i δ x + (γ x)⁻¹ * frameDeriv e i γ x := by
        field_simp
      rw [this, Complex.add_im]
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Gauge equivalent configurations have spinors of equal length at every point. -/
theorem monopoleGaugeEquivalence_snd_normSq_eq
    (h : (monopoleGaugeEquivalence he u hu hu0 η).2 c c') (x : M) :
    normSq (c' x).1 = normSq (c x).1 := by
  obtain ⟨γ, -, h1, h⟩ := h
  have hw : (γ x)⁻¹.re * (γ x)⁻¹.re + (γ x)⁻¹.im * (γ x)⁻¹.im = 1 := by
    rw [← Complex.normSq_apply, map_inv₀, Complex.normSq_eq_norm_sq, h1 x]
    norm_num
  have hn := direction_sq_add_sq_add_sq he u (hu0 x)
  have h2 : normSq (((γ x)⁻¹.re : ℍ[ℝ]) - (γ x)⁻¹.im • imQ (direction he u x)) = 1 := by
    generalize (γ x)⁻¹ = w at hw ⊢
    rw [normSq_def']
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination hw + w.im ^ 2 * hn
  rw [(h x).1, spinorSMul, map_mul, h2, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **The perturbation of a monopole is determined**: the components of `∗η` are given by the
configuration. -/
theorem monopoleGaugeEquivalence_fst_perturbation_unique
    (h : (monopoleGaugeEquivalence he u hu hu0 η).1 c)
    (h' : (monopoleGaugeEquivalence he u hu hu0 η').1 c) (x : M) (k : Fin 3) :
    η x ![e (k + 1) x, e (k + 2) x] = η' x ![e (k + 1) x, e (k + 2) x] := by
  linarith [(h x).2 k, (h' x).2 k]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The monopole condition is the vanishing at every point of the Seiberg-Witten map of the
library on the classical jet. -/
theorem monopoleGaugeEquivalence_fst_iff_seibergWittenAt :
    (monopoleGaugeEquivalence he u hu hu0 η).1 c ↔
      ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0 := by
  refine forall_congr' fun x => ?_
  simp only [seibergWittenAt, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
    Pi.zero_apply, sub_eq_zero]
  exact and_congr Iff.rfl (forall_congr' fun k => eq_comm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Gauge invariance.**  A configuration gauge equivalent to a monopole is a monopole of the
same perturbation. -/
theorem monopoleGaugeEquivalence_fst_of_snd
    (h : (monopoleGaugeEquivalence he u hu hu0 η).1 c)
    (h' : (monopoleGaugeEquivalence he u hu hu0 η).2 c c') :
    (monopoleGaugeEquivalence he u hu hu0 η).1 c' := by
  rw [monopoleGaugeEquivalence_fst_iff_seibergWittenAt] at h ⊢
  obtain ⟨γ, hγ, h1, hg⟩ := h'
  set n : M → Fin 3 → ℝ := direction he u with hn_def
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) :=
    fun i => contMDiff_totalSpace_of_isLocalFrameOn he i
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  set θ : M → Fin 3 → ℝ := fun x i => (conj (γ x) * frameDeriv e i γ x).im with hθ_def
  have hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ := contMDiff_pi_space.2 fun i =>
    Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hz
      (contMDiff_frameDeriv (hei i) hγ))
  obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
    ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => imQ (n x)) := by
    simpa only [← hL, Function.comp_def] using L.contMDiff.comp (contMDiff_direction he u hu hu0)
  set q : M → ℍ[ℝ] := fun x => ((conj (γ x)).re : ℍ[ℝ]) - (conj (γ x)).im • imQ (n x) with hq_def
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := by
    have hone : q = fun x => (conj (γ x)).re • (1 : ℍ[ℝ]) - (conj (γ x)).im • imQ (n x) := by
      funext x
      rw [hq_def, ← Quaternion.coe_mul_eq_smul, mul_one]
    rw [hone]
    exact ((Complex.reCLM.contMDiff.comp hz).smul contMDiff_const).sub
      ((Complex.imCLM.contMDiff.comp hz).smul hN)
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (c x).1) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp c.contMDiff
  have ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => (c x).2) :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp c.contMDiff
  have hS : (fun y => (c' y).1) = fun y => (c y).1 * q y := funext fun y => by
    rw [(hg y).1, Complex.inv_eq_conj (h1 y)]
    rfl
  have hA : (fun y => (c' y).2) = fun y => (c y).2 + (2 : ℝ) • θ y := funext fun y => by
    funext i
    rw [(hg y).2 i, Complex.inv_eq_conj (h1 y)]
    simp [hθ_def]
  intro x
  have hdc : ∀ (f : SmoothConfiguration I M) j, frameDeriv e j f x =
      (frameDeriv e j (fun y => (f y).1) x, frameDeriv e j (fun y => (f y).2) x) := fun f j =>
    Prod.ext (frameDeriv_clm_apply e j (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (f.contMDiff.mdifferentiableAt (by simp))).symm
      (frameDeriv_clm_apply e j (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (f.contMDiff.mdifferentiableAt (by simp))).symm
  have hdq : ∀ j, frameDeriv e j q x =
      ((-Complex.I * θ x j * conj (γ x)).re : ℍ[ℝ]) -
          (-Complex.I * θ x j * conj (γ x)).im • imQ (n x) -
        (conj (γ x)).im • frameDeriv e j (fun y => imQ (n y)) x := by
    intro j
    have hdz : frameDeriv e j (fun y => conj (γ y)) x =
        -Complex.I * (θ x j : ℂ) * conj (γ x) := by
      have h2 : frameDeriv e j (fun y => conj (γ y)) x = conj (frameDeriv e j γ x) :=
        frameDeriv_clm_apply e j (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ.mdifferentiableAt (by simp))
      rw [h2]
      conv_lhs => rw [frameDeriv_eq_I_mul_im_mul (e := e) hγ h1 j x]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hθ_def]
    rw [hq_def, frameDeriv_re_sub_im_smul (e := e) (z := fun y => conj (γ y))
      (N := fun y => imQ (n y)) (hz.mdifferentiableAt (by simp))
      (hN.mdifferentiableAt (by simp)) j, hdz]
  have hjet : ∀ j, frameDeriv e j c' x =
      (spinorSMul (n x) (-Complex.I * θ x j * conj (γ x)) (c x).1
          + (spinorSMul (n x) (conj (γ x)) (frameDeriv e j c x).1
            - (conj (γ x)).im • ((c x).1 * frameDeriv e j (fun y => imQ (n y)) x)),
        (frameDeriv e j c x).2 + (2 : ℝ) • frameDeriv e j θ x) := by
    intro j
    have h2 : frameDeriv e j (fun y => (2 : ℝ) • θ y) x = (2 : ℝ) • frameDeriv e j θ x :=
      frameDeriv_clm_apply e j ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        (hθ.mdifferentiableAt (by simp))
    rw [hdc c' j, hS, hA, frameDeriv_fun_mul e j (hψ.mdifferentiableAt (by simp))
        (hq.mdifferentiableAt (by simp)),
      frameDeriv_fun_add e j (g := fun y => (2 : ℝ) • θ y) (ha.mdifferentiableAt (by simp))
        ((((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hθ).mdifferentiableAt
          (by simp) (x := x)),
      h2, hdq j, hdc c j]
    simp only [hq_def, spinorSMul, mul_sub, mul_smul_comm]
    ext1
    · abel_nf
    · rfl
  have hp : ∀ a b, frameDeriv e a θ x b =
      frameDeriv e a (fun y => (conj (γ y) * frameDeriv e b γ y).im) x := fun a b =>
    (frameDeriv_clm_apply e a (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b)
      (hθ.mdifferentiableAt (by simp))).symm
  have hcl : ∀ i j, frameDeriv e i θ x j - frameDeriv e j θ x i =
      ∑ k, structureFunction he i j k x * θ x k := fun i j => by
    rw [hp, hp]
    exact frameDeriv_im_conj_mul_frameDeriv_sub he hγ h1 i j x
  have hzz : (conj (γ x)).re ^ 2 + (conj (γ x)).im ^ 2 = 1 := by
    have h2 := Complex.sq_norm (γ x)
    rw [h1 x, Complex.normSq_apply] at h2
    simp only [Complex.conj_re, Complex.conj_im]
    nlinarith [h2]
  have hcx : c' x = (spinorSMul (n x) (conj (γ x)) (c x).1, (c x).2 + (2 : ℝ) • θ x) :=
    Prod.ext (congrFun hS x) (congrFun hA x)
  have hG := seibergWittenAt_gauge he u hu0 η x (conj (γ x)) hzz (θ x)
    (fun i => frameDeriv e i θ x) hcl (c x).1 (c x).2 (fun j => (frameDeriv e j c x).1)
    (fun j => (frameDeriv e j c x).2)
  rw [← hn_def] at hG
  rw [show (fun i => frameDeriv e i c' x) = _ from funext hjet, hcx, hG,
    show ((c x).1, (c x).2) = c x from rfl, h x]
  simp [spinorSMul]

/-- Every smooth configuration gives a configuration of class `L²_1` with the classical
derivatives. -/
theorem exists_configuration_of_smoothConfiguration (c : SmoothConfiguration I M) :
    ∃ C : Configuration he,
      ∀ᵐ x ∂frameVolume e, C.1 x = (c x, fun i => frameDeriv e i c x) := by
  obtain ⟨C, hC⟩ := exists_configuration_of_memFrameL2Sobolev (he := he)
    (memFrameL2Sobolev_of_contMDiff he 1
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp c.contMDiff))
    (memFrameL2Sobolev_of_contMDiff he 1
      ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp c.contMDiff))
  have hj : ∀ᵐ x ∂frameVolume e, ∀ i, (C.1 x).2 i = frameDeriv e i c x := by
    rw [ae_all_iff]
    exact fun i => ((C.2 i).congr (hC.mono fun x hx => hx) (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i (c.contMDiff.of_le (by simp)))
  refine ⟨C, ?_⟩
  filter_upwards [hC, hj] with x hx hy
  exact Prod.ext hx (funext hy)

/-- **Link with the gauge action of the library.**  Gauge equivalent smooth configurations give
gauge equivalent configurations of class `L²_1`, carried by a smooth function. -/
theorem monopoleGaugeEquivalence_snd_gaugeEquivalent
    (h : (monopoleGaugeEquivalence he u hu hu0 η).2 c c') {C C' : Configuration he}
    (hC : ∀ᵐ x ∂frameVolume e, (C.1 x).1 = c x) (hC' : ∀ᵐ x ∂frameVolume e, (C'.1 x).1 = c' x) :
    GaugeEquivalent he u C C' := by
  obtain ⟨γ, hγ, h1, h⟩ := h
  refine ⟨γ, (gaugeCarries_iff_of_contMDiff he ⟨hu, hu0⟩ hγ h1 C C').2 ?_⟩
  filter_upwards [hC, hC'] with x hx hx'
  rw [hx, hx', ← Complex.inv_eq_conj (h1 x)]
  exact h x

/-- **Link with the monopoles of the library.**  For a perturbation with continuous components a
smooth configuration is a monopole exactly when its class in `L²_1` is a monopole in the sense
of `SeibergWitten.IsMonopole`. -/
theorem monopoleGaugeEquivalence_fst_iff_isMonopole
    (hη : ∀ k : Fin 3, Continuous fun x => η x ![e (k + 1) x, e (k + 2) x])
    {C : Configuration he} (hC : ∀ᵐ x ∂frameVolume e, C.1 x = (c x, fun i => frameDeriv e i c x)) :
    (monopoleGaugeEquivalence he u hu hu0 η).1 c ↔ IsMonopole he u η C := by
  rw [monopoleGaugeEquivalence_fst_iff_seibergWittenAt]
  constructor
  · exact fun h => hC.mono fun x hx => by rw [hx, h x]
  · intro h
    have := isOpenPosMeasure_frameVolume he
    have hn := contMDiff_direction he u hu hu0
    obtain ⟨L, hL⟩ : ∃ L : (Fin 3 → ℝ) →L[ℝ] ℍ[ℝ], ∀ v, L v = imQ v :=
      ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' imQ ⟨imQ_add, imQ_smul⟩), fun v => rfl⟩
    have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => imQ (direction he u x)) := by
      simpa only [← hL, Function.comp_def] using L.contMDiff.comp hn
    have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) :=
      fun i => contMDiff_totalSpace_of_isLocalFrameOn he i
    have h1 : ∀ i, Continuous (frameDeriv e i c) := fun i =>
      (contMDiff_frameDeriv (hei i) c.contMDiff).continuous
    have h2 : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
      (contMDiff_frameDeriv (hei i) hn).continuous
    have h3 : ∀ i, Continuous (frameDeriv e i fun y => imQ (direction he u y)) := fun i =>
      (contMDiff_frameDeriv (hei i) hN).continuous
    have h4 : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
      (contMDiff_structureFunction he i j k).continuous
    have h5 : ∀ i, Continuous (spinCoeff he i) := fun i => by
      refine Quaternion.linearIsometryEquivTuple.comp_continuous_iff.1 ?_
      simp only [Function.comp_def, spinCoeff, frameLeviCivitaCoeff]
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
      fin_cases m <;> simp <;> fun_prop
    have h0 := hn.continuous
    have h0' := hN.continuous
    have hcc := c.contMDiff.continuous
    have hcont : Continuous fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)
        := by
      simp only [seibergWittenAt, dirac, spinorDeriv, curvature, quadratic, spinorInner, clifford,
        spinorSMul]
      refine Continuous.prodMk ?_ (continuous_pi fun k => ?_)
      · fun_prop
      · refine Continuous.sub ?_ (Continuous.add ?_ (hη k))
        · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
          have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
          refine continuous_const.mul ?_
          refine Continuous.add (continuous_const.mul (hre.comp ?_))
            (continuous_const.mul (hre.comp ?_)) <;> fun_prop
        · fun_prop
    have hae : (fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x))
        =ᵐ[frameVolume e] fun _ => 0 := by
      filter_upwards [hC, h] with x hx hx'
      rwa [hx] at hx'
    exact congrFun ((hcont.ae_eq_iff_eq (frameVolume e) continuous_const).mp hae)

end General

section Torus

open Manifold.FlatTorus

/-- A constant configuration takes its value at every point. -/
@[simp]
theorem smoothConfiguration_const_apply (p : ℍ[ℝ] × (Fin 3 → ℝ)) (q : FlatTorus 3) :
    (ContMDiffMap.const p : SmoothConfiguration (𝓡 3) (FlatTorus 3)) q = p := rfl

/-- For constant configurations the derivatives along the coordinate fields vanish. -/
theorem frameDeriv_torusFrame_smoothConfiguration_const (p : ℍ[ℝ] × (Fin 3 → ℝ)) (i : Fin 3)
    (q : FlatTorus 3) : frameDeriv torusFrame i
        (ContMDiffMap.const p : SmoothConfiguration (𝓡 3) (FlatTorus 3)) q = 0 :=
  frameDeriv_torusFrame_const i p q

/-- **Flat monopoles and their gauge classes.**  Reducible configurations with constant
one-forms are unperturbed monopoles, and two of them are gauge equivalent exactly when the
one-forms differ by an element of `4 π ℤ³`. -/
theorem monopoleGaugeEquivalence_torusFrame_reducible (a₀ a₀' : Fin 3 → ℝ) :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).1 (ContMDiffMap.const (0, a₀)) ∧
      ((monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const (0, a₀))
          (ContMDiffMap.const (0, a₀')) ↔
        ∀ j, ∃ m : ℤ, a₀' j - a₀ j = 4 * π * m) := by
  refine ⟨fun q => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [frameDeriv_torusFrame_smoothConfiguration_const, smoothConfiguration_const_apply]
    refine ⟨dirac_zero _ _ _ _, fun k => ?_⟩
    rw [curvature_torusFrame]
    simp [quadratic, spinorInner, clifford]
  · obtain ⟨C, hC⟩ := exists_configuration_of_smoothConfiguration
      (he := isLocalFrameOn_torusFrame (d := 3))
      (ContMDiffMap.const ((0, a₀) : ℍ[ℝ] × (Fin 3 → ℝ)) : SmoothConfiguration (𝓡 3) (FlatTorus 3))
    obtain ⟨C', hC'⟩ := exists_configuration_of_smoothConfiguration
        (he := isLocalFrameOn_torusFrame (d := 3))
      (ContMDiffMap.const ((0, a₀') : ℍ[ℝ] × (Fin 3 → ℝ)) : SmoothConfiguration (𝓡 3) (FlatTorus 3))
    have hg := monopoleGaugeEquivalence_snd_gaugeEquivalent h
      (hC.mono fun x hx => congrArg Prod.fst hx) (hC'.mono fun x hx => congrArg Prod.fst hx)
    rw [ae_frameVolume_torusFrame] at hC hC'
    exact (exists_gaugeCarries_torusFrame_reducible_iff (torusFrame 2)
      ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩
      (hC.mono fun x hx => congrArg Prod.fst hx)
      (hC'.mono fun x hx => congrArg Prod.fst hx)).1 hg
  · choose m hm using h
    refine ⟨torusPhase m, (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _),
      norm_torusPhase _, fun q => ⟨?_, fun i => ?_⟩⟩
    · rw [smoothConfiguration_const_apply, smoothConfiguration_const_apply]
      simp [spinorSMul]
    have hne : torusPhase m q ≠ 0 := fun h0 => by simpa [h0] using norm_torusPhase m q
    rw [frameDeriv_torusPhase, ← mul_assoc, mul_comm (torusPhase m q)⁻¹, mul_assoc,
      inv_mul_cancel₀ hne, smoothConfiguration_const_apply, smoothConfiguration_const_apply]
    simp
    linarith [hm i]

/-- **The factor `2` of the action**: `A₀` is gauge equivalent to `A₀ + 4 π i θ⁰` and not to
`A₀ + 2 π i θ⁰`, though this is a monopole as well. -/
theorem monopoleGaugeEquivalence_torusFrame_two_pi :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const (0, 0))
          (ContMDiffMap.const (0, ![4 * π, 0, 0])) ∧
      ¬ (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const (0, 0))
          (ContMDiffMap.const (0, ![2 * π, 0, 0])) ∧
      (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).1
          (ContMDiffMap.const (0, ![2 * π, 0, 0])) := by
  refine ⟨(monopoleGaugeEquivalence_torusFrame_reducible 0 _).2.2 fun j => ?_, fun h => ?_,
    (monopoleGaugeEquivalence_torusFrame_reducible _ 0).1⟩
  · fin_cases j
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  · obtain ⟨m, hm⟩ := (monopoleGaugeEquivalence_torusFrame_reducible 0 _).2.1 h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, sub_zero] at hm
    have h3 : π * (2 * (m : ℝ)) = π * 1 := by linarith
    have h4 : (2 : ℤ) * m = 1 := by exact_mod_cast mul_left_cancel₀ Real.pi_pos.ne' h3
    omega

/-- **Gauge transformations have modulus one**: the spinors `1` and `1 / 2` with the same gauge
field are not gauge equivalent. -/
theorem not_monopoleGaugeEquivalence_torusFrame_half :
    ¬ (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const (1, 0))
      (ContMDiffMap.const (((2⁻¹ : ℝ) : ℍ[ℝ]), 0)) := by
  intro h
  have h1 : normSq (((2⁻¹ : ℝ) : ℍ[ℝ])) = normSq (1 : ℍ[ℝ]) :=
    monopoleGaugeEquivalence_snd_normSq_eq h 0
  rw [normSq_coe, map_one] at h1
  norm_num at h1

/-- **`γ⁻¹` acts on the spinor**: the character `γ` of frequency `1` takes the spinor `1` with
the gauge field `A₀` to the spinor `conj γ` with `A₀ + 4 π i θ⁰`. -/
theorem monopoleGaugeEquivalence_torusFrame_torusPhase
    {c' : SmoothConfiguration (𝓡 3) (FlatTorus 3)}
    (hc' : ∀ q, c' q =
      (spinorSMul (Pi.single 2 1) (conj (torusPhase (Pi.single 0 1) q)) 1, ![4 * π, 0, 0])) :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const (1, 0)) c' := by
  refine ⟨torusPhase (Pi.single 0 1),
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _), norm_torusPhase _, fun q => ?_⟩
  rw [hc' q, direction_torusFrame_two, Complex.inv_eq_conj (norm_torusPhase _ q)]
  refine ⟨rfl, fun i => ?_⟩
  rw [frameDeriv_torusPhase, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, norm_torusPhase]
  show ![4 * π, 0, 0] i = (0 : Fin 3 → ℝ) i + _
  fin_cases i <;> simp [← mul_assoc]
  norm_num

/-- **The constant irreducible monopole**: the spinor `t` with the gauge field `A₀` is a monopole
for `(t² / 4) • θ⁰ ∧ θ¹`, and for `t ≠ 0` it is not an unperturbed monopole.  It is gauge
equivalent to itself in both theories. -/
theorem monopoleGaugeEquivalence_torusFrame_const (t : ℝ) :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4])).1
        (ContMDiffMap.const ((t : ℍ[ℝ]), 0)) ∧
      (t ≠ 0 → ¬ (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).1 (ContMDiffMap.const ((t : ℍ[ℝ]), 0))) ∧
      (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) 0).2 (ContMDiffMap.const ((t : ℍ[ℝ]), 0))
        (ContMDiffMap.const ((t : ℍ[ℝ]), 0)) := by
  have hval : ∀ q, (ContMDiffMap.const ((t : ℍ[ℝ]), 0) : SmoothConfiguration (𝓡 3) (FlatTorus 3))
      q =
      ((t : ℍ[ℝ]), 0) := fun q => rfl
  refine ⟨fun q => ?_, fun ht h => ?_, monopoleGaugeEquivalence_snd_equivalence.refl _⟩
  · simp only [frameDeriv_torusFrame_smoothConfiguration_const, hval]
    refine ⟨by rw [dirac_torusFrame]; simp, fun k => ?_⟩
    rw [curvature_torusFrame, frameTwoForm_apply_succ, quadratic_im_torusFrame]
    fin_cases k <;> simp; ring
  · have h2 := (h 0).2 2
    simp only [frameDeriv_torusFrame_smoothConfiguration_const, hval] at h2
    rw [curvature_torusFrame, quadratic_im_torusFrame] at h2
    simp at h2
    exact ht h2

/-- **A moduli space which is a point**: for `(t² / 4) • θ⁰ ∧ θ¹`, `t ≠ 0`, every smooth monopole
is gauge equivalent to the constant spinor `t` with the gauge field `A₀`. -/
theorem monopoleGaugeEquivalence_torusFrame_unique {t : ℝ} (ht : t ≠ 0)
    {c : SmoothConfiguration (𝓡 3) (FlatTorus 3)}
    (hc : (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4])).1 c) :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4])).2 c
      (ContMDiffMap.const ((t : ℍ[ℝ]), 0)) := by
  obtain ⟨C, hC⟩ := exists_configuration_of_smoothConfiguration
      (he := isLocalFrameOn_torusFrame (d := 3)) c
  have hM := (monopoleGaugeEquivalence_fst_iff_isMonopole
    (fun k => by simp only [frameTwoForm_apply_succ]; exact continuous_const) hC).1 hc
  have hpar := hM.ae_parallel_torusFrame
    (ae_of_all _ fun q k => frameTwoForm_apply_succ (isLocalFrameOn_torusFrame (d := 3)) _ q k)
  rw [ae_frameVolume_torusFrame] at hC
  have hei := fun i => contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_torusFrame (d := 3)) i
  have hP : ∀ᵐ q ∂haar 3,
      (∀ i, (frameDeriv torusFrame i c q).1.re + (c q).2 i / 2 * (c q).1.imK = 0 ∧
        (frameDeriv torusFrame i c q).1.imI - (c q).2 i / 2 * (c q).1.imJ = 0 ∧
        (frameDeriv torusFrame i c q).1.imJ + (c q).2 i / 2 * (c q).1.imI = 0 ∧
        (frameDeriv torusFrame i c q).1.imK - (c q).2 i / 2 * (c q).1.re = 0) ∧
      (c q).1.imI * (c q).1.imK + (c q).1.re * (c q).1.imJ = 0 ∧
      (c q).1.imJ * (c q).1.imK - (c q).1.re * (c q).1.imI = 0 ∧
      (c q).1.re ^ 2 - (c q).1.imI ^ 2 - (c q).1.imJ ^ 2 + (c q).1.imK ^ 2 = t ^ 2 := by
    filter_upwards [hpar, hC] with q hq hx
    rw [hx] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, by rw [hq.2.2.2]; ring⟩
  have hd : ∀ i, Continuous (frameDeriv torusFrame i c) := fun i =>
    (contMDiff_frameDeriv (hei i) c.contMDiff).continuous
  have hcc := c.contMDiff.continuous
  have hclosed : IsClosed {q : (FlatTorus 3) |
      (∀ i, (frameDeriv torusFrame i c q).1.re + (c q).2 i / 2 * (c q).1.imK = 0 ∧
        (frameDeriv torusFrame i c q).1.imI - (c q).2 i / 2 * (c q).1.imJ = 0 ∧
        (frameDeriv torusFrame i c q).1.imJ + (c q).2 i / 2 * (c q).1.imI = 0 ∧
        (frameDeriv torusFrame i c q).1.imK - (c q).2 i / 2 * (c q).1.re = 0) ∧
      (c q).1.imI * (c q).1.imK + (c q).1.re * (c q).1.imJ = 0 ∧
      (c q).1.imJ * (c q).1.imK - (c q).1.re * (c q).1.imI = 0 ∧
      (c q).1.re ^ 2 - (c q).1.imI ^ 2 - (c q).1.imJ ^ 2 + (c q).1.imK ^ 2 = t ^ 2} := by
    have h1 := Quaternion.continuous_re.comp (continuous_fst.comp hcc)
    have h2 := Quaternion.continuous_imI.comp (continuous_fst.comp hcc)
    have h3 := Quaternion.continuous_imJ.comp (continuous_fst.comp hcc)
    have h4 := Quaternion.continuous_imK.comp (continuous_fst.comp hcc)
    have g1 := fun i => Quaternion.continuous_re.comp (continuous_fst.comp (hd i))
    have g2 := fun i => Quaternion.continuous_imI.comp (continuous_fst.comp (hd i))
    have g3 := fun i => Quaternion.continuous_imJ.comp (continuous_fst.comp (hd i))
    have g4 := fun i => Quaternion.continuous_imK.comp (continuous_fst.comp (hd i))
    simp only [Function.comp_def] at h1 h2 h3 h4 g1 g2 g3 g4
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => ?_).inter ?_
    · refine (isClosed_eq ?_ continuous_const).inter ((isClosed_eq ?_ continuous_const).inter
        ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const))) <;> fun_prop
    · refine (isClosed_eq ?_ continuous_const).inter ((isClosed_eq ?_ continuous_const).inter
        (isClosed_eq ?_ continuous_const)) <;> fun_prop
  have hall : ∀ q, q ∈ ({q : (FlatTorus 3) |
      (∀ i, (frameDeriv torusFrame i c q).1.re + (c q).2 i / 2 * (c q).1.imK = 0 ∧
        (frameDeriv torusFrame i c q).1.imI - (c q).2 i / 2 * (c q).1.imJ = 0 ∧
        (frameDeriv torusFrame i c q).1.imJ + (c q).2 i / 2 * (c q).1.imI = 0 ∧
        (frameDeriv torusFrame i c q).1.imK - (c q).2 i / 2 * (c q).1.re = 0) ∧
      (c q).1.imI * (c q).1.imK + (c q).1.re * (c q).1.imJ = 0 ∧
      (c q).1.imJ * (c q).1.imK - (c q).1.re * (c q).1.imI = 0 ∧
      (c q).1.re ^ 2 - (c q).1.imI ^ 2 - (c q).1.imJ ^ 2 + (c q).1.imK ^ 2 = t ^ 2}) := by
    intro q
    have hpos : (haar 3).IsOpenPosMeasure := by
      rw [← frameVolume_torusFrame_eq_haar]
      exact isOpenPosMeasure_frameVolume (isLocalFrameOn_torusFrame (d := 3))
    by_contra hq
    have := (hclosed.isOpen_compl.measure_eq_zero_iff (haar 3)).1 (ae_iff.1 hP)
    exact (this ▸ hq : q ∈ (∅ : Set (FlatTorus 3)))
  refine ⟨fun q => phaseCoord t (c q), (phaseCoord t).contMDiff.comp c.contMDiff, fun q => ?_,
    fun q => ?_⟩
  · exact (phaseCoord_facts ht (c q) (fun i => frameDeriv torusFrame i c q) (hall q).1
      (hall q).2.1 (hall q).2.2.1 (hall q).2.2.2).1
  · obtain ⟨-, -, h3, h4⟩ := phaseCoord_facts ht (c q) (fun i => frameDeriv torusFrame i c q)
      (hall q).1 (hall q).2.1 (hall q).2.2.1 (hall q).2.2.2
    rw [direction_torusFrame_two]
    refine ⟨h3.symm, fun i => ?_⟩
    have hdi : frameDeriv torusFrame i (fun y => phaseCoord t (c y)) q =
        phaseCoord t (frameDeriv torusFrame i c q) :=
      frameDeriv_clm_apply torusFrame i (phaseCoord t) (c.contMDiff.mdifferentiableAt (by simp))
    rw [hdi]
    exact (h4 i).symm

/-- **The Dirac equation is part of the notion**: the spinor `1` with `A₀ + i θ⁰` is a monopole
for no perturbation, though its gauge field is flat. -/
theorem not_monopoleGaugeEquivalence_torusFrame_one_single
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) η).1 (ContMDiffMap.const (1, ![1, 0, 0])) :=
          by
  intro h
  have h1 := (h 0).1
  have hval : ∀ q, (ContMDiffMap.const ((1 : ℍ[ℝ]), ![(1 : ℝ), 0, 0]) :
      SmoothConfiguration (𝓡 3) (FlatTorus 3)) q = (1, ![1, 0, 0]) := fun q => rfl
  simp only [frameDeriv_torusFrame_smoothConfiguration_const, hval, dirac_torusFrame] at h1
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h1
  simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2

/-- **The curvature of `A₀`**: for the pillowcase field the zero configuration is a monopole for
`s J • θ⁰ ∧ θ¹`, `J` the Jacobian of the direction, exactly when `s = 1`. -/
theorem monopoleGaugeEquivalence_pillowField_zero_iff (s : ℝ) :
    (monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) pillowField
        contMDiff_pillowField pillowField_ne_zero
        (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun q =>
            ![0, 0, s * pillowJacobian q])).1
      (ContMDiffMap.const (0, 0)) ↔ s = 1 := by
  have hval : ∀ q, (ContMDiffMap.const (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ))) :
      SmoothConfiguration (𝓡 3) (FlatTorus 3)) q = (0, 0) := fun q => rfl
  constructor
  · intro h
    have h0 : ∀ q, (s - 1) * pillowJacobian q = 0 := by
      intro q
      have h2 := (h q).2 2
      simp only [frameDeriv_torusFrame_smoothConfiguration_const, hval] at h2
      rw [curvature_pillowField, frameTwoForm_apply_succ] at h2
      simp [quadratic, spinorInner, clifford] at h2
      linarith
    have h1 := integral_congr_ae (μ := haar 3) (ae_of_all _ h0)
    rw [integral_const_mul] at h1
    simp only [integral_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact absurd h integral_pillowJacobian_pos.ne'
  · rintro rfl q
    simp only [frameDeriv_torusFrame_smoothConfiguration_const, hval]
    refine ⟨dirac_zero _ _ _ _, fun k => ?_⟩
    rw [curvature_pillowField, frameTwoForm_apply_succ]
    fin_cases k <;> simp [quadratic, spinorInner, clifford]

/-- **A direction which is not parallel**: for `u = cos (2 π q₂) e 0 + sin (2 π q₂) e 1` with
direction `n`, the spinor `1` with `A₀ + i t n♭` is a monopole of the perturbation with
components `s n` exactly when `t = 2 π` and `s = 1/4 + 4 π²`; such a configuration exists. -/
theorem monopoleGaugeEquivalence_torusFrame_twisting (s t : ℝ)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) :
    ∃ c : SmoothConfiguration (𝓡 3) (FlatTorus 3), (∀ q, c q = ((1 : ℍ[ℝ]),
        t • ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0])) ∧
      ((monopoleGaugeEquivalence (isLocalFrameOn_torusFrame (d := 3)) u
          (contMDiff_and_ne_zero_torusFrame_twisting hu).1
          (contMDiff_and_ne_zero_torusFrame_twisting hu).2
              (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun q =>
            s • ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0])).1 c ↔
        t = 2 * π ∧ s = 1 / 4 + 4 * π ^ 2) := by
  set L : ℂ →L[ℝ] (Fin 3 → ℝ) :=
    Complex.reCLM.smulRight (Pi.single 0 1 : Fin 3 → ℝ) +
      Complex.imCLM.smulRight (Pi.single 1 1 : Fin 3 → ℝ) with hL
  have hLz : ∀ z : ℂ, L z = ![z.re, z.im, 0] := by
    intro z
    funext j
    fin_cases j <;> simp [hL]
  have hph : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single 2 1 : Fin 3 → ℤ)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  let c : SmoothConfiguration (𝓡 3) (FlatTorus 3) :=
    ⟨fun q => ((1 : ℍ[ℝ]), (t • L) (torusPhase (Pi.single 2 1) q)),
      contMDiff_const.prodMk_space ((t • L).contMDiff.comp hph)⟩
  have hcq : ∀ q, c q = ((1 : ℍ[ℝ]),
      t • ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0]) := fun q => by
    show ((1 : ℍ[ℝ]), (t • L) (torusPhase (Pi.single 2 1) q)) = _
    simp [hLz]
  have hd1 : ∀ i q, (frameDeriv torusFrame i c q).1 = 0 := fun i q =>
    (frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (c.contMDiff.mdifferentiableAt (by simp))).symm.trans
      (frameDeriv_torusFrame_const i (1 : ℍ[ℝ]) q)
  have hd2 : ∀ i q, (frameDeriv torusFrame i c q).2 =
      (if i = 2 then 2 * π * t else 0) •
        ![-(torusPhase (Pi.single 2 1) q).im, (torusPhase (Pi.single 2 1) q).re, 0] := by
    intro i q
    refine (frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (c.contMDiff.mdifferentiableAt (by simp))).symm.trans
      ((frameDeriv_clm_apply torusFrame i (t • L)
        (hph.mdifferentiableAt (by simp))).trans ?_)
    rw [frameDeriv_torusPhase, smul_apply, hLz]
    funext j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨c, hcq, ?_⟩
  have key : ∀ q, (dirac (isLocalFrameOn_torusFrame (d := 3)) u q (c q).2 (c q).1
      (fun i => (frameDeriv torusFrame i c q).1) = 0 ∧
      ∀ k : Fin 3, curvature (isLocalFrameOn_torusFrame (d := 3)) u q (c q).2
          (fun i => (frameDeriv torusFrame i c q).2)
          (k + 1) (k + 2)
          + frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) (fun q =>
              s • ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0]) q
            ![torusFrame (k + 1) q, torusFrame (k + 2) q] =
        (1 / 2) * (quadratic (direction (isLocalFrameOn_torusFrame (d := 3)) u q) (c q).1
            (Pi.single k 1)).im) ↔
      (t = 2 * π ∧ s = 1 / 4 + 4 * π ^ 2) := by
    intro q
    have hn := torusPhase_re_sq_add_im_sq (Pi.single 2 1 : Fin 3 → ℤ) q
    rw [hcq q, dirac_torusFrame_twisting hu, direction_torusFrame_twisting hu]
    simp only [hd1, hd2, curvature_torusFrame_twisting hu, frameTwoForm_apply_succ]
    generalize (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).re = x at hn
    generalize (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).im = y at hn
    have hD : (∑ i, imQ (Pi.single i 1) * (0 - ((t • ![x, y, 0]) i / 2) • (1 * imQ ![x, y, 0]))
        + π • (imQ (Pi.single 2 1) * 1 * imQ (Pi.single 2 1)) : ℍ[ℝ]) =
        (t / 2 - π) • (1 : ℍ[ℝ]) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      · linear_combination (t / 2) * hn
      · ring
    rw [hD]
    constructor
    · rintro ⟨hD0, hk⟩
      have ht : t = 2 * π := by
        rcases smul_eq_zero.1 hD0 with h | h
        · linarith
        · exact absurd h one_ne_zero
      have h0 := hk 0
      have h1 := hk 1
      simp [quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        at h0 h1
      refine ⟨ht, ?_⟩
      subst ht
      linear_combination x * h0 + y * h1 - (s - 4 * π ^ 2 - 1 / 4) * hn
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp, fun k => ?_⟩
      fin_cases k <;>
        simp [quadratic, spinorInner, clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
          <;> ring
  exact ⟨fun h => (key 0).1 (h 0), fun h q => (key q).2 h⟩

end Torus

section HalfTurn

open Manifold.HalfTurn

/-- **The sign of the perturbation and the star**: on the half-turn manifold, where
`[e 0, e 1] = 2 π e 2`, with the spin-c structure of `e 1`, the gauge field `A₀ + i θ²` has
curvature, and `(0, A₀ + i θ²)` is a monopole for `s • θ⁰ ∧ θ¹` exactly when `s = 2 π`. -/
theorem monopoleGaugeEquivalence_halfTurn_iff (hu0 : ∀ Q, frame 1 Q ≠ 0) (s : ℝ) :
    (monopoleGaugeEquivalence isLocalFrameOn_frame (frame 1)
        (contMDiffOn_univ.1 (isLocalFrameOn_frame.contMDiffOn 1)) hu0
        (frameTwoForm isLocalFrameOn_frame fun _ => ![0, 0, s])).1
      (ContMDiffMap.const (0, ![0, 0, 1])) ↔ s = 2 * π := by
  have hd : ∀ i Q, frameDeriv frame i (ContMDiffMap.const ((0 : ℍ[ℝ]), ![(0 : ℝ), 0, 1]) :
      SmoothConfiguration (𝓡 3) HalfTurn) Q = 0 := fun i Q => frameDeriv_fun_const (e := frame)
          (i := i) _ Q
  have hval : ∀ Q, (ContMDiffMap.const ((0 : ℍ[ℝ]), ![(0 : ℝ), 0, 1]) :
      SmoothConfiguration (𝓡 3) HalfTurn) Q = (0, ![0, 0, 1]) := fun Q => rfl
  constructor
  · intro h
    have h2 := (h (proj 0)).2 2
    simp only [hd, hval] at h2
    rw [curvature_halfTurnFrame, frameTwoForm_apply_succ] at h2
    simp [structureConst, twistDeriv, quadratic, spinorInner, clifford, Fin.sum_univ_three] at h2
    linarith
  · rintro rfl Q
    simp only [hd, hval]
    refine ⟨dirac_zero _ _ _ _, fun k => ?_⟩
    rw [curvature_halfTurnFrame, frameTwoForm_apply_succ]
    fin_cases k <;>
      simp [structureConst, twistDeriv, quadratic, spinorInner, clifford, Fin.sum_univ_three]

/-- **The spin connection**: on the half-turn manifold with the spin-c structure of `e 1`, the
spinor `1` with `A₀ + i t θ¹` is a monopole for `s • θ² ∧ θ⁰` exactly when `t = 2 π` and
`s = 1/4 + 4 π²`, as `D_A ψ = (t / 2 - π) ψ`. -/
theorem monopoleGaugeEquivalence_halfTurn_one_iff (hu0 : ∀ Q, frame 1 Q ≠ 0) (s t : ℝ) :
    (monopoleGaugeEquivalence isLocalFrameOn_frame (frame 1)
        (contMDiffOn_univ.1 (isLocalFrameOn_frame.contMDiffOn 1)) hu0
        (frameTwoForm isLocalFrameOn_frame fun _ => ![0, s, 0])).1
      (ContMDiffMap.const (1, ![0, t, 0])) ↔ t = 2 * π ∧ s = 1 / 4 + 4 * π ^ 2 := by
  have hd : ∀ i Q, frameDeriv frame i (ContMDiffMap.const ((1 : ℍ[ℝ]), ![(0 : ℝ), t, 0]) :
      SmoothConfiguration (𝓡 3) HalfTurn) Q = 0 := fun i Q => frameDeriv_fun_const (e := frame)
          (i := i) _ Q
  have hval : ∀ Q, (ContMDiffMap.const ((1 : ℍ[ℝ]), ![(0 : ℝ), t, 0]) :
      SmoothConfiguration (𝓡 3) HalfTurn) Q = (1, ![0, t, 0]) := fun Q => rfl
  constructor
  · intro h
    have h1 := (h (proj 0)).1
    have h2 := (h (proj 0)).2 1
    simp only [hd, hval] at h1 h2
    rw [dirac_halfTurnFrame_one] at h1
    rw [curvature_halfTurnFrame, frameTwoForm_apply_succ, direction_halfTurnFrame_one] at h2
    have ht : t = 2 * π := by
      have := congrArg (fun q : ℍ[ℝ] => q.re) h1
      simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at this
      linarith
    subst ht
    refine ⟨rfl, ?_⟩
    simp [structureConst, twistDeriv, quadratic, spinorInner, clifford, spinorSMul,
      Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2
    linarith
  · rintro ⟨rfl, rfl⟩ Q
    simp only [hd, hval]
    refine ⟨?_, fun k => ?_⟩
    · rw [dirac_halfTurnFrame_one]
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · rw [curvature_halfTurnFrame, frameTwoForm_apply_succ, direction_halfTurnFrame_one]
      fin_cases k <;>
        simp [structureConst, twistDeriv, quadratic, spinorInner, clifford, spinorSMul,
          Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring

/-- The field of the half-turn tests has no zeros, so the two tests above are not vacuous. -/
theorem frame_one_ne_zero (Q : HalfTurn) : frame 1 Q ≠ 0 :=
  (isLocalFrameOn_frame.linearIndependent (mem_univ Q)).ne_zero 1

end HalfTurn

end SeibergWitten

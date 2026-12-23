import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.NormalCoordinates
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# The winding number of a change of framing

Beside the framing of one component and a second normal field, every other framing of that
component has an angle. Up to isotopy the framing only depends on the number of full turns of the
angle, so all framings give the same class up to powers of `-A³` as soon as one more turn always
gives such a power.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

/-- A continuous function of period one is a uniform limit of smooth ones. -/
lemma exists_smooth_periodic_near {g : ℝ → ℝ} (hg : Continuous g) (hp : Periodic g 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h 1 ∧ ∀ t, |h t - g t| < ε := by
  have huc : UniformContinuousOn g (Icc (-1) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  let φ : ContDiffBump (0 : ℝ) := ⟨δ' / 2, δ', half_pos hδ', by linarith⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
  refine ⟨MeasureTheory.convolution (φ.normed μ) g (ContinuousLinearMap.lsmul ℝ ℝ) μ,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.locallyIntegrable, fun t => ?_, fun t => ?_⟩
  · simp only [MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    rw [show t + 1 - s = t - s + 1 by ring, hp]
  · rw [← Real.dist_eq]
    refine lt_of_le_of_lt (φ.dist_normed_convolution_le hg.aestronglyMeasurable
      fun y hy => ?_) (half_lt_self hε)
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy1 : |y - t| < 1 := hy.trans_le (min_le_right _ _)
    have e1 : g (t - ⌊t⌋) = g t := by simpa using hp.sub_int_mul_eq (x := t) ⌊t⌋
    have e2 : g (y - ⌊t⌋) = g y := by simpa using hp.sub_int_mul_eq (x := y) ⌊t⌋
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    rw [← e1, ← e2]
    refine (hδg _ ⟨?_, ?_⟩ _ ⟨by linarith, by linarith⟩ ?_).le
    · linarith [(abs_lt.1 hy1).1]
    · linarith [(abs_lt.1 hy1).2]
    · rw [Real.dist_eq, show y - ⌊t⌋ - (t - ⌊t⌋) = y - t by ring]
      exact hy.trans_le (min_le_left _ _)

/-- A smooth angle that makes `n` full turns in each period. -/
def IsAngle (θ : ℝ → ℝ) (n : ℤ) : Prop :=
  ContDiff ℝ ∞ θ ∧ ∀ t, θ (t + 1) = θ t + n * (2 * π)

/-- A continuous periodic nowhere zero pair has a smooth angle at less than a right angle. -/
lemma exists_isAngle {β γ : ℝ → ℝ} (hβ : Continuous β) (hγ : Continuous γ) (hβp : Periodic β 1)
    (hγp : Periodic γ 1) (h : ∀ t, β t ≠ 0 ∨ γ t ≠ 0) :
    ∃ (n : ℤ) (θ : ℝ → ℝ), IsAngle θ n ∧
      ∀ t, 0 < β t * Real.cos (θ t) + γ t * Real.sin (θ t) := by
  let z : ℝ → ℂ := fun t => ⟨β t, γ t⟩
  have hz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (hβ.prodMk hγ)
  have hz0 : ∀ t, z t ≠ 0 := fun t ht => (h t).elim (fun hb => hb (congrArg Complex.re ht))
    fun hc => hc (congrArg Complex.im ht)
  let g : ℝ → Circle := fun t => ⟨z t / (‖z t‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hz0 t])⟩
  have hgc : Continuous g := Continuous.subtype_mk
    (hz.div (Complex.continuous_ofReal.comp hz.norm) fun t => by simp [hz0 t]) _
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift hgc
  have hgp : ∀ t, g (t + 1) = g t := fun t =>
    Subtype.ext (by simp [g, z, hβp t, hγp t])
  have hdiff : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = n * (2 * π) := fun t => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
      ((hl (t + 1)).trans ((hgp t).trans (hl t).symm))
    exact ⟨n, by linarith⟩
  obtain ⟨n, hn⟩ := hdiff 0
  have hwind : ∀ t, θ (t + 1) = θ t + n * (2 * π) := fun t => by
    have he := eq_of_forall_mem_two_pi_multiples
      (f := fun t => θ (t + 1) - θ t) (by fun_prop) hdiff t 0
    linarith
  obtain ⟨η, hη, hηp, hηd⟩ := exists_smooth_periodic_near
    (g := fun t => θ t - n * (2 * π) * t) (by fun_prop)
    (fun t => by simp only [hwind t]; ring) Real.pi_div_two_pos
  refine ⟨n, fun t => η t + n * (2 * π) * t, ⟨hη.add (contDiff_const.mul contDiff_id), fun t => ?_⟩,
    fun t => ?_⟩
  · simp only [hηp t]
    ring
  have hd : |η t + n * (2 * π) * t - θ t| < π / 2 := by
    have := hηd t
    rwa [show η t - (θ t - n * (2 * π) * t) = η t + n * (2 * π) * t - θ t by ring] at this
  have hg : z t / (‖z t‖ : ℂ) = Complex.exp (θ t * Complex.I) := by
    rw [← Circle.coe_exp, hl t]
  have hn0 : 0 < ‖z t‖ := norm_pos_iff.2 (hz0 t)
  have hre : β t = ‖z t‖ * Real.cos (θ t) := by
    have := congrArg Complex.re hg
    rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re] at this
    rw [← this]
    field_simp
    rfl
  have him : γ t = ‖z t‖ * Real.sin (θ t) := by
    have := congrArg Complex.im hg
    rw [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im] at this
    rw [← this]
    field_simp
    rfl
  have key : β t * Real.cos (η t + n * (2 * π) * t) + γ t * Real.sin (η t + n * (2 * π) * t) =
      ‖z t‖ * Real.cos (η t + n * (2 * π) * t - θ t) := by
    rw [Real.cos_sub, hre, him]
    ring
  rw [key]
  exact mul_pos hn0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hd).1], (abs_lt.1 hd).2⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The framed point turned by the angle `φ` towards a second vector at its point. -/
def rotatedPoint (p q : TangentBundle I M) (φ : ℝ) : TangentBundle I M :=
  ⟨p.proj, (Real.cos φ • modelVec (I := I) p.2 + Real.sin φ • modelVec (I := I) q.2 : E)⟩

variable {L : FramedLink I M} {i : Fin L.numComponents}

omit [FiniteDimensional ℝ E] in
/-- One component of a link may carry any nowhere tangent field along the same curve. -/
lemma isFramedLinkBand_update {g : ℝ → TangentBundle I M}
    (hg : ContMDiff 𝓘(ℝ) I.tangent ∞ g) (hgp : Periodic g 1)
    (hproj : ∀ t, (g t).proj = (L.band i t).proj)
    (hind : ∀ t, LinearIndependent ℝ (M := E)
      ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
        modelVec (I := I) (g t).2]) :
    IsFramedLinkBand (update L.band i g) := by
  have hcur : ∀ j t, (update L.band i g j t).proj = (L.band j t).proj := fun j t => by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hproj t
    · rw [update_of_ne hj]
  refine ⟨fun j => ?_, fun j => ?_, fun j k s t h => ?_, fun j t => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hg
    · rw [update_of_ne hj]; exact L.isFramedLinkBand.smooth j
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hgp
    · rw [update_of_ne hj]; exact L.isFramedLinkBand.periodic j
  · exact L.isFramedLinkBand.injective j k s t (by rw [← hcur, ← hcur]; exact h)
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self, show (fun u => (g u).proj) = fun u => (L.band j u).proj from funext hproj]
      exact hind t
    · rw [update_of_ne hj]
      exact L.isFramedLinkBand.independent j t

omit [FiniteDimensional ℝ E] in
/-- Nowhere tangent fields along one component that deform into each other give isotopic links. -/
lemma isIsotopic_update {G : ℝ × ℝ → TangentBundle I M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ G) (hGp : ∀ s, Periodic (fun t => G (s, t)) 1)
    (hproj : ∀ s t, (G (s, t)).proj = (L.band i t).proj)
    (hind : ∀ s t, LinearIndependent ℝ (M := E)
      ![modelVec (I := I) (curveVelocity I (fun u => (L.band i u).proj) t),
        modelVec (I := I) (G (s, t)).2])
    {g₀ g₁ : ℝ → TangentBundle I M} (h₀ : IsFramedLinkBand (update L.band i g₀))
    (h₁ : IsFramedLinkBand (update L.band i g₁)) (e₀ : ∀ t, G (0, t) = g₀ t)
    (e₁ : ∀ t, G (1, t) = g₁ t) :
    FramedLink.IsIsotopic (⟨_, update L.band i g₀, h₀⟩ : FramedLink I M)
      ⟨_, update L.band i g₁, h₁⟩ := by
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun j p => update L.band i (fun t => G (p.1, t)) j p.2, fun j => ?_,
    fun s => ?_, fun j t => ?_, fun j t => ?_⟩
  · rcases eq_or_ne j i with hj | hj
    · rw [hj]; simp only [update_self]; exact hG
    · simp only [update_of_ne hj]
      exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
  · exact isFramedLinkBand_update
      (hG.comp (f := fun t => (s, t)) (contDiff_const.prodMk contDiff_id).contMDiff)
      (hGp s) (hproj s) (hind s)
  · rcases eq_or_ne j i with hj | hj
    · simp [hj, e₀]
    · simp [update_of_ne hj]
  · rcases eq_or_ne j i with hj | hj
    · simp [hj, e₁]
    · simp [update_of_ne hj]

/-- A second normal field along a component, making a frame with the velocity and the framing. -/
structure IsNormalField (L : FramedLink I M) (i : Fin L.numComponents)
    (u : ℝ → TangentBundle I M) : Prop where
  smooth : ContMDiff 𝓘(ℝ) I.tangent ∞ u
  periodic : Periodic u 1
  proj : ∀ t, (u t).proj = (L.band i t).proj
  independent : ∀ t, LinearIndependent ℝ (M := E)
    ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
      modelVec (I := I) (L.band i t).2, modelVec (I := I) (u t).2]

namespace IsNormalField

variable {u : ℝ → TangentBundle I M} (hu : IsNormalField L i u)
include hu

omit [FiniteDimensional ℝ E] in
lemma contMDiff_rotated {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ τ : P → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => rotatedPoint (L.band i (τ p)) (u (τ p)) (θ p) :=
  contMDiff_combination (X := fun p => L.band i (τ p)) (Y := fun p => u (τ p))
    ((L.isFramedLinkBand.smooth i).comp hτ.contMDiff) (hu.smooth.comp hτ.contMDiff)
    (fun p => hu.proj (τ p)) (Real.contDiff_cos.comp hθ) (Real.contDiff_sin.comp hθ)

omit [FiniteDimensional ℝ E] in
lemma periodic_rotated {θ : ℝ → ℝ} {n : ℤ} (hθ : ∀ t, θ (t + 1) = θ t + n * (2 * π)) :
    Periodic (fun t => rotatedPoint (L.band i t) (u t) (θ t)) 1 := fun t => by
  simp only [L.isFramedLinkBand.periodic i t, hu.periodic t, hθ t]
  simp only [rotatedPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

omit [FiniteDimensional ℝ E] in
lemma linearIndependent_rotated (φ t : ℝ) : LinearIndependent ℝ (M := E)
    ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
      modelVec (I := I) (rotatedPoint (L.band i t) (u t) φ).2] := by
  have h := linearIndependent_pair_combination (hu.independent t) (a := 0) (b := Real.cos φ)
    (c := Real.sin φ) (by
      by_contra hh
      rw [not_or, not_not, not_not] at hh
      simpa [hh.1, hh.2] using Real.cos_sq_add_sin_sq φ)
  rwa [zero_smul, zero_add] at h

omit [FiniteDimensional ℝ E] in
lemma isFramedLinkBand_rotated {θ : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n) :
    IsFramedLinkBand (update L.band i fun t => rotatedPoint (L.band i t) (u t) (θ t)) :=
  isFramedLinkBand_update (hu.contMDiff_rotated hθ.1 contDiff_id) (hu.periodic_rotated hθ.2)
    (fun _ => rfl) fun t => hu.linearIndependent_rotated _ t

end IsNormalField

/-- The link with the framing of one component turned by an angle. -/
def rotatedLink {u : ℝ → TangentBundle I M} (hu : IsNormalField L i u) {θ : ℝ → ℝ} {n : ℤ}
    (hθ : IsAngle θ n) : FramedLink I M :=
  ⟨L.numComponents, _, hu.isFramedLinkBand_rotated hθ⟩

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {u : ℝ → TangentBundle I M}

/-- Angles with the same number of turns give the same class. -/
lemma mk_rotatedLink_eq (hu : IsNormalField L i u) {θ θ' : ℝ → ℝ} {n : ℤ} (hθ : IsAngle θ n)
    (hθ' : IsAngle θ' n) :
    SkeinModule.mk o R A (rotatedLink hu hθ) = SkeinModule.mk o R A (rotatedLink hu hθ') := by
  let χ : ℝ → ℝ := Real.smoothTransition
  let ψ : ℝ × ℝ → ℝ := fun p => (1 - χ p.1) * θ p.2 + χ p.1 * θ' p.2
  have hψ : ContDiff ℝ ∞ ψ :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hθ.1.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hθ'.1.comp contDiff_snd))
  refine SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_update
    (G := fun p => rotatedPoint (L.band i p.2) (u p.2) (ψ p))
    (hu.contMDiff_rotated hψ contDiff_snd)
    (fun s => hu.periodic_rotated (θ := fun t => ψ (s, t)) (n := n) fun t => ?_)
    (fun _ _ => rfl) (fun s t => hu.linearIndependent_rotated _ t) _ _ (fun t => ?_) fun t => ?_)
  · simp only [ψ, hθ.2 t, hθ'.2 t]
    ring
  · simp [ψ, χ, Real.smoothTransition.zero]
  · simp [ψ, χ, Real.smoothTransition.one]

omit [FiniteDimensional ℝ E] in
/-- Every framing of a component deforms, through nowhere tangent fields, to a turned one. -/
theorem exists_rotated_family (hE : finrank ℝ E = 3) (hu : IsNormalField L i u)
    {g : ℝ → TangentBundle I M} (h : IsFramedLinkBand (update L.band i g))
    (hproj : ∀ t, (g t).proj = (L.band i t).proj) :
    ∃ (n : ℤ) (θ : ℝ → ℝ) (_ : IsAngle θ n) (G : ℝ × ℝ → TangentBundle I M),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ G ∧ (∀ s, Periodic (fun t => G (s, t)) 1) ∧
      (∀ s t, (G (s, t)).proj = (L.band i t).proj) ∧
      (∀ s t, LinearIndependent ℝ (M := E)
        ![modelVec (I := I) (curveVelocity I (fun u => (L.band i u).proj) t),
          modelVec (I := I) (G (s, t)).2]) ∧
      (∀ t, G (0, t) = g t) ∧ ∀ t, G (1, t) = rotatedPoint (L.band i t) (u t) (θ t) := by
  have hg : ContMDiff 𝓘(ℝ) I.tangent ∞ g := by simpa using h.smooth i
  have hgp : Periodic g 1 := by simpa using h.periodic i
  have hgi : ∀ t, LinearIndependent ℝ (M := E)
      ![modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t),
        modelVec (I := I) (g t).2] := fun t => by
    have := h.independent i t
    rw [update_self, show (fun u => (g u).proj) = fun u => (L.band i u).proj from
      funext hproj] at this
    exact this
  obtain ⟨β, γ, hβ, hγ, hβp, hγp, hexp⟩ := exists_coefficients hE (L.isFramedLinkBand.smooth i)
    hu.smooth hg (L.isFramedLinkBand.periodic i) hu.periodic hgp hu.proj hproj hu.independent
  have hne : ∀ t, β t ≠ 0 ∨ γ t ≠ 0 := fun t => by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    obtain ⟨a, ha⟩ := hexp t
    rw [hh.1, hh.2, zero_smul, zero_smul, add_zero, add_zero] at ha
    have h2 := LinearIndependent.pair_iff.1 (hgi t) a (-1) (by rw [ha]; module)
    norm_num at h2
  obtain ⟨n, θ, hθ, hpos⟩ := exists_isAngle hβ hγ hβp hγp hne
  let χ : ℝ → ℝ := Real.smoothTransition
  let G : ℝ × ℝ → TangentBundle I M := fun p =>
    ⟨(g p.2).proj, ((1 - χ p.1) • modelVec (I := I) (g p.2).2 +
      χ p.1 • modelVec (I := I) (rotatedPoint (L.band i p.2) (u p.2) (θ p.2)).2 : E)⟩
  refine ⟨n, θ, hθ, G,
    contMDiff_combination (X := fun p : ℝ × ℝ => g p.2)
      (Y := fun p => rotatedPoint (L.band i p.2) (u p.2) (θ p.2))
      (hg.comp contDiff_snd.contMDiff) (hu.contMDiff_rotated (hθ.1.comp contDiff_snd) contDiff_snd)
      (fun p => (hproj p.2).symm)
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))
      (Real.smoothTransition.contDiff.comp contDiff_fst),
    fun s t => ?_, fun s t => hproj t, fun s t => ?_, fun t => ?_, fun t => ?_⟩
  · exact congrArg₂ (fun p q : TangentBundle I M => (⟨p.proj,
      ((1 - χ s) • modelVec (I := I) p.2 + χ s • modelVec (I := I) q.2 : E)⟩ :
        TangentBundle I M)) (hgp t) (hu.periodic_rotated hθ.2 t)
  · obtain ⟨a, ha⟩ := hexp t
    have hin := linearIndependent_pair_combination (hu.independent t) (a := (1 - χ s) * a)
      (b := (1 - χ s) * β t + χ s * Real.cos (θ t))
      (c := (1 - χ s) * γ t + χ s * Real.sin (θ t)) (by
        by_contra hh
        rw [not_or, not_not, not_not] at hh
        have h0 : (1 - χ s) * (β t * Real.cos (θ t) + γ t * Real.sin (θ t)) + χ s = 0 := by
          linear_combination Real.cos (θ t) * hh.1 + Real.sin (θ t) * hh.2 -
            χ s * Real.cos_sq_add_sin_sq (θ t)
        have h1 := Real.smoothTransition.nonneg s
        have h2 := Real.smoothTransition.le_one s
        rcases h2.eq_or_lt with h3 | h3
        · simp [χ, h3] at h0
        · linarith [mul_pos (sub_pos.2 h3) (hpos t), show χ s = Real.smoothTransition s from rfl])
    refine (congrArg (fun v : E => LinearIndependent ℝ ![modelVec (I := I)
      (curveVelocity I (fun s => (L.band i s).proj) t), v]) ?_).mp hin
    show _ = (1 - χ s) • modelVec (I := I) (g t).2 + χ s • (Real.cos (θ t) •
      modelVec (I := I) (L.band i t).2 + Real.sin (θ t) • modelVec (I := I) (u t).2)
    rw [ha]
    module
  · simp [G, χ, Real.smoothTransition.zero]
  · simp only [G, χ, Real.smoothTransition.one, sub_self, zero_smul, zero_add, one_smul]
    exact TotalSpace.ext (hproj t) HEq.rfl

/-- Every framing of a component has the class of a turned framing. -/
theorem exists_mk_eq_rotatedLink (hE : finrank ℝ E = 3) (hu : IsNormalField L i u)
    {g : ℝ → TangentBundle I M} (h : IsFramedLinkBand (update L.band i g))
    (hproj : ∀ t, (g t).proj = (L.band i t).proj) :
    ∃ (n : ℤ) (θ : ℝ → ℝ) (hθ : IsAngle θ n),
      SkeinModule.mk o R A (⟨_, _, h⟩ : FramedLink I M) =
        SkeinModule.mk o R A (rotatedLink hu hθ) := by
  obtain ⟨n, θ, hθ, G, hG, hGp, hGproj, hGi, h0, h1⟩ := exists_rotated_family hE hu h hproj
  exact ⟨n, θ, hθ, SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_update hG hGp hGproj hGi h _ h0 h1)⟩

variable (o R A) in
/-- One class is a power of `-A³` times the other. -/
def IsFramingMultiple (x y : SkeinModule o R A) : Prop :=
  ∃ k : ℤ, x = (↑((-(A ^ 3)) ^ k) : R) • y

namespace IsFramingMultiple

variable {x y z : SkeinModule o R A}

lemma of_eq (h : x = y) : IsFramingMultiple o R A x y := ⟨0, by simp [h]⟩

lemma symm (h : IsFramingMultiple o R A x y) : IsFramingMultiple o R A y x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel]; simp⟩

lemma trans (h : IsFramingMultiple o R A x y) (h' : IsFramingMultiple o R A y z) :
    IsFramingMultiple o R A x z := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k + l, by rw [smul_smul, ← Units.val_mul, ← zpow_add]⟩

/-- At `A = -1` a multiple by a power of `-A³` is an equality. -/
lemma eq_of_neg_one {x y : SkeinModule o R (-1 : Rˣ)} (h : IsFramingMultiple o R (-1) x y) :
    x = y := by
  obtain ⟨k, rfl⟩ := h
  rw [show -((-1 : Rˣ) ^ 3) = 1 from Units.ext (by norm_num), one_zpow, Units.val_one, one_smul]

end IsFramingMultiple

/-- If one more turn always multiplies the class by a power of `-A³`, so does every change of the
framing of the component. -/
theorem mk_update_isFramingMultiple (hE : finrank ℝ E = 3) (hu : IsNormalField L i u)
    (hturn : ∀ n : ℤ, ∃ (θ θ' : ℝ → ℝ) (hθ : IsAngle θ n) (hθ' : IsAngle θ' (n + 1)),
      IsFramingMultiple o R A (SkeinModule.mk o R A (rotatedLink hu hθ))
        (SkeinModule.mk o R A (rotatedLink hu hθ')))
    {g : ℝ → TangentBundle I M} (h : IsFramedLinkBand (update L.band i g))
    (hproj : ∀ t, (g t).proj = (L.band i t).proj) :
    IsFramingMultiple o R A (SkeinModule.mk o R A (⟨_, _, h⟩ : FramedLink I M))
      (SkeinModule.mk o R A L) := by
  have key : ∀ (n : ℤ) (θ : ℝ → ℝ) (hθ : IsAngle θ n),
      IsFramingMultiple o R A (SkeinModule.mk o R A (rotatedLink hu hθ))
        (SkeinModule.mk o R A L) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      intro θ hθ
      have h0 : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
      rw [mk_rotatedLink_eq hu hθ h0]
      refine .of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_))
      rcases eq_or_ne j i with hj | hj
      · simp [rotatedLink, rotatedPoint, hj]; rfl
      · exact (congrFun (update_of_ne hj _ _) t).symm
    | succ k ih =>
      intro θ hθ
      obtain ⟨θ₀, θ₁, h₀, h₁, he⟩ := hturn k
      rw [mk_rotatedLink_eq hu hθ h₁]
      exact he.symm.trans (ih θ₀ h₀)
    | pred k ih =>
      intro θ hθ
      obtain ⟨θ₀, θ₁, h₀, h₁, he⟩ := hturn (-(k : ℤ) - 1)
      have h₁' : IsAngle θ₁ (-(k : ℤ)) := by simpa using h₁
      rw [mk_rotatedLink_eq hu hθ h₀]
      exact he.trans (ih θ₁ h₁')
  obtain ⟨n, θ, hθ, he⟩ := exists_mk_eq_rotatedLink (o := o) (R := R) (A := A) hE hu h hproj
  exact (IsFramingMultiple.of_eq he).trans (key n θ hθ)

end Canon.Skein

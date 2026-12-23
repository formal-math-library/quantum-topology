import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.RadialShift
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.SmallCircles
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.WindingLoops

/-!
# Ends of the product of the circle and a punctured plane in tubes

A map of the product of the circle and a punctured plane has a tube at a puncture when near the
puncture it is, in the tube, linear on the two angles by a matrix of determinant one, up to a
smooth correction and a change of the local coordinate. Such a map carries small loops about the
puncture, with any number of turns along the circle, to winding loops in the tube.

## Main definitions

* `Canon.Skein.IsTubeEnd`

## Main results

* `Canon.Skein.IsTubeEnd.comp`, `Canon.Skein.IsTubeEnd.push`
* `Canon.Skein.IsTubeEnd.exists_isWindingLoop`
-/

noncomputable section

open Real Set Function Filter
open Canon.SolidTorus (cover coverPoint radialShift)
open Canon.LensGluing (phase)
open scoped Topology ContDiff Manifold

namespace Canon.Skein

/-- The point of a tube over a point of the circle and a point near a puncture. -/
def endPoint (α β γ δ : ℤ) (D : ℂ → ℂ) (f g ρ : ℂ → ℝ) (u : Circle) (w : ℂ) : Circle × ℂ :=
  (u ^ α * phase (D w) ^ β * Circle.exp (f w),
    (ρ w : ℂ) * ((u ^ γ * phase (D w) ^ δ * Circle.exp (g w) : Circle) : ℂ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near the puncture at the origin of the chart `χ` the map `F` lies in the tube `τ`, given on
the angles by the matrix `(α, β; γ, δ)` in some local coordinate. -/
structure IsTubeEnd (τ F : Circle × ℂ → M) (χ : ℂ → ℂ) (α β γ δ : ℤ) : Prop where
  det_eq_one : α * δ - β * γ = 1
  coords : ∃ (D : ℂ → ℂ) (f g ρ : ℂ → ℝ), (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ D w) ∧ D 0 = 0 ∧
    0 < LinearMap.det (fderiv ℝ D 0).toLinearMap ∧ (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w) ∧
    (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ g w) ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ ∞ ρ w ∧ 0 < ρ w ∧
      ∀ u, F (u, χ w) = τ (endPoint α β γ δ D f g ρ u w)

namespace IsTubeEnd

variable {τ F G : Circle × ℂ → M} {χ χ' : ℂ → ℂ} {α β γ δ : ℤ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A smooth map with derivative of positive determinant keeps punctured neighbourhoods. -/
lemma tendsto_punctured {h : ℂ → ℂ} (hh : DifferentiableAt ℝ h 0) (h0 : h 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ h 0).toLinearMap) :
    Tendsto h (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hb : Bijective (fderiv ℝ h 0) :=
    ((fderiv ℝ h 0).toLinearMap.equivOfDetNeZero hdet.ne').bijective
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ h 0).toLinearMap
    (LinearMap.ker_eq_bot.2 hb.injective)
  have hne := hh.hasFDerivAt.eventually_ne (c := h 0) ⟨K, hK⟩
  rw [h0] at hne
  exact tendsto_nhdsWithin_iff.2 ⟨(h0 ▸ hh.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, hne⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A change of the chart at the puncture keeps the end. -/
theorem comp (hF : IsTubeEnd τ F χ α β γ δ) {h : ℂ → ℂ}
    (hh : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ h w) (h0 : h 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ h 0).toLinearMap)
    (hG : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u, G (u, χ' w) = F (u, χ (h w))) :
    IsTubeEnd τ G χ' α β γ δ := by
  obtain ⟨D, f, g, ρ, hD, hD0, hDdet, hf, hg, hρ⟩ := hF.coords
  have hd := hh.self_of_nhds.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hD' := hD.self_of_nhds.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa [h0] using hd.continuousAt.tendsto
  refine ⟨hF.det_eq_one, D ∘ h, f ∘ h, g ∘ h, ρ ∘ h, ?_, by simp [h0, hD0], ?_, ?_, ?_, ?_⟩
  · filter_upwards [hh, ht.eventually hD] with w a b using b.comp w a
  · rw [fderiv_comp 0 (h0.symm ▸ hD') hd, h0, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos hDdet hdet
  · filter_upwards [hh, ht.eventually hf] with w a b using b.comp w a
  · filter_upwards [hh, ht.eventually hg] with w a b using b.comp w a
  · filter_upwards [hG, hh.filter_mono nhdsWithin_le_nhds,
      (tendsto_punctured hd h0 hdet).eventually hρ] with w e a ⟨b, c, k⟩
    exact ⟨b.comp w a, c, fun u => (e u).trans (k u)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A radial push of the tube keeps the end. -/
theorem push (hF : IsTubeEnd τ F χ α β γ δ) {P : M → M}
    (hP : ∀ p : Circle × ℂ, p.2 ≠ 0 → P (τ p) = τ (radialShift Torus.push p)) :
    IsTubeEnd τ (P ∘ F) χ α β γ δ := by
  obtain ⟨D, f, g, ρ, hD, hD0, hDdet, hf, hg, hρ⟩ := hF.coords
  refine ⟨hF.det_eq_one, D, f, g, Torus.push ∘ ρ, hD, hD0, hDdet, hf, hg, ?_⟩
  filter_upwards [hρ] with w ⟨hs, hpos, he⟩
  refine ⟨(SolidTorus.isRadialProfile_push.contDiffAt _ hpos).comp w hs,
    SolidTorus.isRadialProfile_push.pos hpos, fun u => ?_⟩
  have hne : (endPoint α β γ δ D f g ρ u w).2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero _)
  rw [comp_apply, he, hP _ hne]
  refine congrArg τ (Prod.ext rfl ?_)
  simp only [radialShift, endPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, Complex.real_smul, comp_apply]
  rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The open ball is in the range of the thin tube. -/
lemma mem_range_tube {p : Circle × ℂ} (hp : ‖p.2‖ < 1) : p ∈ range SolidTorus.tube := by
  have h1 : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have hs : 0 < √(2 / (1 - ‖p.2‖ ^ 2)) := by positivity
  refine ⟨(p.1, √(2 / (1 - ‖p.2‖ ^ 2)) • p.2), Prod.ext rfl ?_⟩
  simp only [SolidTorus.tube, norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
    Real.sq_sqrt (div_nonneg two_pos.le h1.le), smul_smul]
  rw [show 2 / (1 - ‖p.2‖ ^ 2) * ‖p.2‖ ^ 2 + 2 = 2 / (1 - ‖p.2‖ ^ 2) by field_simp; ring,
    inv_mul_cancel₀ hs.ne', one_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The image of the closed ball is in the closure of the thin tube. -/
lemma apply_mem_closure (hτ : Continuous τ) {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 1) :
    τ p ∈ closure (range (τ ∘ SolidTorus.tube)) := by
  have h : p ∈ closure ((univ : Set Circle) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [closure_prod_eq, closure_ball (0 : ℂ) one_ne_zero]
    exact ⟨subset_closure (mem_univ _), mem_closedBall_zero_iff.2 hp⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hτ ⟨p, h, rfl⟩)
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  obtain ⟨x, rfl⟩ := mem_range_tube (mem_ball_zero_iff.1 hq)
  exact ⟨x, rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- The image of a vector of the cover under a map is the velocity of the image of a line. -/
lemma tangentMap_coverPoint_eq {K : Circle × ℂ → M} {x v : ℝ × ℂ} {y u : ℝ × ℂ}
    (hG : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I G (cover x))
    (hK : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I K (cover y)) {m : ℝ → ℝ × ℂ}
    (hm : HasDerivAt m u 0) (hm0 : m 0 = y)
    (he : ∀ s, G (cover (x + s • v)) = K (cover (m s))) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I G (coverPoint x v) =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I K (coverPoint y u) := by
  have key : ∀ {N : Circle × ℂ → M} {n : ℝ → ℝ × ℂ} {n' : ℝ × ℂ},
      MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I N (cover (n 0)) → HasDerivAt n n' 0 →
      tangentMap 𝓘(ℝ, ℝ) I (N ∘ (cover ∘ n)) ⟨0, (1 : ℝ)⟩ =
        tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I N (coverPoint (n 0) n') := fun {N n n'} hN hn => by
    have hn' := hn.differentiableAt.mdifferentiableAt
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (n 0) :=
      SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    rw [tangentMap_comp_at _ hN (hc.comp 0 hn'), tangentMap_comp_at _ hc hn']
    refine congrArg (tangentMap _ I N) (congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) _ cover)
      (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
    have h1 : fderiv ℝ n 0 (1 : ℝ) = n' := fderiv_apply_one_eq_deriv.trans hn.deriv
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) n 0 (1 : ℝ) = n'
    rw [mfderiv_eq_fderiv]
    exact h1
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have e1 := key (N := G) (by simpa using hG) hl
  have e2 := key (N := K) (by simpa [hm0] using hK) hm
  simp only [zero_smul, add_zero] at e1
  rw [hm0] at e2
  rw [← e1, ← e2]
  exact congrArg (fun c => tangentMap 𝓘(ℝ, ℝ) I c ⟨0, (1 : ℝ)⟩) (funext he)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Small loops about the puncture, framed along the circle, go to winding loops in the tube. -/
theorem exists_isWindingLoop (hF : IsTubeEnd τ F χ α β γ δ)
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ)
    (hs : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ F (u, χ w) ∧
      F (u, χ w) ∉ closure (range (τ ∘ SolidTorus.tube))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (θ : ℝ → ℝ) (n : ℤ), ContDiff ℝ ∞ θ →
      (∀ t, θ (t + 1) = θ t + 2 * π * n) → ∃ Θ P Ψ : ℝ → ℝ,
        IsWindingLoop α γ (α * n + β, γ * n + δ) Θ P Ψ ∧ ∀ t,
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I F (coverPoint (θ t, χ (circleAt ε t)) (2 * π, 0)) =
          tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ
            (coverPoint (loopPoint Θ P Ψ t) (loopFraming α γ P Ψ 1 0 t)) := by
  obtain ⟨D, f, g, ρ, hD, hD0, hDdet, hf, hg, hρ⟩ := hF.coords
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hρ.and hs))
  filter_upwards [exists_smallCircle_angle hD hD0 hDdet hf hg α γ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ε ⟨A, hA, hA1, hfc, hgc, hAe, hmono⟩
    (hε : 0 < ε) hεr θ n hθ hθ1
  set w := circleAt ε
  have H : ∀ t, _ := fun t => hall (y := w t) (by simpa [w, norm_circleAt hε] using hεr)
    (norm_pos_iff.1 ((norm_circleAt hε t).symm ▸ hε))
  set Θ : ℝ → ℝ := fun t => α * θ t + β * A t + f (w t)
  set Ψ : ℝ → ℝ := fun t => γ * θ t + δ * A t + g (w t)
  set P : ℝ → ℝ := fun t => Real.log (ρ (w t))
  have hw1 : ∀ t, w (t + 1) = w t := fun t => by simp [w, circleAt, SolidTorus.turn_add_one]
  have hend : ∀ (s : ℝ) (t : ℝ), endPoint α β γ δ D f g ρ (Circle.exp (θ t + s * (2 * π))) (w t) =
      cover (Θ t + s * (2 * π * α),
        Complex.exp ((P t : ℂ) + (Ψ t + s * (2 * π * γ) : ℝ) * Complex.I)) := fun s t => by
    refine Prod.ext ?_ ?_
    · simp only [endPoint, cover, Θ, ← hAe t, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
      congr 1
      ring
    · simp only [endPoint, cover, P, ← hAe t, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (H t).1.2.1, Circle.coe_exp]
      congr 3
      simp only [Ψ]
      push_cast
      ring
  have hP : ∀ t, 0 < P t := fun t => by
    refine Real.log_pos (lt_of_not_ge fun hle => (H t).2 (Circle.exp (θ t + 0 * (2 * π))) |>.2 ?_)
    rw [(H t).1.2.2, hend]
    refine apply_mem_closure hτ.continuous ?_
    simpa [cover, Complex.norm_exp, P, Real.exp_log (H t).1.2.1] using hle
  refine ⟨Θ, P, Ψ, ⟨?_, ?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, hP, fun t => ?_⟩,
    fun t => ?_⟩
  · exact ((contDiff_const.mul hθ).add (contDiff_const.mul hA)).add hfc
  · exact contDiff_iff_contDiffAt.2 fun t =>
      ((H t).1.1.comp t (contDiff_circleAt ε).contDiffAt).log (H t).1.2.1.ne'
  · exact ((contDiff_const.mul hθ).add (contDiff_const.mul hA)).add hgc
  · simp only [Θ, hθ1, hA1, hw1]; push_cast; ring
  · simp only [P, hw1]
  · simp only [Ψ, hθ1, hA1, hw1]; push_cast; ring
  · linear_combination hF.det_eq_one
  · have hdet : (α : ℝ) * δ - β * γ = 1 := by exact_mod_cast hF.det_eq_one
    have hθd := (hθ.differentiable (by simp) t).hasDerivAt
    have hAd := (hA.differentiable (by simp) t).hasDerivAt
    have hfd := (hfc.differentiable (by simp) t).hasDerivAt
    have hgd := (hgc.differentiable (by simp) t).hasDerivAt
    have hΨ : HasDerivAt Ψ _ t :=
      ((hθd.const_mul (γ : ℝ)).add (hAd.const_mul (δ : ℝ))).add hgd
    have hΘ : HasDerivAt Θ _ t :=
      ((hθd.const_mul (α : ℝ)).add (hAd.const_mul (β : ℝ))).add hfd
    rw [hΨ.deriv, hΘ.deriv]
    have := hmono t
    linear_combination this - (deriv A t) * hdet
  · have hm : HasDerivAt (fun s : ℝ => ((Θ t + s * (2 * π * α),
        Complex.exp ((P t : ℂ) + (Ψ t + s * (2 * π * γ) : ℝ) * Complex.I)) : ℝ × ℂ))
        (loopFraming α γ P Ψ 1 0 t) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (Θ t)).prodMk
        (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (Ψ t)).ofReal_comp.mul_const
          Complex.I).const_add (P t : ℂ)).cexp).congr_deriv ?_
      simp [loopFraming]
    refine tangentMap_coverPoint_eq ?_ (hτ.mdifferentiableAt (by simp)) hm
      (by simp [loopPoint]) fun s => ?_
    · exact ((H t).2 (Circle.exp (θ t))).1.mdifferentiableAt (by simp)
    · rw [← hend s t, show ((θ t, χ (circleAt ε t)) : ℝ × ℂ) + s • ((2 * π, 0) : ℝ × ℂ) =
        (θ t + s * (2 * π), χ (w t)) by simp [w], ← (H t).1.2.2]
      rfl

end IsTubeEnd

end Canon.Skein

end

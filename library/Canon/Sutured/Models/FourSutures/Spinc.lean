/-
The two generators of the diagram have different structures.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Sutured.Models.FourSutures.Crossings

/-!
# The structures of the two generators

The structure of the crossing `i` is the class of a field that agrees with the field of the diagram
over the disc at `-i`, that of the crossing `-i` of one that agrees with it over the disc at `i`.
Over these two discs the field runs along the core in opposite directions.  So if the two classes
were equal, a family with fixed boundary values would join the two systems of coordinates over the
disc, and the map on the sphere that they make would be nullhomotopic; but it is homotopic to a
linear isomorphism.

## Main results

* `Sutured.FourSutures.exists_generators_spinc_ne`: the two generators have different structures.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (immersion derivEquiv turned shadow continuous_shadow norm_shadow_sq
  norm_shadow_le farPoint re_sq_add_im_sq contMDiff_immersion derivEquiv_apply)

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The coordinates of the field at `-i` and at `i`, over the two hemispheres. -/
def discs (p : S2) : E3 :=
  if 0 ≤ p.1 2 then coords (-Complex.I, shadow p.1) else coords (Complex.I, shadow p.1)

/-- No family with fixed boundary values joins the coordinates at `i` to those at `-i`. -/
theorem not_exists_disc_homotopy {H : ℝ × S2 → E3} (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H (t, p) ≠ 0)
    (h0 : ∀ p, H (0, p) = coords (Complex.I, shadow p.1))
    (h1 : ∀ p, H (1, p) = coords (-Complex.I, shadow p.1)) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : S2, p.1 2 = 0 → H (t, p) = coords (Complex.I, shadow p.1) := by
  intro hb
  have hc : ∀ z : ℂ, Continuous fun w : E2 => coords (z, w) := fun z =>
    contDiff_coords.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous fun p : S2 => shadow p.1 := continuous_shadow.comp continuous_subtype_val
  have hc2 : Continuous fun p : S2 => p.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hz : ∀ {z : ℂ}, z.im ≠ 0 → ∀ w : E2, ‖w‖ ≤ 1 → coords (z, w) ≠ 0 := fun h w hw h0 =>
    h ((coords_eq_zero_iff hw).1 h0).2
  have hdc : Continuous discs := Continuous.if_le ((hc _).comp hs) ((hc _).comp hs) continuous_const
    hc2 fun p hp => by
      have hn : ‖shadow p.1‖ = 1 := by
        have := norm_shadow_sq p
        rw [← hp] at this
        nlinarith [norm_nonneg (shadow p.1)]
      exact (coords_of_norm_eq_one _ hn).trans (coords_of_norm_eq_one _ hn).symm
  have hd0 : ∀ p, discs p ∈ ({0}ᶜ : Set E3) := fun p => by
    unfold discs
    split_ifs
    exacts [hz (by simp) _ (norm_shadow_le p), hz (by simp) _ (norm_shadow_le p)]
  let f : C(S2, ({0}ᶜ : Set E3)) := ⟨fun p => ⟨discs p, hd0 p⟩, hdc.subtype_mk _⟩
  let L : E3 ≃L[ℝ] E3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm).toContinuousLinearEquiv
  refine SolidTorusExample.not_nullhomotopic_of_segment L (f := f) (fun t ht p h => ?_)
    (SolidTorusExample.nullhomotopic_of_disc_homotopy (C₀ := fun w => coords (Complex.I, w))
      (C₁ := fun w => coords (-Complex.I, w)) (hc _).continuousOn (hz (by simp)) hH hne h0 h1 hb
      fun p => rfl)
  have e : ∀ i, ((1 - t) • discs p + t • L p.1) i = 0 := fun i => congrArg (fun v : E3 => v i) h
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  have hL : L p.1 0 = p.1 1 ∧ L p.1 1 = p.1 2 ∧ L p.1 2 = p.1 0 := ⟨rfl, rfl, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL] at e0 e1 e2
  have hd : discs p 0 = p.1 1 - bend (shadow p.1) * p.1 0 ∧
      discs p 2 = p.1 0 - bend (shadow p.1) * p.1 1 := by
    unfold discs
    split_ifs <;> exact ⟨rfl, rfl⟩
  rw [hd.1] at e0
  rw [hd.2] at e2
  have hw : shadow p.1 = 0 := by
    refine eq_zero_of_saddle_zero (norm_shadow_le p) (r := (1 - t) * bend (shadow p.1)) ?_ ?_ ?_
    · rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1]))
    · show p.1 1 = _ * p.1 0
      linarith
    · show p.1 0 = _ * p.1 1
      linarith
  have hp := norm_shadow_sq p
  rw [hw, norm_zero] at hp
  rcases sq_eq_one_iff.1 (show p.1 2 ^ 2 = 1 by linarith) with h2 | h2
  · simp [discs, h2, hw, coords, sqNorm, fade_of_le] at e1
    linarith [ht.2]
  · simp [discs, h2, hw, coords, sqNorm, fade_of_le, show ¬(1 : ℝ) ≤ 0 by norm_num] at e1
    linarith [ht.2]

/-- The vector with its coordinates turned back. -/
theorem turned_conj_turned (z : Circle) (c : E3) :
    turned ((starRingEnd ℂ) (z : ℂ)) (turned (z : ℂ) c) = c := by
  have hz := re_sq_add_im_sq z
  ext i
  fin_cases i
  · simp [turned]; linear_combination c 0 * hz
  · simp [turned]; linear_combination c 1 * hz
  · simp [turned]

/-- Two compatible fields of which one agrees with the field over the disc at `-i`, the other over
the disc at `i`, and both on the boundary, are not homologous. -/
theorem not_areHomologousFields {u v : ∀ y : SolidTorus, TangentSpace (𝓡∂ 3) y}
    (hu : sutures.IsBoundaryCompatible u) (hv : sutures.IsBoundaryCompatible v)
    (hub : ∀ y ∈ (𝓡∂ 3).boundary SolidTorus, u y = field y)
    (hvb : ∀ y ∈ (𝓡∂ 3).boundary SolidTorus, v y = field y)
    (hui : ∀ y, (SolidTorus.angle y : ℂ) = -Complex.I → u y = field y)
    (hvi : ∀ y, (SolidTorus.angle y : ℂ) = Complex.I → v y = field y) :
    ¬ sutures.AreHomologousFields u v := by
  intro h
  obtain ⟨G, hG, hG0, hG01, hGb⟩ := SolidTorusExample.exists_homotopy_rel rfl hu hv h
    fun y hy => (hub y hy).trans (hvb y hy).symm
  -- the point of the disc at the angle `a`, the angle and the time of the path
  let y : ℝ × S2 → SolidTorus := fun q =>
    SolidTorus.mk (Circle.exp (max (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * q.1)))
      (ClosedBall.mk (shadow q.2.1) (norm_shadow_le q.2))
  let s : ℝ → ℝ := fun t => min 1 (2 - 2 * t)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min zero_le_one (by linarith [ht.2]), min_le_left _ _⟩
  have hyc : Continuous y := SolidTorus.ofProd.continuous.comp (by
    refine Continuous.prodMk ?_ ?_
    · exact Circle.exp.continuous.comp (continuous_const.max
        (continuous_const.sub (continuous_const.mul continuous_fst)))
    · exact (continuous_shadow.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hfar : ∀ q, q.1 ∈ Icc (0 : ℝ) 1 → y q ≠ farPoint := fun q hq e => by
    have h1 : Circle.exp (max (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * q.1)) =
      Circle.exp Real.pi := congrArg SolidTorus.angle e
    have h2 := congrArg (fun w : Circle => (w : ℂ).re) h1
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at h2
    have h3 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (x := max (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * q.1)) (le_max_left _ _)
      (max_le (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hq.1]))
    linarith
  let K : ℝ × S2 → E3 := fun q => turned ((starRingEnd ℂ) (SolidTorus.angle (y q) : ℂ))
    (derivEquiv (y q) (G (s q.1) (y q)))
  have hK : ∀ q, G (s q.1) (y q) = field (y q) →
      K q = coords ((SolidTorus.angle (y q) : ℂ), shadow q.2.1) := fun q h => by
    refine (congrArg (turned ((starRingEnd ℂ) (SolidTorus.angle (y q) : ℂ)))
      ((congrArg (derivEquiv (y q)) h).trans ((derivEquiv (y q)).apply_symm_apply _))).trans ?_
    exact turned_conj_turned _ _
  have hat : ∀ {t a : ℝ} (p : S2), max (-(Real.pi / 2)) (Real.pi / 2 - 2 * Real.pi * t) = a →
      (SolidTorus.angle (y (t, p)) : ℂ) = Complex.exp (a * Complex.I) := fun p h => by
    rw [← h]
    exact Circle.coe_exp _
  have hI : ∀ p, (SolidTorus.angle (y (0, p)) : ℂ) = Complex.I := fun p => by
    rw [hat p (a := Real.pi / 2) (by
      rw [mul_zero, sub_zero]; exact max_eq_right (by linarith [Real.pi_pos]))]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hI' : ∀ p, (SolidTorus.angle (y (1, p)) : ℂ) = -Complex.I := fun p => by
    rw [hat p (a := -(Real.pi / 2)) (max_eq_left (by linarith [Real.pi_pos]))]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  refine not_exists_disc_homotopy (H := K) ?_ (fun t ht p h0 => ?_) (fun p => ?_) (fun p => ?_)
    fun t ht p hp => ?_
  · have h1 : ContinuousOn (fun q : ℝ × S2 => (⟨y q, G (s q.1) (y q)⟩ :
        TangentBundle (𝓡∂ 3) SolidTorus)) (Icc 0 1 ×ˢ univ) :=
      hG.comp (f := fun q : ℝ × S2 => (s q.1, y q)) (((continuous_const.min (continuous_const.sub
        (continuous_const.mul continuous_fst))).prodMk hyc).continuousOn)
        fun q hq => ⟨hs _ hq.1, hfar q hq.1⟩
    have h2 : Continuous fun v : TangentBundle (𝓡∂ 3) SolidTorus =>
        mvfderiv (𝓡∂ 3) immersion v.proj v.2 :=
      continuous_mvfderiv_apply (contMDiff_immersion.of_le (by simp))
    have h3 : Continuous fun q : ℂ × E3 => turned q.1 q.2 := by
      have hc : ∀ i, Continuous fun q : ℂ × E3 => q.2 i := fun i =>
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_snd
      have hre := Complex.continuous_re.comp (continuous_fst (X := ℂ) (Y := E3))
      have him := Complex.continuous_im.comp (continuous_fst (X := ℂ) (Y := E3))
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (hre.mul (hc 0)).sub (him.mul (hc 1))
      · exact (him.mul (hc 0)).add (hre.mul (hc 1))
      · exact hc 2
    have hz : Continuous fun q : ℝ × S2 => (starRingEnd ℂ) (SolidTorus.angle (y q) : ℂ) :=
      Complex.continuous_conj.comp (continuous_subtype_val.comp
        (SolidTorus.contMDiff_angle.continuous.comp hyc))
    refine (h3.comp_continuousOn (hz.continuousOn.prodMk (h2.comp_continuousOn h1))).congr
      fun q _ => ?_
    exact congrArg (turned _) (derivEquiv_apply _ _)
  · have h1 : turned ((((SolidTorus.angle (y (t, p)))⁻¹ : Circle)) : ℂ)
        (derivEquiv (y (t, p)) (G (s t) (y (t, p)))) = 0 := by
      rw [Circle.coe_inv_eq_conj]
      exact h0
    exact hG0 _ (hs t ht) _ (hfar (t, p) ht)
      ((derivEquiv (y (t, p))).map_eq_zero_iff.1 ((turned_eq_zero_iff _ _).1 h1))
  · rw [hK (0, p) ?_, hI]
    rw [show s (0 : ℝ) = 1 by simp [s], (hG01 _ (hfar (0, p) (by simp))).2]
    exact hvi _ (hI p)
  · rw [hK (1, p) ?_, hI']
    rw [show s (1 : ℝ) = 0 by simp [s], (hG01 _ (hfar (1, p) (by simp))).1]
    exact hui _ (hI' p)
  · have hn : ‖shadow p.1‖ = 1 := by
      have := norm_shadow_sq p
      rw [hp] at this
      nlinarith [norm_nonneg (shadow p.1)]
    have hb : y (t, p) ∈ (𝓡∂ 3).boundary SolidTorus := by
      rw [SolidTorus.boundary_eq]
      exact hn
    rw [hK (t, p) ((hGb _ _ hb).trans (hub _ hb))]
    exact (coords_of_norm_eq_one _ hn).trans (coords_of_norm_eq_one _ hn).symm

/-- The trajectory through the point `σ i` stays on its side of the core. -/
theorem coreCurve_im_nonneg {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    0 ≤ σ * (SolidTorus.angle (coreCurve σ t) : ℂ).im := by
  have h : (SolidTorus.angle (coreCurve σ t) : ℂ).im = Real.sin (angleAt σ t) := by
    rw [show (SolidTorus.angle (coreCurve σ t) : ℂ) = Complex.exp (angleAt σ t * Complex.I) from
      Circle.coe_exp _, Complex.exp_ofReal_mul_I_im]
  have h2 : 0 ≤ Real.sin (2 * Real.arctan (Real.exp (-t))) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg two_pos.le (Real.arctan_nonneg.2 (Real.exp_pos _).le))
    (by linarith [Real.arctan_lt_pi_div_two (Real.exp (-t))])
  rw [h, angleAt]
  rcases hσ with rfl | rfl <;> simpa using h2

/-- The structure of the generator `σ i` is the class of a field that agrees with the field of the
diagram on the boundary and over the disc at `-σ i`. -/
theorem exists_isGeneratorSpinc {D : BalancedDiagram sutures} (hw : D.field = field) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct))
    (hpk : ∀ k, D.inclusion (p k) = coreCurve σ 0) :
    ∃ (v : ∀ y : SolidTorus, TangentSpace (𝓡∂ 3) y) (hv : sutures.IsBoundaryCompatible v),
      D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk sutures v hv) ∧
        (∀ y ∈ (𝓡∂ 3).boundary SolidTorus, v y = field y) ∧
        ∀ y, σ * (SolidTorus.angle y : ℂ).im = -1 → v y = field y := by
  have hc : ∀ _ : Fin D.size, IsMIntegralCurve (coreCurve σ) D.field := fun _ =>
    hw ▸ isMIntegralCurve_coreCurve hσ
  have him : Continuous fun y : SolidTorus => σ * (SolidTorus.angle y : ℂ).im :=
    continuous_const.mul (Complex.continuous_im.comp (continuous_subtype_val.comp
      SolidTorus.contMDiff_angle.continuous))
  obtain ⟨B, hBi, hBc, hBd, v, hv, hvB⟩ := D.exists_balls_of_generator hp hc
    (fun k => (hpk k).symm) (N := fun _ => {y | -1 / 2 < σ * (SolidTorus.angle y : ℂ).im})
    (fun _ => isOpen_lt continuous_const him) fun _ y hy => by
      have h : range (coreCurve σ) ⊆ {y | 0 ≤ σ * (SolidTorus.angle y : ℂ).im} :=
        range_subset_iff.2 (coreCurve_im_nonneg hσ)
      have h' : 0 ≤ σ * (SolidTorus.angle y : ℂ).im :=
        closure_minimal h (isClosed_le continuous_const him) hy
      show -1 / 2 < σ * (SolidTorus.angle y : ℂ).im
      linarith
  refine ⟨v, hv, ⟨p, B, fun _ => coreCurve σ, hp, hBi, hBd,
    fun k => ⟨hc k, (hpk k).symm, (hBc k).2⟩, v, hv, hvB, rfl⟩, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hvB y fun h => ?_, hw]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨Φ, m, r, -, hr, hB⟩ := (hBi k).exists_flat
    rw [hB] at hk
    obtain ⟨z, hz, rfl⟩ := hk
    exact disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := SolidTorus))
      (isInteriorPoint_of_mem_flat_source (Φ.map_target' (hr hz))) hy
  · rw [hvB y fun h => ?_, hw]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have := (hBc k).1 hk
    simp only [mem_ofPred, hy] at this
    norm_num at this

/-- The diagram has two generators with different structures. -/
theorem exists_generators_spinc_ne :
    ∃ (D : BalancedDiagram sutures) (x y : D.Generator) (s : sutures.Spinc), D.size = 1 ∧
      D.IsGeneratorSpinc x s ∧ ¬ D.IsGeneratorSpinc y s := by
  obtain ⟨D, hD, hw, hf⟩ := exists_balancedDiagram
  obtain ⟨x, p, hp, hpk⟩ := exists_generator hw hf (Or.inl rfl)
  obtain ⟨y, q, hq, hqk⟩ := exists_generator hw hf (Or.inr rfl)
  obtain ⟨u, hu, hxu, hub, hui⟩ := exists_isGeneratorSpinc hw (Or.inl rfl) hp hpk
  obtain ⟨v, hv, hyv, hvb, hvi⟩ := exists_isGeneratorSpinc hw (Or.inr rfl) hq hqk
  refine ⟨D, x, y, _, hD, hxu, fun h => ?_⟩
  have he := (D.existsUnique_isGeneratorSpinc y).unique h hyv
  exact not_areHomologousFields hu hv hub hvb (fun y hy => hui y (by rw [hy]; simp))
    (fun y hy => hvi y (by rw [hy]; simp)) ((SuturedManifold.Spinc.mk_eq_mk_iff hu hv).1 he)

end Sutured.FourSutures

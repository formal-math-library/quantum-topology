import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.OpenSurfaceCurve
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RadialLoop
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush

/-!
# Peripheral loops are isotopic to round loops

On a closed oriented surface a curve around a puncture bounds a smooth disc, in whose plane
coordinates circles that shrink towards the puncture form an isotopy to a small round loop.

## Main results

* `Canon.SimpleClosedCurve.IsPeripheralAt.isIsotopic_loop`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Function TopologicalSpace

namespace Canon.SimpleClosedCurve

open Skein

/-- A point of the shrinking circle round `b` has norm at most one and differs from `b`. -/
private lemma shrinkingCircle_mem {b u : ℂ} (hb : ‖b‖ < 1) (hu : ‖u‖ = 1) {σ ρ : ℝ}
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hρ : 0 < ρ) (hρb : ‖b‖ + ρ ≤ 1) :
    ‖(1 - σ) • b + (σ + (1 - σ) * ρ) • u‖ ≤ 1 ∧
      (1 - σ) • b + (σ + (1 - σ) * ρ) • u ≠ b := by
  have hR : 0 ≤ σ + (1 - σ) * ρ := add_nonneg h0 (mul_nonneg (sub_nonneg.2 h1) hρ.le)
  have hn : ‖(σ + (1 - σ) * ρ) • u‖ = σ + (1 - σ) * ρ := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hR]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hn, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    nlinarith [mul_le_mul_of_nonneg_left hρb (sub_nonneg.2 h1)]
  · intro h
    have h2 : (σ + (1 - σ) * ρ) • u = σ • b := by
      have := eq_sub_of_add_eq' h
      rw [this, sub_smul, one_smul, sub_sub_cancel]
    have h3 := congrArg (‖·‖) h2
    simp only [hn, norm_smul, Real.norm_of_nonneg h0] at h3
    rcases h0.eq_or_lt with rfl | hσ
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left hb hσ, mul_nonneg (sub_nonneg.2 h1) hρ.le]

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {U : Opens S.carrier}
  {γ : SimpleClosedCurve (𝓡 2) U} {v : S.carrier}

/-- A peripheral loop is isotopic to a round loop of some puncture chart. -/
theorem IsPeripheralAt.exists_loop_isIsotopic (h : γ.IsPeripheralAt v) :
    ∃ (e : ℂ → S.carrier) (he : IsPunctureChart (𝓡 2) U e v),
      γ.IsIsotopic (he.loop one_pos) := by
  classical
  obtain ⟨f, hf, hfb, hfr⟩ := h
  let F : ℂ → S.carrier := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else v
  have hFz : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F z = f ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hF : IsDiscMap F := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 (hf.continuous.congr fun z => ?_),
      fun a ha b hb hab => ?_⟩
    · exact (hFz z z.2).symm
    · rw [hFz a ha, hFz b hb] at hab
      exact congrArg Subtype.val (hf.injective hab)
  obtain ⟨γ₁, hγ₁⟩ := exists_curve_val (o := S.orientation) U γ
  have hγ₁r : γ₁.range = Subtype.val '' γ.range := by
    rw [SimpleClosedCurve.range, funext hγ₁]
    exact range_comp Subtype.val γ.toFun
  have hFb : F '' sphere 0 1 = γ₁.range := by
    rw [hγ₁r, ← hfb]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, (hFz z _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hFz z z.2⟩
  have hFd : F '' closedBall 0 1 = Set.range f := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFz z hz).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, hFz z z.2⟩
  obtain ⟨g, hg, hgs, hgi, hgd, hgc⟩ := γ₁.exists_planeChart_of_isDiscMap hF hFb
  rw [hFd] at hgd
  obtain ⟨b, hb, hbv⟩ : v ∈ g '' closedBall 0 1 := by
    rw [hgd]; exact (hfr.ge (mem_singleton v)).1
  have hvU : v ∉ U := (hfr.ge (mem_singleton v)).2
  have hb1 : ‖b‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 hb).lt_of_ne fun h1 => hvU ?_
    obtain ⟨y, -, hy⟩ : v ∈ Subtype.val '' γ.range :=
      hγ₁r ▸ hgc ▸ ⟨b, mem_sphere_zero_iff_norm.2 h1, hbv⟩
    exact hy ▸ y.2
  have hU : ∀ z, ‖z‖ ≤ 1 → z ≠ b → g z ∈ U := fun z hz hne => by
    by_contra hzU
    have : g z ∈ Set.range f \ U :=
      ⟨hgd ▸ mem_image_of_mem g (mem_closedBall_zero_iff.2 hz), hzU⟩
    rw [hfr, mem_singleton_iff, ← hbv] at this
    exact hne (hg.injective this)
  -- the chart
  set δ := (1 - ‖b‖) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set u := OpenPartialHomeomorph.univBall b δ with hu
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source b δ
  have hub : ∀ z, ‖u z‖ ≤ 1 := fun z => by
    have := u.map_source (x := z) (hus ▸ mem_univ z)
    rw [hu, OpenPartialHomeomorph.univBall_target b hδ0, mem_ball_iff_norm] at this
    linarith [norm_le_norm_add_norm_sub' (u z) b]
  have hu0 : u 0 = b := OpenPartialHomeomorph.univBall_apply_zero b δ
  have hud : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have he : IsPunctureChart (𝓡 2) U (g ∘ u) v :=
    { isOpenEmbedding := hg.comp (u.isOpenEmbedding hus)
      contMDiff := hgs.comp hud.contMDiff
      injective_mfderiv := fun z => by
        rw [mfderiv_comp z (hgs.mdifferentiableAt (by simp))
          (hud.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
        refine (hgi (u z)).comp ?_
        have hmem : u z ∈ ball b δ := by
          have := u.map_source (x := z) (hus ▸ mem_univ z)
          rwa [hu, OpenPartialHomeomorph.univBall_target b hδ0] at this
        have hsd : DifferentiableAt ℝ u.symm (u z) :=
          ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
            (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
        have hid : (fderiv ℝ u.symm (u z)).comp (fderiv ℝ u z) =
            ContinuousLinearMap.id ℝ ℂ := by
          rw [← fderiv_comp z hsd (hud.differentiable (by simp) z),
            show u.symm ∘ u = id from funext fun w => u.left_inv (hus ▸ mem_univ w), fderiv_id]
        intro a c hac
        exact (DFunLike.congr_fun hid a).symm.trans
          ((congrArg (fderiv ℝ u.symm (u z)) hac).trans (DFunLike.congr_fun hid c))
      apply_zero := by rw [comp_apply, hu0, hbv]
      range_diff := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨z, rfl⟩, hzU⟩
          by_cases hz : u z = b
          · exact (congrArg g hz).trans hbv
          · exact absurd (hU _ (hub z) hz) hzU
        · rintro _ rfl
          exact ⟨⟨0, by rw [comp_apply, hu0, hbv]⟩, hvU⟩ }
  refine ⟨g ∘ u, he, ?_⟩
  -- the circles
  set ρ := δ / √2 with hρdef
  have hρ : 0 < ρ := div_pos hδ0 (by positivity)
  have hρb : ‖b‖ + ρ ≤ 1 := by
    have : ρ ≤ δ := div_le_self hδ0.le (Real.one_le_sqrt.2 one_le_two)
    linarith
  let c : ℝ → ℂ := fun s => (1 - Real.smoothTransition s) • b
  let R : ℝ → ℝ := fun s => Real.smoothTransition s + (1 - Real.smoothTransition s) * ρ
  have hmem : ∀ s t, ‖c s + R s • unitCircle t‖ ≤ 1 ∧ c s + R s • unitCircle t ≠ b :=
    fun s t => shrinkingCircle_mem hb1 (Skein.norm_unitCircle t)
      (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s) hρ hρb
  have hR : ∀ s, R s ≠ 0 := fun s => by
    rcases (Real.smoothTransition.nonneg s).eq_or_lt with h0 | h0
    · simp [R, ← h0, hρ.ne']
    · exact (add_pos_of_pos_of_nonneg h0
        (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) hρ.le)).ne'
  have hcurve : ∀ s, ∃ κ : SimpleClosedCurve (𝓡 2) U,
      ∀ t, (κ t : S.carrier) = g (c s + R s • unitCircle t) := fun s => by
    obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : SimpleClosedCurve (𝓡 2) S.carrier,
        ∀ t, κ₁ t = g (c s + R s • unitCircle t) :=
      ⟨(roundCircle (c s) (R s) (hR s)).map hgs hg.injective hgi, fun t => by
        simp [roundCircle, Complex.real_smul]⟩
    obtain ⟨κ, hκ⟩ := exists_curve_restrict U κ₁ fun t => by
      rw [hκ₁]; exact hU _ (hmem s t).1 (hmem s t).2
    exact ⟨κ, fun t => (hκ t).trans (hκ₁ t)⟩
  choose Φ hΦ using hcurve
  refine IsIsotopic.symm ⟨Φ, ?_, funext fun t => Subtype.ext ?_, ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff U _).1 ?_
    have hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    refine (hgs.comp (((contMDiff_const.sub hσ).smul contMDiff_const).add
      ((hσ.add ((contMDiff_const.sub hσ).mul contMDiff_const)).smul
        (unitCircle.contMDiff_toFun.comp contMDiff_snd)))).congr fun p => hΦ p.1 p.2
  · rw [hΦ, he.loop_apply, one_smul, comp_apply]
    congr 1
    simp only [c, R, hu, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_smul,
      zero_add, one_mul]
    rw [OpenPartialHomeomorph.univBall, dif_pos hδ0]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply,
      Skein.norm_unitCircle, hρdef, div_eq_mul_inv, one_add_one_eq_two, add_comm, mul_assoc]
  · refine Subtype.val_injective.image_injective ?_
    rw [← hγ₁r, ← hgc]
    ext x
    simp only [SimpleClosedCurve.range, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨unitCircle t, mem_sphere_zero_iff_norm.2 (Skein.norm_unitCircle t), by
        simp [hΦ, c, R]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := exists_unitCircle_eq (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨Φ 1 t, ⟨t, rfl⟩, by simp [hΦ, c, R]⟩

/-- **A peripheral loop** is isotopic to every round loop at its puncture. -/
theorem IsPeripheralAt.isIsotopic_loop (h : γ.IsPeripheralAt v) {e : ℂ → S.carrier}
    (he : IsPunctureChart (𝓡 2) U e v) {r : ℝ} (hr : 0 < r) :
    γ.IsIsotopic (he.loop hr) := by
  obtain ⟨e', he', h'⟩ := h.exists_loop_isIsotopic
  obtain ⟨r₀, hr₀, η, h1, h2⟩ := he.exists_loop_isIsotopic_loop finrank_euclideanSpace_fin he'
  exact h'.trans ((h1.trans h2).symm.trans (he.loop_isIsotopic hr₀ hr))

end Canon.SimpleClosedCurve

end

/-
Three disjoint small charts in the genus zero trisection of the four-sphere.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftShrink
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Canon.Lemmas.HandleCalculus.Trisection.SpherePoles
import Canon.Models.HandleCalculus.SphereTrisection
import Canon.Trisection.Proofs.Move.PlaneChart

/-!
# The start of the standard stabilising diagram

The genus zero trisection of the four-sphere is the sector blocks in the stereographic chart
`K`, and a negative chart at the missing point is free of three small disjoint charts of the
sector blocks.  So blocks put into these three give a trisection which can be summed with
another at this point.

## Main results

* `HandleCalculus.exists_startCharts`.
-/

open Set Function Metric Filter Topology Module
open Trisection.SphereTrisection HandleCalculus.SphereExample
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The translation along the core by a vector of the plane is a chart of the sector blocks. -/
theorem isTrisectionChart_translation (v : EuclideanSpace ℝ (Fin 2)) :
    IsTrisectionChart sectorBlock fun x : E4 => corePlane v + x := by
  refine ⟨(Homeomorph.addLeft (corePlane v)).isOpenEmbedding, fun x => ?_, fun c => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (contDiff_const.add contDiff_id).contMDiff y) ?_
    rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
    exact bijective_id
  · ext x
    show (splitPlane (corePlane v + x)).2 ∈ Trisection.sector c ↔
      (splitPlane x).2 ∈ Trisection.sector c
    rw [map_add, Prod.snd_add, splitPlane_corePlane, zero_add]

/-- Three disjoint positive charts of the sector blocks in the ball of radius one half. -/
theorem exists_three_subcharts :
    ∃ χ : Fin 3 → E4 → E4, (∀ b, IsTrisectionChart sectorBlock (χ b)) ∧
      (∀ b, (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
        (Manifold.Orientation.ofModel (𝓡 4) stdOrientation) (χ b)) ∧
      (∀ b b', b ≠ b' → Disjoint (range (χ b)) (range (χ b'))) ∧ ∀ b z, ‖χ b z‖ < 1 / 2 := by
  set p : Fin 3 → E4 := fun b =>
    corePlane ((((b : ℕ) : ℝ) / 5) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) with hp
  have hpn : ∀ b, ‖p b‖ ≤ 2 / 5 := fun b => by
    rw [hp, norm_corePlane, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have : ((b : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
    linarith
  have hpd : ∀ b b', b ≠ b' → 1 / 5 ≤ dist (p b) (p b') := fun b b' hne => by
    rw [dist_eq_norm, hp, ← map_sub, norm_corePlane, ← sub_smul, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    fin_cases b <;> fin_cases b' <;> first | exact absurd rfl hne | norm_num
  have hchart : ∀ b, ∃ χ, IsTrisectionChart sectorBlock χ ∧ range χ ⊆ ball (p b) (1 / 20) ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
        (Manifold.Orientation.ofModel (𝓡 4) stdOrientation) χ := fun b => by
    obtain ⟨χ₁, h₁, -, hr₁⟩ :=
      (isTrisectionChart_translation
        ((((b : ℕ) : ℝ) / 5) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).exists_subset
        (O := ball (p b) (1 / 20)) (by
          rw [add_zero]
          exact ball_mem_nhds _ (by norm_num))
    obtain ⟨χ₂, h₂, -, hr₂, ho⟩ := h₁.exists_positive
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation) stdOrientation
    exact ⟨χ₂, h₂, hr₂ ▸ hr₁, ho⟩
  choose χ h1 h2 h3 using hchart
  refine ⟨χ, h1, h3, fun b b' hne => (ball_disjoint_ball ?_).mono (h2 b) (h2 b'), fun b z => ?_⟩
  · linarith [hpd b b' hne]
  · have h4 := mem_ball_iff_norm.1 (h2 b (mem_range_self z))
    linarith [norm_le_norm_add_norm_sub' (χ b z) (p b), hpn b]

/-- The shrinking of four-space into the ball of radius two which fixes the unit ball. -/
theorem exists_ballShrink :
    ∃ Θ : E4 → E4, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Θ ∧ Injective Θ ∧ (∀ x, ‖Θ x‖ < 2) ∧
      (∀ x, ‖x‖ ≤ 1 → Θ x = x) ∧ ∀ c x, Θ x ∈ sectorBlock c ↔ x ∈ sectorBlock c := by
  refine ⟨fun x => softShrink 2 ((2 : ℝ)⁻¹ • x), fun x => IsLocalDiffeomorphAt.comp _ _
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E4)
      (Units.mk0 (2 : ℝ)⁻¹ (by norm_num))).toDiffeomorph.isLocalDiffeomorph x)
    (isLocalDiffeomorph_softShrink two_pos _), fun x y h =>
      smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (softShrink_injective two_pos h),
    fun x => norm_softShrink_lt two_pos _, fun x hx => ?_, fun c x => ?_⟩
  · have hsmall : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_ofNat]; linarith
    simp [softShrink, softFactor_eq 2 hsmall, smul_smul]
  · simp only [softShrink, smul_smul]
    exact smul_mem_sectorBlock_iff (mul_pos (softFactor_pos two_pos _) (by norm_num))

/-- The two poles give a chart of the genus zero trisection and the embedding of four-space onto
the complement of its centre. -/
theorem exists_poleCharts :
    ∃ ψ K : E4 → S4, IsTrisectionChart piece ψ ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K ∧
      Injective K ∧ range K = {ψ 0}ᶜ ∧ (∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z)) ∧
      (∀ c, K ⁻¹' piece c = sectorBlock c) ∧ ∀ z, ‖z‖ < 1 / 2 → K z ∉ range ψ := by
  obtain ⟨Θ, hΘd, hΘi, hΘn, hΘid, hΘb⟩ := exists_ballShrink
  have h1 : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  have hψd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (pole (-1) h1 ∘ Θ) := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (hΘd x) (isLocalDiffeomorph_pole _ _)
  have hψ0 : (pole (-1) h1 ∘ Θ) 0 = pole (-1) h1 0 :=
    congrArg (pole (-1) h1) (hΘid 0 (by simp))
  refine ⟨pole (-1) h1 ∘ Θ, pole 1 (one_pow 2),
    ⟨hψd.isLocalHomeomorph.isOpenEmbedding_of_injective ((injective_pole h1).comp hΘi), hψd,
      fun c => ?_⟩, isLocalDiffeomorph_pole _, injective_pole _, ?_, fun z hz => ?_,
    fun c => pole_preimage_piece _ c, fun z hz => ?_⟩
  · ext x
    exact (Set.ext_iff.1 (pole_preimage_piece h1 c) (Θ x)).trans (hΘb c x)
  · rw [hψ0, range_pole]
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
    rw [comp_apply, hΘid _ (by rw [norm_inv₄, div_le_one (zero_lt_one.trans hz)]; exact hz.le),
      pole_one_eq_inversion hz0]
  · rintro ⟨w, hw⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · have hr := mem_range_self (f := pole (-1) h1) (Θ w)
      rw [range_pole, show pole (-1) h1 (Θ w) = pole 1 (one_pow 2) 0 from hw] at hr
      simp only [neg_neg, mem_compl_iff, mem_singleton_iff, not_true_eq_false] at hr
    · rw [pole_one_eq_inversion hz0] at hw
      have h2 := hΘn w
      rw [injective_pole h1 (hw : pole (-1) h1 (Θ w) = _), norm_inv₄,
        div_lt_iff₀ (norm_pos_iff.2 hz0)] at h2
      linarith

/-- **The start.**  A negative chart `ψ` of the genus zero trisection with the embedding `K` of
four-space in which the trisection is the sector blocks, and three disjoint small charts off
`ψ`. -/
theorem exists_startCharts :
    ∃ (ψ K : E4 → S4) (χ : Fin 3 → E4 → E4),
      IsTrisectionChart piece ψ ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Reverses
        (Manifold.sphereOrientation 4) ψ ∧
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K ∧ Injective K ∧ range K = {ψ 0}ᶜ ∧
      (∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z)) ∧ (∀ c, K ⁻¹' piece c = sectorBlock c) ∧
      (∀ b, IsTrisectionChart sectorBlock (χ b)) ∧
      (∀ b, (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves
        (Manifold.Orientation.ofModel (𝓡 4) stdOrientation) (χ b)) ∧
      (∀ b b', b ≠ b' → Disjoint (range (χ b)) (range (χ b'))) ∧
      ∀ b, Disjoint (range (K ∘ χ b)) (range ψ) := by
  obtain ⟨χ, hχ, hχo, hχd, hχn⟩ := exists_three_subcharts
  obtain ⟨ψ, K, hψ, hK, hKi, hKr, hKψ, hKc, hfree⟩ := exists_poleCharts
  obtain ⟨oE, h⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hψ.2.1
    (-Manifold.sphereOrientation 4)
  rcases _root_.Orientation.eq_or_eq_neg stdOrientation oE (Fintype.card_fin _) with e | e
  · exact ⟨ψ, K, χ, hψ, e ▸ h, hK, hKi, hKr, hKψ, hKc, hχ, hχo, hχd,
      fun b => disjoint_left.2 fun x ⟨z, hz⟩ hx => hfree (χ b z) (hχn b z)
        (show (K ∘ χ b) z ∈ range ψ from hz.symm ▸ hx)⟩
  · refine ⟨ψ ∘ reflect, K ∘ reflect, χ, hψ.comp_reflect, e ▸ preserves_comp_reflect hψ.2.1 h,
      fun x => IsLocalDiffeomorphAt.comp _ _
        (reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hK _),
      hKi.comp reflect.injective, ?_, fun z hz => ?_, fun c => ?_, hχ, hχo, hχd,
      fun b => disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
        hfree (reflect (χ b z)) (by rw [LinearIsometryEquiv.norm_map]; exact hχn b z)
          ⟨reflect w, hw.trans hz.symm⟩⟩
    · rw [range_comp, reflect.surjective.range_eq, image_univ, hKr, comp_apply, map_zero]
    · rw [comp_apply, comp_apply, ← inv₄_reflect]
      exact hKψ _ (by rwa [LinearIsometryEquiv.norm_map])
    · rw [preimage_comp, hKc]
      ext x
      exact reflect_mem_sectorBlock_iff

end HandleCalculus

end

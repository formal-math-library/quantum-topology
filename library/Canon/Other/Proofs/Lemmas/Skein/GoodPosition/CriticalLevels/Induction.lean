import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Finger
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.SlideMove

/-!
# Induction on the critical times between two lines

The lowest critical time is made standard and pushed below the others. A slid line above it cuts off
a strip with this one critical time and one with fewer.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] [DecidableEq ι] {B : ι → LevelBand F}
  {V : Type*} {hb : Pairwise (Disjoint on fun e => (B e).range)} {v : StatedTangle F → V}
  {n m : ℕ} {e : ι} {σ : Fin m × Bool → ℤˣ}

/-- **Non-degenerate critical times**: the value is the same at two lines with only such critical
times between them, if it is without any and across a single standard one. -/
theorem lineValue_eq_of_isMorseOn (hP : IsStepInvariant B v)
    (hreg : ∀ (γ : Strands F n m) (hT : IsTangle γ) (y y' : ℝ), y < y' →
      IsAdmissible B (lineLevels e y) γ → IsAdmissible B (lineLevels e y') γ →
      (∀ z ∈ Icc y y', IsTransverseAt (B e) z γ) →
      lineValue hb v e y hT σ = lineValue hb v e y' hT σ)
    (hone : ∀ (γ : Strands F n m) (hT : IsTangle γ) (y y' : ℝ),
      IsAdmissible B (lineLevels e y) γ → IsAdmissible B (lineLevels e y') γ →
      ∀ (k₀ : Fin n ⊕ Fin m) (s₀ a κ : ℝ), a ≠ 0 → κ ≠ 0 → IsStandardAt (B e) γ k₀ s₀ a κ →
      critTimes (B e) y y' γ = {(k₀, s₀)} →
      lineValue hb v e y hT σ = lineValue hb v e y' hT σ)
    {γ : Strands F n m} (hT : IsTangle γ) {y y' : ℝ} (hyy : y < y')
    (hA : IsAdmissible B (lineLevels e y) γ) (hA' : IsAdmissible B (lineLevels e y') γ)
    (hM : IsMorseOn (B e) y y' γ) :
    lineValue hb v e y hT σ = lineValue hb v e y' hT σ := by
  obtain ⟨N, hN⟩ : ∃ N, (critTimes (B e) y y' γ).ncard = N := ⟨_, rfl⟩
  induction N generalizing γ y with
  | zero =>
    refine hreg γ hT y y' hyy hA hA' fun z hz => hT.isTransverseAt_of_critTimes hz fun w hw => ?_
    rw [(ncard_eq_zero (hT.finite_critTimes hM)).1 hN] at hw
    exact absurd hw (notMem_empty w)
  | succ N ih =>
    set C := critTimes (B e) y y' γ
    have hfin := hT.finite_critTimes hM
    obtain ⟨⟨k₀, s₀⟩, hz₀, hmin⟩ := exists_min_image C
      (fun z => strandLevel (B e) (γ z.1) z.2) hfin
      (nonempty_of_ncard_ne_zero (hN ▸ N.succ_ne_zero))
    -- standard
    obtain ⟨δ₁, a, κ, K₁, ha, hκ, hst₁, hlev₁⟩ :=
      exists_standard (hb := hb) (σ := σ) hP hT hA hA' hz₀ hM
    set c := strandLevel (B e) (γ k₀) s₀
    -- pushed below the others
    have hz₁ : (k₀, s₀) ∈ critTimes (B e) y y' δ₁ := K₁.crit.symm ▸ hz₀
    obtain ⟨ε₀, hε₀, hlift⟩ := exists_critical_lift (hb := hb) (σ := σ) hP K₁.isTangle K₁.lower_adm
      K₁.upper_adm hz₁ ha hκ hst₁
    obtain ⟨δ₂, K₂, hst₂, hl₂, ho₂⟩ := hlift (-ε₀) (by rw [abs_neg, abs_of_pos hε₀])
    rw [show strandLevel (B e) (δ₁ k₀) s₀ = c from hlev₁ _ hz₀] at hl₂
    have hC₂ : critTimes (B e) y y' δ₂ = C := K₂.crit.trans K₁.crit
    have hlow := strandLevel_mem_Ioo K₂.isTangle K₂.lower_adm K₂.upper_adm (hC₂.symm ▸ hz₀)
    rw [show strandLevel (B e) (δ₂ (k₀, s₀).1) (k₀, s₀).2 = c + -ε₀ from hl₂] at hlow
    have hother : ∀ z ∈ C, z ≠ (k₀, s₀) → c ≤ strandLevel (B e) (δ₂ z.1) z.2 := fun z hz hne => by
      rw [ho₂ z (K₁.crit.symm ▸ hz) hne, hlev₁ z hz]
      exact hmin z hz
    -- a slid line between
    obtain ⟨r, hr, hrt⟩ := exists_isTransverseAt K₂.isTangle (B e)
      (isOpen_Ioo (a := c + -ε₀) (b := min c y'))
      (nonempty_Ioo.2 (lt_min (by linarith) hlow.2))
    obtain ⟨hr₁, hr₂⟩ := hr
    obtain ⟨D, hband, hcen, hwid, hgood⟩ := exists_slab (U := (univ : Set ℝ)) isOpen_univ
      (G := fun c (q : ℝ × ℝ) => δ₂ c q.2) K₂.isTangle.contMDiffOn_family
      (fun _ _ => K₂.isTangle) (mem_univ (0 : ℝ)) hrt
      (ε := min (r - (c + -ε₀)) (min c y' - r) / 2)
      (half_pos (lt_min (sub_pos.2 hr₁) (sub_pos.2 hr₂)))
    have hg : D.IsGood δ₂ := hgood.self_of_nhds
    have hw := D.width_pos
    have hw₁ := hwid.trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    have hw₂ := hwid.trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
    have hry : y < r := hlow.1.trans hr₁
    have hry' : r < y' := hr₂.trans_le (min_le_right _ _)
    obtain ⟨K₃, hA₃⟩ := keepsLines_slidStrands (hb := hb) (σ := σ) hP K₂.isTangle K₂.lower_adm
      K₂.upper_adm hband hg (by rw [hcen]; linarith [hlow.1])
      (by rw [hcen]; linarith [min_le_right c y'])
    rw [hcen] at hA₃
    set δ₃ := slidStrands D δ₂
    have hC₃ : critTimes (B e) y y' δ₃ = C := K₃.crit.trans hC₂
    have hM₃ : IsMorseOn (B e) y y' δ₃ := K₃.morse (K₂.morse (K₁.morse hM))
    have hl₃ : ∀ z ∈ C, strandLevel (B e) (δ₃ z.1) z.2 = strandLevel (B e) (δ₂ z.1) z.2 :=
      fun z hz => hband ▸ (slidStrands_level hg
        (Icc_subset_times z.1 (Ico_subset_Icc_self hz.1))).2
    have hlow₃ : critTimes (B e) y r δ₃ = {(k₀, s₀)} := by
      rw [critTimes_sub le_rfl hry'.le, hC₃]
      ext z
      refine ⟨fun ⟨hz, hl⟩ => by_contra fun hne => ?_, ?_⟩
      · have hl' := hl.2
        rw [hl₃ z hz] at hl'
        linarith [hother z hz hne, min_le_left c y']
      · rintro rfl
        refine ⟨hz₀, ?_⟩
        rw [hl₃ _ hz₀, show strandLevel (B e) (δ₂ (k₀, s₀).1) (k₀, s₀).2 = c + -ε₀ from hl₂]
        exact ⟨hlow.1.le, hr₁.le⟩
    have hhigh₃ : critTimes (B e) r y' δ₃ = C \ {(k₀, s₀)} := by
      rw [critTimes_sub hry.le le_rfl, hC₃]
      ext z
      refine ⟨fun ⟨hz, hl⟩ => ⟨hz, fun he => ?_⟩, fun ⟨hz, hne⟩ => ⟨hz, ?_⟩⟩
      · obtain rfl : z = (k₀, s₀) := he
        have hl' := hl.1
        rw [hl₃ _ hz, show strandLevel (B e) (δ₂ (k₀, s₀).1) (k₀, s₀).2 = c + -ε₀ from hl₂] at hl'
        linarith
      · rw [hl₃ z hz]
        exact ⟨by linarith [hother z hz hne, min_le_left c y'],
          (strandLevel_mem_Ioo K₂.isTangle K₂.lower_adm K₂.upper_adm (hC₂.symm ▸ hz)).2.le⟩
    -- still standard
    have hs₀ := Icc_subset_times k₀ (Ico_subset_Icc_self hz₀.1)
    have hz₂ : (k₀, s₀) ∈ critTimes (B e) y y' δ₂ := hC₂.symm ▸ hz₀
    have hst₃ : IsStandardAt (B e) δ₃ k₀ s₀ a κ := by
      have hi := K₂.isTangle.mem_innerTimes hs₀
        ((B e).isInteriorPoint ((B e).strip_subset_range _ _ hz₂.2.1))
      have hn : (δ₂ k₀ s₀).proj.1 ∉ D.region := fun hm => by
        rw [Slab.region, hband, hcen] at hm
        have hl' : r - D.width ≤ c + -ε₀ := hl₂ ▸ ((B e).mem_strip.1 hm).2.1
        linarith
      have hev : windowCurve (B e) δ₃ k₀ s₀ =ᶠ[𝓝 0] windowCurve (B e) δ₂ k₀ s₀ :=
        (((continuous_const.add continuous_id).tendsto' 0 s₀ (add_zero s₀)).eventually
          (eventually_slidStrands_eq hg K₂.isTangle hi hn)).mono fun u hu => congrArg _ hu
      rw [IsStandardAt, hev.self_of_nhds]
      exact hev.trans hst₂
    calc lineValue hb v e y hT σ = lineValue hb v e y K₃.isTangle σ :=
          ((K₁.trans K₂).trans K₃).lower_value
      _ = lineValue hb v e r K₃.isTangle σ :=
          hone δ₃ _ y r K₃.lower_adm hA₃ k₀ s₀ a κ ha hκ hst₃ hlow₃
      _ = lineValue hb v e y' K₃.isTangle σ := by
          refine ih K₃.isTangle hry' hA₃ K₃.upper_adm (hM₃.mono hry.le le_rfl) ?_
          rw [hhigh₃, ncard_sdiff_singleton_of_mem hz₀, hN]
          omega
      _ = lineValue hb v e y' hT σ := (((K₁.trans K₂).trans K₃).upper_value).symm

end Canon.Skein

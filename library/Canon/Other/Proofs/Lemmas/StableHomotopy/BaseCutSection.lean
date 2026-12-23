import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomBaseConnectivity
import Canon.Other.Proofs.Lemmas.Topology.SectionPerturbation

/-!
# Loops in a collapsed product over which a field has a section

A loop of dimension less than `N + r` in `B` times the collapsed cube of dimension `N` is
homotopic to one lying over points of `B` with a chosen vector not killed by a given field of
linear maps of rank at least `r`.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy
open scoped Topology

namespace Canon

namespace CubeLoop

open LinkHomology

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

namespace IsBaseCollapse

variable {N m r : ℕ} {π : C(B × SphereWedge N Unit, X)} {x₀ : X} (hπ : IsBaseCollapse π x₀)
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
include hπ

/-- Every loop of dimension less than `N + r` is homotopic to one of data with a vector that the
field does not kill on the support. -/
theorem exists_homotopic_cut_section (hm : m < N + r) (f : Ω^ (Fin m) X x₀)
    (L : B → A →L[ℝ] A) (hL : Continuous L)
    (hr : ∀ b, ∃ (P : A →L[ℝ] Fin r → ℝ) (J : (Fin r → ℝ) →L[ℝ] A), IsUnit (P ∘L L b ∘L J)) :
    ∃ (d : BaseCut B m N) (v : C(Fin m → ℝ, A)), GenLoop.Homotopic f (d.loop hπ) ∧
      ∀ y ∈ d.support, L (d.base y) (v y) ≠ 0 := by
  obtain ⟨G, hG⟩ := hπ.exists_homotopic_cut f
  obtain ⟨d₀, -, hf⟩ := hG G fun y => by simp
  let d := d₀.scale one_le_two
  have hK : IsCompact d.support :=
    isCompact_Icc.of_isClosed_subset d.isClosed_support d.subset_cube
  have hfr : ∀ y ∈ frontier d.support, 1 ≤ ‖d.map y‖ := fun y hy => by
    have h := d₀.le_norm y hy
    have e : ‖d.map y‖ = 2 * ‖d₀.map y‖ := by simp [d, BaseCut.scale, norm_smul]
    linarith
  obtain ⟨Φ, v, hΦ, hne⟩ := SectionPerturbation.exists_isNonvanishingOn (L := L ∘ d.base) hm hK
    (hL.comp_continuousOn d.continuousOn_base) (fun y _ => hr (d.base y)) d.map
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hb : ∀ u : I, ∀ y ∈ frontier d.support,
      1 / 2 ≤ ‖(1 - (u : ℝ)) • d.map y + (u : ℝ) • Φ y‖ := fun u y hy => by
    have e : (1 - (u : ℝ)) • d.map y + (u : ℝ) • Φ y = d.map y + (u : ℝ) • (Φ y - d.map y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have h2 : ‖(u : ℝ) • (Φ y - d.map y)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg u.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.2.2).trans (hΦ y).le
    have h3 := norm_sub_norm_le (d.map y) (-((u : ℝ) • (Φ y - d.map y)))
    rw [norm_neg, sub_neg_eq_add] at h3
    rw [e]
    linarith [hfr y hy]
  let d₁ : BaseCut B m N := ⟨d.support, d.isClosed_support, d.subset_cube, d.base,
    d.continuousOn_base, Φ, fun y hy => by simpa using hb 1 y hy⟩
  have h₁ : GenLoop.Homotopic (d.loop hπ) (d₁.loop hπ) :=
    BaseCut.homotopic_of_family hπ d d₁ rfl (fun p => d.base p.2)
      (d.continuousOn_base.comp continuous_snd.continuousOn fun _ hp => hp.2)
      (fun p => (1 - (p.1 : ℝ)) • d.map p.2 + (p.1 : ℝ) • Φ p.2) (by fun_prop)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => by simp) (fun y _ => by simp [d₁]) hb
  -- the support shrinks to where the vector is small
  have hZ : IsCompact (d.support ∩ {y | L (d.base y) (v y) = 0}) :=
    hK.of_isClosed_subset (((hL.comp_continuousOn d.continuousOn_base).clm_apply
      v.continuous.continuousOn).preimage_isClosed_of_isClosed d.isClosed_support
        isClosed_singleton) inter_subset_left
  obtain ⟨c, hc, hle⟩ := hZ.exists_forall_le' Φ.continuous.norm.continuousOn (a := 0)
    fun y hy => norm_pos_iff.2 fun h0 => hne y hy.1 h0 hy.2
  let δ := min (c / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hc) (by norm_num)
  have hs : 1 ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [min_le_right (c / 2) (1 / 4 : ℝ)]
  let K' := d.support ∩ {y | ‖Φ y‖ ≤ δ}
  have hK' : IsClosed K' := d.isClosed_support.inter (isClosed_le Φ.continuous.norm continuous_const)
  have hbig : ∀ y, δ ≤ ‖Φ y‖ → 1 / 2 ≤ ‖((1 / (2 * δ)) • Φ) y‖ := fun y hy => by
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 : ℝ) / 2 = 1 / (2 * δ) * δ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  let d₂ : BaseCut B m N := ⟨K', hK', inter_subset_left.trans d.subset_cube, d.base,
    d.continuousOn_base.mono inter_subset_left, (1 / (2 * δ)) • Φ, fun y hy => hbig y (by
      rcases frontier_inter_subset _ _ hy with h | h
      · have h1 : (1 : ℝ) / 2 ≤ ‖Φ y‖ := by simpa using hb 1 y h.1
        linarith [min_le_right (c / 2) (1 / 4 : ℝ)]
      · exact (frontier_le_subset_eq Φ.continuous.norm continuous_const h.2).ge)⟩
  have h₂ : (d₁.scale hs).loop hπ = d₂.loop hπ := GenLoop.ext _ _ fun y => by
    by_cases hy : cubeCoe m y ∈ K'
    · rw [BaseCut.loop_apply, BaseCut.loop_apply,
        if_pos (show cubeCoe m y ∈ (d₁.scale hs).support from hy.1),
        if_pos (show cubeCoe m y ∈ d₂.support from hy)]
      rfl
    · rw [d₂.loop_eq_base hπ fun h => absurd h hy, (d₁.scale hs).loop_eq_base hπ fun h =>
        hbig _ (le_of_not_ge fun h' => hy ⟨h, h'⟩)]
  refine ⟨d₂, v, (hf.trans (d₀.homotopic_scale hπ one_le_two)).trans
    (h₁.trans (h₂ ▸ d₁.homotopic_scale hπ hs)), fun y hy h0 => ?_⟩
  have h1 := hle y ⟨hy.1, h0⟩
  have h2 : ‖Φ y‖ ≤ δ := hy.2
  linarith [min_le_left (c / 2) (1 / 4 : ℝ)]

end IsBaseCollapse

end CubeLoop

end Canon

end

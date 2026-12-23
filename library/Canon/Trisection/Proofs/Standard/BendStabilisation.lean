/-
Bends are stabilisations.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthStabilisation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bends are stabilisations

A side with a collar is the negative set of a function which, mixed in the ball of a bend with
the model function with a birth, still has the side as negative set and is regular on it. So a
bend is a stabilisation, with its two discs.

## Main results

* `HandleCalculus.Standard.isStabilisationSet_of_isBend`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.BirthModel

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [Nonempty F]
  {C : F × ℝ → M} {U V : Set M}

/-- A bend whose result has a collar is a stabilisation. -/
theorem isStabilisationSet_of_isBend (hb : Bridge.Stable.IsBend U V) (hC : IsSideCollar C V) :
    IsStabilisationSet U V := by
  classical
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := hb
  obtain ⟨k, hk, hkV, hkpos, hknear⟩ := hC.exists_height
  -- a smaller chart with room about the ball
  obtain ⟨δ, hδ, hδt⟩ :=
    (isCompact_closedBall (0 : Space) 128).exists_cthickening_subset_open ψ.open_target hball
  rw [cthickening_closedBall hδ.le (by norm_num)] at hδt
  set O := ψ.source ∩ ψ ⁻¹' ball 0 (δ / 2 + 128)
  set χ := ψ.restrOpen O (ψ.isOpen_inter_preimage isOpen_ball)
  have hχs : χ.source = O := inter_eq_right.2 inter_subset_left
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := χ.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas hψ).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono inter_subset_left)
  have hχball : closedBall 0 128 ⊆ χ.target := fun y hy => by
    refine ⟨hball hy, ψ.map_target (hball hy), ?_⟩
    rw [mem_preimage, ψ.right_inv (hball hy)]
    exact closedBall_subset_ball (by linarith) hy
  -- the cut-off
  set Kc := ψ.symm '' closedBall 0 (δ + 128)
  set Ko := ψ.symm '' ball 0 (δ + 128)
  have hKc : IsClosed Kc :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hδt)).isClosed
  have hKo : IsOpen Ko := ψ.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hδt)
  have hsubt : closedBall (0 : Space) (δ / 2 + 128) ⊆ ψ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hδt
  have hK : IsClosed (ψ.symm '' closedBall 0 (δ / 2 + 128)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hsubt)).isClosed
  obtain ⟨θ, hθ0, hθ1, hθI⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓡 3) (n := (⊤ : ℕ∞))
    hKo.isClosed_compl hK (disjoint_left.2 fun x hx ⟨y, hy, e⟩ =>
      hx ⟨y, closedBall_subset_ball (by linarith) hy, e⟩)
  have hKs : Kc ⊆ ψ.source := fun x ⟨y, hy, e⟩ => e ▸ ψ.map_target (hδt hy)
  set H : M → ℝ := fun x => if x ∈ ψ.source then height 1 (-1) 0 (ψ x) else 0 with hHdef
  set k' : M → ℝ := fun x => θ x * H x + (1 - θ x) * k x with hk'def
  have hθout : ∀ x ∉ ψ.source, θ x = 0 := fun x hx =>
    hθ0 fun ⟨y, hy, e⟩ => hx (hKs ⟨y, ball_subset_closedBall hy, e⟩)
  have hχin : ∀ x ∈ χ.source, θ x = 1 := fun x hx => by
    rw [hχs] at hx
    exact hθ1 ⟨ψ x, ball_subset_closedBall hx.2, ψ.left_inv hx.1⟩
  -- the signs
  have hsign : ∀ x ∈ ψ.source, H x < 0 → k x < 0 := fun x hx hH => by
    rw [hkV, (hin x hx).2]
    simpa [hHdef, hx] using hH
  have hsign' : ∀ x ∈ ψ.source, k x < 0 → H x < 0 := fun x hx hkx => by
    rw [hkV, (hin x hx).2] at hkx
    simpa [hHdef, hx] using hkx
  have hneg : ∀ x, k' x < 0 ↔ x ∈ V := fun x => by
    rw [← hkV]
    obtain ⟨h0, h1⟩ := hθI x
    by_cases hx : x ∈ ψ.source
    · constructor <;> intro h
      · simp only [hk'def] at h
        by_contra! hk0
        have hH : 0 ≤ H x := not_lt.1 fun hH => (hsign x hx hH).not_ge hk0
        nlinarith [mul_nonneg h0 hH, mul_nonneg (sub_nonneg.2 h1) hk0]
      · have hH := hsign' x hx h
        rcases h0.eq_or_lt with e | e
        · simp [hk'def, ← e, h]
        · simp only [hk'def]
          nlinarith [mul_neg_of_pos_of_neg e hH,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) h.le]
    · simp [hk'def, hθout x hx]
  -- smoothness
  have hHat : ∀ x ∈ ψ.source, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ H x := fun x hx =>
    (((contDiff_height 1 (-1) 0).contMDiff.contMDiffAt).comp x
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds
        hx))).congr_of_eventuallyEq
      ((ψ.open_source.eventually_mem hx).mono fun y hy => if_pos hy)
  have hθH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => θ x * H x := by
    refine contMDiff_of_tsupport fun x hx => ?_
    by_cases hxs : x ∈ ψ.source
    · exact θ.contMDiff.contMDiffAt.mul (hHat x hxs)
    · refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
      filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hxs (hKs h)] with y hy
      rw [hθ0 fun ⟨z, hz, e⟩ => hy ⟨z, ball_subset_closedBall hz, e⟩]
      exact zero_mul _
  have hk's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' :=
    hθH.add ((contMDiff_const.sub θ.contMDiff).mul hk)
  -- the zero set is regular
  have hreg : ∀ x, k' x = 0 → ¬IsCriticalPoint (𝓡 3) k' x := by
    rintro x hx ⟨-, hd⟩
    have hdir : ∀ c : ℝ → M, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 → c 0 = x →
        HasDerivAt (k' ∘ c) 0 0 := fun c hc h0 => by
      subst h0
      have h := (hk's.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hc.hasMFDerivAt
      rw [hd, ContinuousLinearMap.zero_comp] at h
      have h' : HasFDerivAt (k' ∘ c) (0 : ℝ →L[ℝ] ℝ) 0 := hasMFDerivAt_iff_hasFDerivAt.1 h
      simpa using h'.hasDerivAt
    obtain ⟨h0, h1⟩ := hθI x
    have hV : x ∉ V := fun h => ((hneg x).2 h).ne hx
    have hk0 : 0 ≤ k x := not_lt.1 fun h => hV ((hkV x).1 h)
    rcases h1.lt_or_eq with hlt | heq
    · -- the time of the collar increases
      have hkx : k x = 0 := by
        by_cases hxs : x ∈ ψ.source
        · have hH : 0 ≤ H x := not_lt.1 fun h => (hsign x hxs h).not_ge hk0
          refine le_antisymm (not_lt.1 fun hpos => ?_) hk0
          simp only [hk'def] at hx
          nlinarith [mul_nonneg h0 hH, mul_pos (sub_pos.2 hlt) hpos]
        · simpa [hk'def, hθout x hxs] using hx
      obtain ⟨⟨p, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩ : x ∈ C '' (univ ×ˢ {0}) := by
        rw [← hC.frontier_eq, hC.isOpen.frontier_eq]
        exact ⟨by_contra fun h => ((hkpos x).2 h).ne' hkx, hV⟩
      have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => C (p, t) :=
        hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      have hg := hasDerivAt_iff_tendsto_slope.1 (hdir _ (hline.mdifferentiableAt (by simp)) rfl)
      have hlow : Tendsto (fun t : ℝ => 1 - θ (C (p, t))) (𝓝[>] 0) (𝓝 (1 - θ (C (p, 0)))) :=
        ((continuous_const.sub (θ.contMDiff.continuous.comp hline.continuous)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine absurd (le_of_tendsto_of_tendsto hlow
        (hg.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')) ?_)
        (not_le.2 (sub_pos.2 hlt))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
        with t (ht : 0 < t) (ht' : t < 1 / 2)
      have hkt : k (C (p, t)) = t := hknear p t (by rw [abs_of_pos ht]; exact ht'.le)
      obtain ⟨ht0, ht1⟩ := hθI (C (p, t))
      rw [slope_def_field, comp_apply, comp_apply, hx, sub_zero, sub_zero, le_div_iff₀ ht]
      show _ ≤ θ (C (p, t)) * H (C (p, t)) + _
      rw [hkt]
      refine le_add_of_nonneg_left ?_
      by_cases hs : C (p, t) ∈ ψ.source
      · refine mul_nonneg ht0 (not_lt.1 fun h => ?_)
        linarith [hsign _ hs h]
      · rw [hθout _ hs, zero_mul]
    · -- the model increases along its field
      have hxs : x ∈ ψ.source := by_contra fun h => by simp [hθout x h] at heq
      set y := ψ x
      have hHx : height 1 (-1) 0 y = 0 := by
        simp only [hk'def, heq, one_mul, sub_self, zero_mul, add_zero] at hx
        simpa [hHdef, hxs] using hx
      have haxis : ∀ u : ℝ, u ^ 2 = 1 → y ≠ axisPoint u := fun u hu e => by
        have hn : ‖axisPoint u‖ ^ 2 ≤ 1024 := by
          simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu]
        rw [e, height, coeff, cutoff_eq_one hn] at hHx
        rcases sq_eq_one_iff.1 hu with rfl | rfl <;> simp [axisPoint] at hHx <;> norm_num at hHx
      have hpos := fderiv_height_field_pos (s := (1 : ℝ)) (s' := -1) (by norm_num) (by norm_num)
        (left_mem_Icc.2 zero_le_one) (haxis 1 (by norm_num)) (haxis (-1) (by norm_num))
      set v := field 1 (-1) y
      set l : ℝ → Space := fun t => y + t • v
      have hl : HasDerivAt l v 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).congr_deriv (one_smul _ _)
      have hl0 : l 0 = y := by simp [l]
      have hyt : y ∈ ψ.target := ψ.map_source hxs
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (ψ.symm ∘ l) 0 :=
        ((contMDiffAt_symm_of_mem_maximalAtlas hψ (hl0 ▸ hyt)).mdifferentiableAt (by simp)).comp 0
          hl.differentiableAt.mdifferentiableAt
      have hc0 : (ψ.symm ∘ l) 0 = x := by simp [hl0, y, ψ.left_inv hxs]
      have hdiff : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
          DifferentiableAt ℝ (f ∘ ψ.symm ∘ l) 0 := fun f hf =>
        ((hf.mdifferentiableAt (by simp)).comp 0 hc).differentiableAt
      have hHd : HasDerivAt (H ∘ ψ.symm ∘ l) (fderiv ℝ (height 1 (-1) 0) y v) 0 := by
        refine ((((contDiff_height 1 (-1) 0).differentiable (by simp)
          y).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl hl0.symm).congr_of_eventuallyEq ?_
        filter_upwards [(hl.continuousAt.preimage_mem_nhds
          (ψ.open_target.mem_nhds (hl0.symm ▸ hyt)))] with t ht
        simp [hHdef, ψ.map_target ht, ψ.right_inv ht]
      have hθd : HasDerivAt (θ ∘ ψ.symm ∘ l) 0 0 := by
        have h := (hdiff θ θ.contMDiff).hasDerivAt
        rwa [IsLocalMax.deriv_eq_zero (f := θ ∘ ψ.symm ∘ l) (Eventually.of_forall fun t => by
          show θ _ ≤ θ ((ψ.symm ∘ l) 0)
          rw [hc0, heq]
          exact (hθI _).2)] at h
      have hg := (hθd.mul hHd).add (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hθd).mul
        (hdiff k hk).hasDerivAt)
      have he : (θ ∘ ψ.symm ∘ l) 0 = 1 := by
        show θ ((ψ.symm ∘ l) 0) = 1
        rw [hc0, heq]
      simp only [Pi.sub_apply, he, zero_mul, zero_add, sub_self, add_zero, one_mul] at hg
      exact hpos.ne' (hg.unique (hdir _ hc hc0))
  -- the birth
  set G : M → ℝ := fun x => if x ∈ χ.source then flat 1 (-1) (χ x) else k' x with hGdef
  set G' : M → ℝ := fun x => if x ∈ χ.source then height 1 (-1) 0 (χ x) else k' x with hG'def
  have hbirth : IsBirth G G' 1 (-1) 1 0 χ :=
    { sq := by norm_num
      sq' := by norm_num
      scale_pos := one_pos
      mem_atlas := hχ
      closedBall_subset := hχball
      eq_flat := fun x hx => by simp [hGdef, hx]
      eq_height := fun x hx => by simp [hG'def, hx]
      eq_outside := fun x hx => by simp [hGdef, hG'def, hx] }
  have hk'G : ∀ x, k' x = G' x := fun x => by
    by_cases hx : x ∈ χ.source
    · have hxs : x ∈ ψ.source := (hχs.le hx).1
      simp [hk'def, hG'def, hHdef, hχin x hx, hx, hxs]
      rfl
    · simp [hG'def, hx]
  have h := hbirth.isStabilisationSet (by norm_num) (h := G) (fun x _ => (sub_zero _).symm) hk's
    (fun x => by rw [hk'G]; ring) hreg
  convert h using 1
  · ext x
    show x ∈ U ↔ G x < 0
    by_cases hx : x ∈ χ.source
    · rw [(hin x (hχs.le hx).1).1]
      simp [hGdef, hx]
      rfl
    · simp only [hGdef, if_neg hx, hneg]
      refine (Bridge.Stable.mem_iff_of_notMem_core hin hout fun hxs => ?_).symm
      have : δ / 2 + 128 ≤ ‖ψ x‖ := not_lt.1 fun hlt =>
        hx (hχs ▸ ⟨hxs, mem_ball_zero_iff.2 hlt⟩)
      linarith
  · ext x
    exact (hneg x).symm

end HandleCalculus.Standard

end

import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.DiscPush
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Pushing a crosscut of a disc across it

A crosscut of a disc, together with an arc of the frontier between its ends, encloses a half of
the disc. A closed set that reaches the rest of the frontier without meeting the crosscut or the
arc misses this half and a neighbourhood of it. So the crosscut can be pushed near the arc by a
motion with compact support that avoids the set.

## Main results

* `Canon.Skein.exists_push_crosscut`
-/

noncomputable section

open Set Metric Function Complex Filter Topology
open scoped ContDiff ComplexConjugate

namespace Canon.Skein

/-- A self-homeomorphism of the closed disc fixing the circle, extended by the identity. -/
lemma exists_homeomorph_eqOn_closedBall {G : ℂ → ℂ} (hc : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (closedBall 0 1)) (him : G '' closedBall 0 1 = closedBall 0 1)
    (hfix : ∀ z, ‖z‖ = 1 → G z = z) : ∃ H : ℂ ≃ₜ ℂ, EqOn H G (closedBall 0 1) := by
  classical
  have hfr : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  set f : ℂ → ℂ := (closedBall (0 : ℂ) 1).piecewise G id
  set f' : ℂ → ℂ := (closedBall (0 : ℂ) 1).piecewise (invFunOn G (closedBall 0 1)) id
  have hG' : ∀ z, ‖z‖ = 1 → invFunOn G (closedBall 0 1) z = z := fun z hz => by
    have h := hi.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz.le)
    rwa [hfix z hz] at h
  have hm : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz => him ▸ mem_image_of_mem G hz
  have hm' : ∀ z ∈ closedBall (0 : ℂ) 1, invFunOn G (closedBall 0 1) z ∈ closedBall 0 1 ∧
      G (invFunOn G (closedBall 0 1) z) = z := fun z hz =>
    ⟨invFunOn_mem (him.symm ▸ hz : z ∈ G '' _), invFunOn_eq (him.symm ▸ hz : z ∈ G '' _)⟩
  have hf : Continuous f := continuous_piecewise
    (fun z hz => hfix z (mem_sphere_zero_iff_norm.1 (hfr ▸ hz)))
    (by rwa [isClosed_closedBall.closure_eq]) continuous_id.continuousOn
  have hf' : Continuous f' := continuous_piecewise
    (fun z hz => hG' z (mem_sphere_zero_iff_norm.1 (hfr ▸ hz)))
    (by
      have h := continuousOn_invFunOn_of_isCompact (isCompact_closedBall (0 : ℂ) 1) hc hi
      rw [him] at h
      rwa [isClosed_closedBall.closure_eq])
    continuous_id.continuousOn
  refine ⟨⟨⟨f, f', fun z => ?_, fun z => ?_⟩, hf, hf'⟩, fun z hz => ?_⟩
  · by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · simp [f, f', hz, hm hz, hi.leftInvOn_invFunOn hz]
    · simp [f, f', hz]
  · by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · simp [f, f', hz, (hm' z hz).1, (hm' z hz).2]
    · simp [f, f', hz]
  · exact piecewise_eq_of_mem _ _ _ hz

/-- A connected set of the circle that contains the ends of a chord and stays connected without
them is one of the two arcs that the chord cuts off. -/
lemma eq_sphere_inter_of_isConnected {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    {A : Set ℂ} (hA : A ⊆ sphere 0 1) (hAc : IsPreconnected A) (huA : u ∈ A) (hvA : v ∈ A)
    (hpos : ∀ z ∈ A, 0 ≤ sideLine u v z) : A = sphere 0 1 ∩ {z | 0 ≤ sideLine u v z} := by
  refine subset_antisymm (fun z hz => ⟨hA hz, hpos z hz⟩) fun w ⟨hw1, hw0⟩ => ?_
  by_contra hwA
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw1
  have hsw : sideLine u v w ≠ 0 := fun h => by
    have hseg := (mem_segment_of_sideLine_eq_zero hu hv huv h hw.le).2
    rw [segment_eq_image] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hwA (by simpa using huA)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hwA (by simpa using hvA)
    exact (norm_combo_lt_one hu hv huv ⟨h0, h1⟩).ne hw
  set m : ℂ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm : ‖m‖ < 1 := by
    have := norm_combo_lt_one hu hv huv (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  have hmw : m ≠ w := fun h => hm.ne (h ▸ hw)
  have hsum : sideLine m w u + sideLine m w v = 0 := by
    have h := sideLine_combo (a := (1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) m w u v
    rw [show sideLine m w ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = 0 by simp [sideLine, m]] at h
    linarith
  -- the line through `m` and `w` meets the arc at `w` alone
  have hz0 : ∀ z ∈ A, sideLine m w z ≠ 0 := fun z hz h => by
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hA hz)
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (1 - t) • m + t • w = z :=
      ⟨_, (eq_combo_of_sideLine_eq_zero hmw h).symm⟩
    have hmem : sideLine u v m = 0 := by
      exact sideLine_eq_zero_of_mem_segment
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hs := hpos _ hz
    rw [sideLine_combo (by ring), hmem, mul_zero, zero_add] at hs
    have ht : 0 ≤ t := nonneg_of_mul_nonneg_left hs (hw0.lt_of_ne' hsw)
    rcases lt_trichotomy t 1 with h1 | rfl | h1
    · refine absurd hzn (ne_of_lt ?_)
      calc ‖(1 - t) • m + t • w‖ ≤ (1 - t) * ‖m‖ + t * ‖w‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
              abs_of_pos (sub_pos.2 h1)]
        _ < 1 := by rw [hw]; nlinarith
    · exact hwA (by simpa using hz)
    · refine absurd hzn (ne_of_gt ?_)
      have e : t • w = ((1 - t) • m + t • w) + (t - 1) • m := by module
      have := norm_add_le ((1 - t) • m + t • w) ((t - 1) • m)
      rw [← e, norm_smul, norm_smul, hw, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
        abs_of_pos (sub_pos.2 h1)] at this
      nlinarith
  rcases lt_trichotomy (sideLine m w u) 0 with h | h | h
  · obtain ⟨z, hz, hz'⟩ := hAc.intermediate_value huA hvA (continuous_sideLine m w).continuousOn
      (show (0 : ℝ) ∈ Icc (sideLine m w u) (sideLine m w v) from ⟨h.le, by linarith⟩)
    exact hz0 z hz hz'
  · exact hz0 u huA h
  · obtain ⟨z, hz, hz'⟩ := hAc.intermediate_value hvA huA (continuous_sideLine m w).continuousOn
      (show (0 : ℝ) ∈ Icc (sideLine m w v) (sideLine m w u) from ⟨by linarith, h.le⟩)
    exact hz0 z hz hz'

/-- In the unit disc, a compact set that reaches the circle off an arc without meeting the arc or
the chord between its ends lies strictly on one side of the chord and the arc on the other. -/
lemma exists_sideLine_lt {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) {A X : Set ℂ}
    (hA : A ⊆ sphere 0 1) (hAc : IsPreconnected A) (huA : u ∈ A) (hvA : v ∈ A)
    (hpos : ∀ z ∈ A, 0 ≤ sideLine u v z) (hX : IsCompact X) (hXb : X ⊆ closedBall 0 1)
    (hXA : Disjoint X A)
    (hXs : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • u + t • v ∉ X)
    (hreach : ∀ x ∈ X, ‖x‖ < 1 →
      ∃ C ⊆ X, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, ‖y‖ = 1) :
    ∃ ε > 0, ∀ x ∈ X, sideLine u v x < -ε := by
  have hAeq := eq_sphere_inter_of_isConnected hu hv huv hA hAc huA hvA hpos
  have hne : ∀ x ∈ X, sideLine u v x ≠ 0 := fun x hx h => by
    have hseg := (mem_segment_of_sideLine_eq_zero hu hv huv h
      (mem_closedBall_zero_iff.1 (hXb hx))).2
    rw [segment_eq_image] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    rcases ht.1.eq_or_lt with rfl | h0
    · exact disjoint_left.1 hXA hx (by simpa using huA)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact disjoint_left.1 hXA hx (by simpa using hvA)
    exact hXs t ⟨h0, h1⟩ hx
  have hneg : ∀ x ∈ X, sideLine u v x < 0 := fun x hx => by
    by_contra! hxp
    have key : ∀ y ∈ X, ‖y‖ = 1 → sideLine u v y < 0 := fun y hy hy1 => not_le.1 fun h =>
      disjoint_left.1 hXA hy (hAeq ▸ ⟨mem_sphere_zero_iff_norm.2 hy1, h⟩)
    rcases (mem_closedBall_zero_iff.1 (hXb hx)).lt_or_eq with h1 | h1
    swap
    · exact (key x hx h1).not_ge hxp
    obtain ⟨C, hCX, hC, hxC, y, hyC, hy1⟩ := hreach x hx h1
    obtain ⟨z, hz, hz'⟩ := hC.intermediate_value hyC hxC (continuous_sideLine u v).continuousOn
      (show (0 : ℝ) ∈ Icc (sideLine u v y) (sideLine u v x) from
        ⟨(key y (hCX hyC) hy1).le, hxp⟩)
    exact hne z (hCX hz) hz'
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hX.exists_isMaxOn hXne (continuous_sideLine u v).continuousOn
  refine ⟨-sideLine u v x₀ / 2, by linarith [hneg x₀ hx₀], fun x hx => ?_⟩
  have h : sideLine u v x ≤ sideLine u v x₀ := hmax hx
  linarith [hneg x₀ hx₀]

/-- A crosscut of the image of the closed disc under a homeomorphism of the plane, with an arc `A`
of the frontier between its ends and a closed set that reaches the frontier without meeting the
crosscut or the arc: a smooth plane in the open image, away from the set, contains the inner
points of the crosscut, and a motion of compact support in it carries them into a given
neighbourhood of the arc. -/
theorem exists_push_crosscut (Hd : ℂ ≃ₜ ℂ) {γ : ℝ → ℂ} (hγc : ContinuousOn γ (Icc 0 1))
    (hγi : InjOn γ (Icc 0 1)) (hγ0 : γ 0 ∈ Hd '' sphere 0 1) (hγ1 : γ 1 ∈ Hd '' sphere 0 1)
    (hγm : MapsTo γ (Ioo 0 1) (Hd '' ball 0 1)) {A : Set ℂ} (hA : A ⊆ Hd '' sphere 0 1)
    (hAc : IsClosed A) (hAconn : IsConnected A) (h0A : γ 0 ∈ A) (h1A : γ 1 ∈ A)
    (hAconn' : IsPreconnected (A \ {γ 0, γ 1})) {X : Set ℂ} (hX : IsClosed X)
    (hXb : X ⊆ Hd '' closedBall 0 1) (hXA : Disjoint X A) (hXγ : Disjoint X (γ '' Ioo 0 1))
    (hreach : ∀ x ∈ X, x ∈ Hd '' ball 0 1 →
      ∃ C ⊆ X, IsPreconnected C ∧ x ∈ C ∧ ∃ y ∈ C, y ∈ Hd '' sphere 0 1)
    {N : Set ℂ} (hN : IsOpen N) (hAN : A ⊆ N) :
    ∃ (ψ : ℝ × ℝ → ℂ) (g : ℝ → ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)),
      IsOpenEmbedding ψ ∧ ContDiff ℝ ∞ ψ ∧ (∀ p, Bijective (fderiv ℝ ψ p)) ∧
      range ψ ⊆ Hd '' ball 0 1 ∧ Disjoint (range ψ) X ∧ γ '' Ioo 0 1 ⊆ range ψ ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => g z.1 z.2) ∧
      (∀ s, Bijective (g s)) ∧ (∀ s p, Bijective (fderiv ℝ (g s) p)) ∧ IsCompact C ∧
      (∀ s, ∀ p ∉ C, g s p = p) ∧ g 0 = id ∧
      ∀ p, ψ p ∈ γ '' Icc 0 1 → ψ (g 1 p) ∈ N := by
  have hmem : ∀ {s : Set ℂ} {x : ℂ}, x ∈ Hd '' s ↔ Hd.symm x ∈ s := fun {s x} => by
    rw [Hd.image_eq_preimage_symm]
    rfl
  -- straighten the crosscut
  set e : ℝ → ℂ := fun t => Hd.symm (γ t)
  have he : IsCrosscut e :=
    ⟨Hd.symm.continuous.comp_continuousOn hγc, Hd.symm.injective.comp_injOn hγi,
      mem_sphere_zero_iff_norm.1 (hmem.1 hγ0), mem_sphere_zero_iff_norm.1 (hmem.1 hγ1),
      fun t ht => mem_ball_zero_iff.1 (hmem.1 (hγm ht))⟩
  obtain ⟨G₀, hGc, hGi, hGim, hGfix, hGline⟩ := he.exists_straighten
  obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_closedBall hGc hGi hGim hGfix
  set T : ℂ ≃ₜ ℂ := G.trans Hd
  set u := e 0
  set v := e 1
  have hu : ‖u‖ = 1 := he.norm_zero
  have hv : ‖v‖ = 1 := he.norm_one
  have huv : u ≠ v := he.ne
  have hGs : ∀ z, ‖z‖ = 1 → G z = z := fun z hz =>
    (hG (mem_closedBall_zero_iff.2 hz.le)).trans (hGfix z hz)
  have hGcb : G '' closedBall 0 1 = closedBall 0 1 := hG.image_eq.trans hGim
  have hGb : G '' ball 0 1 = ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero, G.image_interior, hGcb]
  have hGsp : G '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, G.image_frontier, hGcb]
  have hTcb : T '' closedBall 0 1 = Hd '' closedBall 0 1 := by
    rw [show (T : ℂ → ℂ) = Hd ∘ G from rfl, image_comp, hGcb]
  have hTb : T '' ball 0 1 = Hd '' ball 0 1 := by
    rw [show (T : ℂ → ℂ) = Hd ∘ G from rfl, image_comp, hGb]
  have hTsp : T '' sphere 0 1 = Hd '' sphere 0 1 := by
    rw [show (T : ℂ → ℂ) = Hd ∘ G from rfl, image_comp, hGsp]
  have hTu : T u = γ 0 := by simp [T, hGs u hu, u, e]
  have hTv : T v = γ 1 := by simp [T, hGs v hv, v, e]
  have hTline : ∀ t ∈ Icc (0 : ℝ) 1, T ((1 - t) • u + t • v) = γ t := fun t ht => by
    have hin : (1 - t) • u + t • v ∈ closedBall (0 : ℂ) 1 :=
      (convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 hu.le)
        (mem_closedBall_zero_iff.2 hv.le) (by linarith [ht.2]) ht.1 (by ring)
    show Hd (G _) = γ t
    rw [hG hin, hGline t ht]
    exact Hd.apply_symm_apply _
  -- the arc and the set in the straightened disc
  set A' := T ⁻¹' A
  set X' := T ⁻¹' X
  have hA' : A' ⊆ sphere 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hTsp.symm.subset (hA hz)
    exact T.injective e ▸ hw
  have hX' : X' ⊆ closedBall 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hTcb.symm.subset (hXb hz)
    exact T.injective e ▸ hw
  have hX'c : IsCompact X' :=
    (isCompact_closedBall _ _).of_isClosed_subset (hX.preimage T.continuous) hX'
  have hpre : ∀ {s : Set ℂ}, IsPreconnected s → IsPreconnected (T ⁻¹' s) := fun {s} hs => by
    rw [← T.image_symm]
    exact hs.image _ T.symm.continuous.continuousOn
  have hA'c : IsPreconnected A' := hpre hAconn.isPreconnected
  have huA' : u ∈ A' := by show T u ∈ A; rwa [hTu]
  have hvA' : v ∈ A' := by show T v ∈ A; rwa [hTv]
  have hzero : ∀ z ∈ A', sideLine u v z = 0 → T z = γ 0 ∨ T z = γ 1 := fun z hz h => by
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hA' hz)
    have hseg := (mem_segment_of_sideLine_eq_zero hu hv huv h hz1.le).2
    rw [segment_eq_image] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl (by simp [hTu])
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inr (by simp [hTv])
    exact absurd hz1 (norm_combo_lt_one hu hv huv ⟨h0, h1⟩).ne
  -- name the sides so that the arc is on the positive one
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ A', 0 ≤ σ * sideLine u v z := by
    by_contra! h
    obtain ⟨z₁, hz₁, hn₁⟩ := h 1 (.inl rfl)
    obtain ⟨z₂, hz₂, hn₂⟩ := h (-1) (.inr rfl)
    have hin : ∀ z ∈ A', sideLine u v z ≠ 0 → T z ∈ A \ {γ 0, γ 1} := fun z hz hn => by
      refine ⟨hz, fun hm => hn ?_⟩
      rcases hm with hm | hm
      · rw [← hTu] at hm
        rw [T.injective hm]
        simp [sideLine]
      · rw [mem_singleton_iff, ← hTv] at hm
        rw [T.injective hm]
        exact sideLine_eq_zero_of_mem_segment (right_mem_segment ℝ u v)
    obtain ⟨z, hz, hz0⟩ := (hpre hAconn').intermediate_value (a := z₁) (b := z₂)
      (hin z₁ hz₁ fun e => by simp [e] at hn₁) (hin z₂ hz₂ fun e => by simp [e] at hn₂)
      (continuous_sideLine u v).continuousOn
      (show (0 : ℝ) ∈ Icc (sideLine u v z₁) (sideLine u v z₂) from
        ⟨by linarith, by linarith⟩)
    exact hz.2 (hzero z hz.1 hz0)
  obtain ⟨u', v', hu', hv', huv', hnn, hu'A, hv'A, hline'⟩ :
      ∃ u' v' : ℂ, ‖u'‖ = 1 ∧ ‖v'‖ = 1 ∧ u' ≠ v' ∧ (∀ z ∈ A', 0 ≤ sideLine u' v' z) ∧
        u' ∈ A' ∧ v' ∈ A' ∧ segment ℝ u' v' = segment ℝ u v := by
    rcases hσ.1 with rfl | rfl
    · exact ⟨u, v, hu, hv, huv, fun z hz => by simpa using hσ.2 z hz, huA', hvA', rfl⟩
    · exact ⟨v, u, hv, hu, huv.symm, fun z hz => by simpa [sideLine_swap u v] using hσ.2 z hz,
        hvA', huA', segment_symm ℝ v u⟩
  have hseg_im : T '' segment ℝ u' v' = γ '' Icc 0 1 := by
    rw [hline', segment_eq_image, image_image]
    exact image_congr fun t ht => hTline t ht
  obtain ⟨ε, hε, hXε⟩ := exists_sideLine_lt hu' hv' huv' hA' hA'c hu'A hv'A hnn hX'c hX'
    (hXA.preimage T) (fun t ht hm => by
      have hmem : T ((1 - t) • u' + t • v') ∈ γ '' Icc 0 1 := hseg_im ▸
        mem_image_of_mem T ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, rfl⟩
      obtain ⟨s, hs, hs'⟩ := hmem
      rcases hs.1.eq_or_lt with rfl | h0
      · exact disjoint_left.1 hXA hm (hs' ▸ h0A)
      rcases hs.2.eq_or_lt with rfl | h1
      · exact disjoint_left.1 hXA hm (hs' ▸ h1A)
      exact disjoint_left.1 hXγ hm (hs' ▸ mem_image_of_mem γ ⟨h0, h1⟩))
    fun x hx hx1 => by
      obtain ⟨C, hCX, hC, hxC, y, hyC, hy⟩ := hreach (T x) hx
        (hTb ▸ mem_image_of_mem T (mem_ball_zero_iff.2 hx1))
      obtain ⟨y', hy', rfl⟩ := hTsp.symm.subset hy
      exact ⟨T ⁻¹' C, preimage_mono hCX, hpre hC, hxC, y', hyC, mem_sphere_zero_iff_norm.1 hy'⟩
  -- the enlarged half disc
  set D : Set ℂ := closedBall 0 1 ∩ {z | -ε ≤ sideLine u' v' z}
  have hDc : IsCompact D :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_sideLine _ _))
  have hDconv : Convex ℝ D := (convex_closedBall _ _).inter fun x hx y hy a b ha hb hab => by
    show -ε ≤ sideLine u' v' (a • x + b • y)
    rw [sideLine_combo hab]
    calc -ε = a * -ε + b * -ε := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hDint : ball (0 : ℂ) 1 ∩ {z | -ε < sideLine u' v' z} ⊆ interior D :=
    interior_maximal (inter_subset_inter ball_subset_closedBall fun z (hz : -ε < _) => hz.le)
      (isOpen_ball.inter (isOpen_lt continuous_const (continuous_sideLine _ _)))
  have hchord : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • u' + t • v' ∈ interior D := fun t ht => hDint
    ⟨mem_ball_zero_iff.2 (norm_combo_lt_one hu' hv' huv' ht), by
      show -ε < _
      rw [sideLine_eq_zero_of_mem_segment ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, rfl⟩]
      linarith⟩
  obtain ⟨Ψ, hΨb, -, hΨs⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hDconv
    ⟨_, hchord (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    ((NormedSpace.isVonNBounded_iff ℝ).2 hDc.isBounded)
  rw [interior_closedBall _ one_ne_zero] at hΨb
  rw [frontier_closedBall _ one_ne_zero] at hΨs
  set Φ := Ψ.trans T
  have hDball : interior D ⊆ ball (0 : ℂ) 1 :=
    (interior_mono inter_subset_left).trans (interior_closedBall (0 : ℂ) one_ne_zero).subset
  have hAfr : A' ⊆ Ψ '' sphere 0 1 := fun z hz => by
    rw [hΨs]
    refine ⟨subset_closure ⟨sphere_subset_closedBall (hA' hz), ?_⟩, fun hi => ?_⟩
    · exact le_trans (by linarith) (hnn z hz)
    · exact (mem_ball_zero_iff.1 (hDball hi)).ne (mem_sphere_zero_iff_norm.1 (hA' hz))
  set A₂ := Φ ⁻¹' A
  have hA₂im : Φ '' A₂ = A := Φ.image_preimage A
  have hA₂s : A₂ ⊆ sphere 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hAfr (show Ψ z ∈ A' from hz)
    exact Ψ.injective e ▸ hw
  have hA₂ne : A₂ ≠ sphere 0 1 := fun h => by
    obtain ⟨w, hw, hwn⟩ : ∃ w ∈ sphere (0 : ℂ) 1, sideLine u' v' w < 0 := by
      obtain ⟨w, hw, hwp⟩ := exists_sphere_sideLine_pos hv' hu' huv'.symm
      exact ⟨w, mem_sphere_zero_iff_norm.2 hw, by rw [sideLine_swap v' u']; linarith⟩
    set c := sideLine u' v' w
    set m : ℂ := (1 / 2 : ℝ) • u' + (1 / 2 : ℝ) • v'
    have hm1 : m ∈ closedBall (0 : ℂ) 1 := (convex_closedBall (0 : ℂ) 1)
      (mem_closedBall_zero_iff.2 hu'.le) (mem_closedBall_zero_iff.2 hv'.le) (by norm_num)
      (by norm_num) (by norm_num)
    have hline : ∀ s : ℝ, sideLine u' v' ((1 - s) • m + s • w) = s * c := fun s => by
      rw [sideLine_combo (by ring), sideLine_eq_zero_of_mem_segment
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩]
      ring
    set r := min 1 (ε / -c)
    have hr0 : 0 < r := lt_min one_pos (div_pos hε (by linarith))
    set z := (1 - r) • m + r • w
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : r ≤ ε / -c := min_le_right _ _
    have hzD : z ∈ D := ⟨(convex_closedBall (0 : ℂ) 1) hm1 (sphere_subset_closedBall hw)
      (by linarith) hr0.le (by ring), by
        show -ε ≤ _
        rw [hline]
        have := mul_le_mul_of_nonneg_right hr2 (neg_pos.2 hwn).le
        rw [div_mul_cancel₀ _ (neg_pos.2 hwn).ne'] at this
        linarith⟩
    have hzfr : z ∈ frontier D := ⟨subset_closure hzD, fun hi => by
      rcases hr1.eq_or_lt with hr | hr
      · have : z = w := by simp [z, r, hr]
        exact (mem_ball_zero_iff.1 (hDball (this ▸ hi))).ne (mem_sphere_zero_iff_norm.1 hw)
      have hev : ∀ᶠ s in 𝓝[>] r, (1 - s) • m + s • w ∈ interior D :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((show Continuous fun s : ℝ => (1 - s) • m + s • w
              by fun_prop).continuousAt.preimage_mem_nhds
            (isOpen_interior.mem_nhds hi))
      obtain ⟨s, hs, hsr⟩ := (hev.and self_mem_nhdsWithin).exists
      have h := (interior_subset hs).2
      rw [mem_ofPred_eq, hline] at h
      have hre : r = ε / -c := (min_eq_right ((min_lt_iff.1 hr).resolve_left (lt_irrefl _)).le)
      have := mul_lt_mul_of_neg_right (show r < s from hsr) hwn
      have e : r * c = -ε := by
        rw [hre]
        field_simp [hwn.ne]
      linarith⟩
    obtain ⟨z', hz', hz''⟩ := hΨs.symm.subset hzfr
    have hzA : z ∈ A' := hz'' ▸ (h.symm ▸ hz' : z' ∈ A₂)
    have := hnn z hzA
    rw [hline] at this
    nlinarith
  have hΦ : ∀ s : Set ℂ, Φ '' s = T '' (Ψ '' s) := fun s => image_comp T Ψ s
  have hγD : γ '' Ioo 0 1 ⊆ T '' interior D := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hseg_im.symm.subset (mem_image_of_mem γ (Ioo_subset_Icc_self ht))
    refine ⟨z, ?_, hz'⟩
    rw [segment_eq_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hend : ∀ w ∈ A', T w = γ t → False := fun w hw e => by
      obtain ⟨y, hy, hy'⟩ := hTb.symm.subset (hγm ht)
      exact (mem_ball_zero_iff.1 hy).ne
        (mem_sphere_zero_iff_norm.1 (T.injective (hy'.trans e.symm) ▸ hA' hw))
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact (hend u' hu'A (by simpa using hz')).elim
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact (hend v' hv'A (by simpa using hz')).elim
    exact hchord s ⟨hs0, hs1⟩
  obtain ⟨ψ, g, C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_push_toward_arc Φ (K := γ '' Icc 0 1) (N := N) hA₂s (hAc.preimage Φ.continuous)
      ⟨⟨Φ.symm (γ 0), by simpa [A₂] using h0A⟩, by
        rw [show A₂ = Φ.symm '' A from (congrFun Φ.image_symm A).symm]
        exact (hAconn.image _ Φ.symm.continuous.continuousOn).isPreconnected⟩
      hA₂ne (isCompact_Icc.image_of_continuousOn hγc) (fun x hx => by
        obtain ⟨⟨t, ht, rfl⟩, hfr⟩ := hx
        rw [hA₂im]
        rcases ht.1.eq_or_lt with rfl | h0
        · exact h0A
        rcases ht.2.eq_or_lt with rfl | h1
        · exact h1A
        exfalso
        rw [hΦ, hΨs] at hfr
        exact disjoint_left.1 (disjoint_interior_frontier.image T.injective.injOn (subset_univ _)
          (subset_univ _)) (hγD (mem_image_of_mem γ ⟨h0, h1⟩)) hfr)
      hN (hA₂im.subset.trans hAN)
  rw [hΦ, hΨb] at h4
  refine ⟨ψ, g, C, h1, h2, h3, ?_, ?_, h4 ▸ hγD, h5, h6, h7, h8, h9, h10, h11⟩
  · rw [h4, ← hTb]
    exact image_mono hDball
  · rw [h4, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzX
    exact (hXε z hzX).not_ge (interior_subset hz).2

end Canon.Skein

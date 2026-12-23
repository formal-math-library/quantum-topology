import Canon.Other.Proofs.Lemmas.Analysis.PeriodicExtension
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothedStrip

/-!
# Smoothing a homotopy of the middle of an arc

A continuous homotopy of the middle of a smooth arc to that of another smooth arc with the same
germs at the ends, with the ends of the middle held fixed and values in an open set, gives a smooth
homotopy of the whole arc that rests near the ends and stays in that set on the middle: the arcs
are closed up to curves of period one by running back along the first.

## Main results

* `Canon.exists_homotopy_middle`
* `Canon.exists_periodic_retraction`
* `Canon.Skein.exists_smooth_arcHomotopy`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A homotopy relative to the ends between two paths that agree within `2e` of the ends gives one
between their middles `[e, 1 - e]`, with the ends of the middle held fixed and in the same set: the
paths first run back along their common germs. -/
theorem exists_homotopy_middle {M : Type*} [TopologicalSpace M] {x z : ℝ → M} {e : ℝ}
    (he : 0 < e) (he' : e < 1 / 4) (hx : ContinuousOn x (Icc 0 1))
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 2 * e ∨ 1 - 2 * e ≤ t → z t = x t) {W : Set M}
    (hxW : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ W) {K : ℝ × ℝ → M}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)) (hKW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, K p ∈ W)
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = x t) (hK1 : ∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = z t)
    (hKe : ∀ u ∈ Icc (0 : ℝ) 1, K (u, 0) = x 0 ∧ K (u, 1) = x 1) :
    ∃ G : ℝ × ℝ → M, ContinuousOn G (Icc 0 1 ×ˢ Icc e (1 - e)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc e (1 - e), G p ∈ W) ∧
      (∀ t ∈ Icc e (1 - e), G (0, t) = x t ∧ G (1, t) = z t) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, e) = x e ∧ G (u, 1 - e) = x (1 - e) := by
  have h4 : 0 < 1 - 4 * e := by linarith
  -- the middle is stretched over the whole path, its margins run back along the germs
  let q : ℝ → ℝ := fun t => max (2 * e - t) (min ((t - 2 * e) / (1 - 4 * e)) (2 - 2 * e - t))
  let μ : ℝ → ℝ := fun u => max 0 (min 1 (min (3 * u) (3 * (1 - u))))
  let σ : ℝ → ℝ := fun u => max 0 (min 1 (3 * u - 1))
  let ρ : ℝ × ℝ → ℝ := fun p => (1 - μ p.1) * p.2 + μ p.1 * q p.2
  have hμ : ∀ u, μ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcase : ∀ u, σ u = 0 ∨ σ u = 1 ∨ μ u = 1 := fun u => by
    rcases le_or_gt u (1 / 3) with h | h
    · exact .inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
    rcases le_or_gt (2 / 3) u with h' | h'
    · right; left
      show max 0 (min 1 (3 * u - 1)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · right; right
      show max 0 (min 1 (min (3 * u) (3 * (1 - u)))) = 1
      rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  have hq1 : ∀ t ∈ Icc e (2 * e), q t = 2 * e - t := fun t ht =>
    max_eq_left ((min_le_left _ _).trans (by
      rw [div_le_iff₀ h4]; nlinarith [ht.1, ht.2]))
  have hq2 : ∀ t ∈ Icc (1 - 2 * e) (1 - e), q t = 2 - 2 * e - t := fun t ht => by
    show max _ (min _ _) = _
    rw [min_eq_right, max_eq_right]
    · linarith [ht.1]
    · rw [le_div_iff₀ h4]; nlinarith [ht.1, ht.2]
  have hq : ∀ t ∈ Icc e (1 - e), q t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases le_total t (2 * e) with h | h
    · rw [hq1 t ⟨ht.1, h⟩]; constructor <;> linarith [ht.1]
    rcases le_total (1 - 2 * e) t with h' | h'
    · rw [hq2 t ⟨h', ht.2⟩]; constructor <;> linarith [ht.2]
    · exact ⟨le_max_of_le_right (le_min (div_nonneg (by linarith) h4.le) (by linarith)),
        max_le (by linarith) ((min_le_left _ _).trans ((div_le_one h4).2 (by linarith)))⟩
  have hρ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc e (1 - e), ρ p ∈ Icc (0 : ℝ) 1 := fun p hp => by
    simpa [ρ] using convex_Icc (0 : ℝ) 1 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩ (hq _ hp.2)
      (sub_nonneg.2 (hμ p.1).2) (hμ p.1).1 (sub_add_cancel _ _)
  -- at the margins the homotopy does not depend on its own time
  have hout : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc e (1 - e), (p.2 ≤ 2 * e ∨ 1 - 2 * e ≤ p.2) →
      ρ p ≤ 2 * e ∨ 1 - 2 * e ≤ ρ p := fun p hp h => by
    have h1 := hμ p.1
    rcases h with h | h
    · left
      simp only [ρ, hq1 _ ⟨hp.2.1, h⟩]
      nlinarith [h1.1, h1.2, hp.2.1]
    · right
      simp only [ρ, hq2 _ ⟨h, hp.2.2⟩]
      nlinarith [h1.1, h1.2, hp.2.2]
  have hedge : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc e (1 - e), (p.2 = 2 * e ∨ p.2 = 1 - 2 * e) →
      K (σ p.1, ρ p) = x (ρ p) := fun p hp h => by
    rcases hcase p.1 with h0 | h1 | h1
    · rw [h0, hK0 _ (hρ p hp)]
    · rw [h1, hK1 _ (hρ p hp), heq _ (hρ p hp) (hout p hp (h.imp le_of_eq ge_of_eq))]
    · rcases h with h | h
      · have e0 : ρ p = 0 := by
          simp only [ρ, h1, h, hq1 _ ⟨by linarith, le_refl _⟩]; ring
        rw [e0, (hKe _ (hσ p.1)).1]
      · have e0 : ρ p = 1 := by
          simp only [ρ, h1, h, hq2 _ ⟨le_refl _, by linarith⟩]; ring
        rw [e0, (hKe _ (hσ p.1)).2]
  have hρc : Continuous ρ := by simp only [ρ, μ, q]; fun_prop
  have hσc : Continuous σ := by simp only [σ]; fun_prop
  refine ⟨fun p => if p.2 ∈ Icc (2 * e) (1 - 2 * e) then K (σ p.1, ρ p) else x (ρ p), ?_,
    fun p hp => ?_, fun t ht => ?_, fun u hu => ?_⟩
  · refine ContinuousOn.if (fun p hp => hedge p hp.1 ?_) ?_ ?_
    · have h := hp.2
      rw [show {p : ℝ × ℝ | p.2 ∈ Icc (2 * e) (1 - 2 * e)} =
        Prod.snd ⁻¹' Icc (2 * e) (1 - 2 * e) from rfl, ←
            isOpenMap_snd.preimage_frontier_eq_frontier_preimage
          continuous_snd, frontier_Icc (by linarith)] at h
      exact h
    · exact hK.comp ((hσc.comp continuous_fst).prodMk hρc).continuousOn
        fun p hp => ⟨hσ _, hρ p hp.1⟩
    · exact hx.comp hρc.continuousOn fun p hp => hρ p hp.1
  · dsimp only
    split_ifs
    exacts [hKW _ ⟨hσ _, hρ p hp⟩, hxW _ (hρ p hp)]
  · have h0 : ρ (0, t) = t ∧ σ 0 = 0 := by norm_num [ρ, μ, σ]
    have h1 : ρ (1, t) = t ∧ σ 1 = 1 := by norm_num [ρ, μ, σ]
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [h0.1, h0.2, h1.1, h1.2]
    split_ifs with h
    · exact ⟨hK0 t ht', hK1 t ht'⟩
    · refine ⟨rfl, (heq t ht' ?_).symm⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact h.imp le_of_lt le_of_lt
  · have e1 : ρ (u, e) = e := by simp only [ρ, hq1 e ⟨le_refl _, by linarith⟩]; ring
    have e2 : ρ (u, 1 - e) = 1 - e := by
      simp only [ρ, hq2 (1 - e) ⟨by linarith, le_refl _⟩]; ring
    simp only
    rw [if_neg fun h => by linarith [h.1], if_neg fun h => by linarith [h.2], e1, e2]
    exact ⟨rfl, rfl⟩

/-- A smooth map of period one of the line into the unit interval that is the identity on the
middle of the interval. -/
lemma exists_periodic_retraction {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Periodic ψ 1 ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc d (1 - d), ψ t = t := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - d, 1 / 2 - d / 2, by linarith, by linarith⟩
  set φ : ℝ → ℝ := fun t => b t * (t - 1 / 2)
  have hzero : ∀ t, t ≤ d / 2 ∨ 1 - d / 2 ≤ t → φ t = 0 := fun t ht => by
    have : b t = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq]
      show 1 / 2 - d / 2 ≤ |t - 1 / 2|
      rcases ht with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _))
    simp [φ, this]
  refine ⟨fun t => 1 / 2 + Braiding.periodize 0 φ t,
    contDiff_const.add (Braiding.contDiff_periodize (d := d / 2) (half_pos hd)
      (fun x hx => hzero x (.inl (by linarith))) (fun x hx => hzero x (.inr (by linarith)))
      (b.contDiff.mul (contDiff_id.sub contDiff_const))),
    fun t => congrArg _ (Braiding.periodic_periodize 0 φ t), fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨m, hm⟩ := Braiding.exists_mem_period 0 t
    have h : |φ (t - m)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg b.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans (abs_le.2 ?_)
      constructor <;> linarith [hm.1, hm.2]
    simp only [Braiding.periodize_eq hm]
    constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
  · have hb : b t = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      show |t - 1 / 2| ≤ 1 / 2 - d
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2])
    simp only [Braiding.periodize_eq (m := (0 : ℤ)) (a := 0) (t := t)
      ⟨by simpa using hd.le.trans ht.1, by simp; linarith [ht.2]⟩]
    simp [φ, hb]

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A homotopy with fixed ends, in an open set, of the middle `[e, 1 - e]` of an arc to that of an
arc with the same germs at the ends gives a smooth one that rests within `d < e` of the ends and
has values in that set on `[d, 1 - d]`. -/
theorem exists_smooth_arcHomotopy {x z : ℝ → M}
    (hx : ContMDiffOn 𝓘(ℝ) I ∞ x (Icc 0 1)) (hz : ContMDiffOn 𝓘(ℝ) I ∞ z (Icc 0 1))
    {d e : ℝ} (hd : 0 < d) (hde : d < e) (he : e < 1 / 2)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo e (1 - e) → z t = x t) {W : Set M} (hW : IsOpen W)
    (hmargin : ∀ t ∈ Icc d (1 - d), t ∉ Ioo e (1 - e) → x t ∈ W) {G : ℝ × ℝ → M}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc e (1 - e)))
    (hGW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc e (1 - e), G p ∈ W)
    (hG0 : ∀ t ∈ Icc e (1 - e), G (0, t) = x t) (hG1 : ∀ t ∈ Icc e (1 - e), G (1, t) = z t)
    (hGe : ∀ s ∈ Icc (0 : ℝ) 1, G (s, e) = x e ∧ G (s, 1 - e) = x (1 - e)) :
    ∃ g : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g (univ ×ˢ Icc 0 1) ∧
      (∀ t, g (0, t) = x t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = z t) ∧
      (∀ s t, t ∉ Icc d (1 - d) → g (s, t) = x t) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc d (1 - d), g p ∈ W := by
  classical
  obtain ⟨ψ, hψ, hψper, hψmem, hψid⟩ := exists_periodic_retraction (d := d / 2) (half_pos hd)
    (by linarith)
  set C : Set ℝ := {t | ∃ k : ℤ, t + k ∈ Icc e (1 - e)}
  have hC : IsClosed C := isClosed_setOf_exists_int_mem_Icc _ _
  have hψk : ∀ (t : ℝ) (k : ℤ), ψ (t + k) = ψ t := fun t k => by
    simpa using (hψper.int_mul k) t
  have hC1 : ∀ t, (t + 1 ∈ C ↔ t ∈ C) := fun t =>
    ⟨fun ⟨k, hk⟩ => ⟨1 + k, by push_cast; rwa [← add_assoc]⟩,
      fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; rwa [show t + 1 + (k - 1) = t + (k : ℝ) by ring]⟩⟩
  let P : ℝ → M := fun t => x (ψ t)
  let P' : ℝ → M := fun t => if t ∈ C then z (ψ t) else x (ψ t)
  have hP : ContMDiff 𝓘(ℝ) I ∞ P := hx.comp_contMDiff hψ.contMDiff hψmem
  have hP' : ContMDiff 𝓘(ℝ) I ∞ P' := fun t => by
    by_cases ht : t ∈ C
    · obtain ⟨k, hk⟩ := ht
      refine ((hz.comp_contMDiff hψ.contMDiff hψmem) t).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show d < t + k by linarith [hk.1]) (show t + k < 1 - d by linarith [hk.2]))]
        with u hu
      simp only [mem_preimage, Pi.add_apply, id_eq, mem_Icc] at hu
      by_cases huC : u ∈ C
      · simp [P', huC]
      · have e1 : ψ u = u + k := by
          rw [← hψk u k]
          exact hψid _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp only [P', if_neg huC, comp_apply, e1]
        exact (heq _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          fun h => huC ⟨k, Ioo_subset_Icc_self h⟩).symm
    · refine (hP t).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds ht] with u hu
      simp [P', P, show u ∉ C from hu]
  have hPper : Periodic P 1 := fun t => congrArg x (hψper t)
  have hP'per : Periodic P' 1 := fun t => by simp only [P', hψper t, hC1]
  have hPid : ∀ t ∈ Icc (d / 2) (1 - d / 2), P t = x t := fun t ht => congrArg x (hψid t ht)
  have hP'id : ∀ t ∈ Icc (d / 2) (1 - d / 2), P' t = z t := fun t ht => by
    simp only [P', hψid t ht]
    split_ifs with h
    · rfl
    · exact (heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        fun h' => h ⟨0, by simpa using Ioo_subset_Icc_self h'⟩).symm
  have hPP : ∀ t ∈ Icc (1 - e) (e + 1), P' t = P t := fun t ht => by
    by_cases hC' : t ∈ C
    · obtain ⟨k, hk⟩ := hC'
      have e1 : ψ t = t + k := by
        rw [← hψk t k]
        exact hψid _ ⟨by linarith [hk.1], by linarith [hk.2]⟩
      simp only [P', P, if_pos (show t ∈ C from ⟨k, hk⟩), e1]
      refine heq _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ fun h => ?_
      have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h.1, ht.2]
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h.2, ht.1]
      norm_cast at h1 h2
      rw [show k = 0 by omega, Int.cast_zero, add_zero] at h
      exact absurd h.2 (not_lt.2 ht.1)
    · simp [P', P, hC']
  obtain ⟨g, hg, -, hg0, hg1, hgout, hgW⟩ := exists_smooth_pieceHomotopy (P := P) (P' := P')
    hP hP' hPper hP'per (a := e) (b := 1 - e) (a' := d) (b' := 1 - d) hde (by linarith)
    (by linarith) (by linarith) hPP hW
    (fun t ht hn => hPid t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ▸ hmargin t ht hn) G hG hGW
    (fun t ht => (hG0 t ht).trans (hPid t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm)
    (fun t ht => (hG1 t ht).trans (hP'id t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm)
    (fun s hs => (hGe s hs).1.trans (hPid e ⟨by linarith, by linarith⟩).symm)
    (fun s hs => (hGe s hs).2.trans (hPid (1 - e) ⟨by linarith, by linarith⟩).symm)
  have hout : ∀ s t, t ∈ Icc (0 : ℝ) 1 → t ∉ Icc d (1 - d) → g (s, t) = P t := fun s t ht hn =>
    hgout s t fun k hk => hn (by
      have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hk.2, ht.1]
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hk.1, ht.2]
      norm_cast at h1 h2
      rwa [show k = 0 by omega, Int.cast_zero, sub_zero] at hk)
  refine ⟨fun p => if p.2 ∈ Icc (d / 2) (1 - d / 2) then g p else x p.2, fun p hp => ?_,
    fun t => ?_, fun t ht => ?_, fun s t hn => ?_, fun p hp => ?_⟩
  · by_cases hm : p.2 ∈ Icc d (1 - d)
    · refine (hg p).contMDiffWithinAt.congr_of_eventuallyEq ?_ (if_pos ⟨?_, ?_⟩)
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds
          (show p.2 ∈ Ioo (d / 2) (1 - d / 2) from ⟨by linarith [hm.1], by linarith [hm.2]⟩))]
          with q hq
        exact if_pos (Ioo_subset_Icc_self hq)
      · linarith [hm.1]
      · linarith [hm.2]
    · have key : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, q.2 ∉ Icc d (1 - d) →
          (if q.2 ∈ Icc (d / 2) (1 - d / 2) then g q else x q.2) = x q.2 := fun q hq hn => by
        split_ifs with h
        · exact (hout q.1 q.2 hq.2 hn).trans (hPid _ h)
        · rfl
      refine ((hx.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) p
          hp).congr_of_eventuallyEq
        ?_ (key p hp hm)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hm)] with q hq hn
      exact key q hq hn
  · show (if t ∈ Icc (d / 2) (1 - d / 2) then g (0, t) else x t) = x t
    split_ifs with h
    · rw [hg0, hPid t h]
    · rfl
  · show (if t ∈ Icc (d / 2) (1 - d / 2) then g (1, t) else x t) = z t
    split_ifs with h
    · rw [hg1, hP'id t h]
    · exact (heq t ht fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩).symm
  · show (if t ∈ Icc (d / 2) (1 - d / 2) then g (s, t) else x t) = x t
    split_ifs with h
    · exact (hout s t ⟨by linarith [h.1], by linarith [h.2]⟩ hn).trans (hPid _ h)
    · rfl
  · show (if p.2 ∈ Icc (d / 2) (1 - d / 2) then g p else x p.2) ∈ W
    rw [if_pos ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩]
    exact hgW p hp

end Skein

end Canon

end

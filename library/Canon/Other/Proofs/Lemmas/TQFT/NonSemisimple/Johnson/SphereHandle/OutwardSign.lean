import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Functions with the same signs have the same outward sides

At a common regular zero two functions with the same signs increase along the same vectors, so a
level that is outward for one is outward for the other.

## Main results

* `Canon.SphereHandle.differential_pos_of_sign_eq`
* `Canon.SphereHandle.IsOutward.of_sign_eq`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma fderiv_nonneg_of_sign_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h h' : E → ℝ} {x v : E} (hd : DifferentiableAt ℝ h x) (hd' : DifferentiableAt ℝ h' x)
    (h0 : h x = 0) (h0' : h' x = 0)
    (hsign : ∀ᶠ z in 𝓝 x, SignType.sign (h' z) = SignType.sign (h z))
    (hv : 0 < fderiv ℝ h x v) : 0 ≤ fderiv ℝ h' x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hder : ∀ {g : E → ℝ}, DifferentiableAt ℝ g x →
      Tendsto (slope (fun t : ℝ ↦ g (x + t • v)) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) :=
    fun hg ↦ (hasDerivAt_iff_tendsto_slope.1
      (hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))).mono_left
        (nhdsGT_le_nhdsNE 0)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ x + t • v).tendsto' 0 x (by simp))
    exact h1.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hder hd') ?_
  filter_upwards [(hder hd).eventually_const_lt hv, ht.eventually hsign, self_mem_nhdsWithin]
    with t hpos hs (htp : 0 < t)
  simp only [slope_def_field, zero_smul, add_zero, h0, h0', sub_zero] at hpos ⊢
  rw [sign_pos ((div_pos_iff_of_pos_right htp).1 hpos), sign_eq_one_iff] at hs
  exact div_nonneg hs.le htp.le

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- At a common regular zero of two functions with the same signs, the vectors on which the one
increases are those on which the other does. -/
theorem differential_pos_of_sign_eq {g g' : N → ℝ} {q : N}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g q) (hg' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g' q)
    (h0 : g q = 0) (hreg : differential (𝓡 3) 𝓘(ℝ, ℝ) g q ≠ 0)
    (hsign : ∀ z, SignType.sign (g' z) = SignType.sign (g z)) {v : E3}
    (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g' q v) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g q v := by
  have h0' : g' q = 0 := by simpa [h0] using hsign q
  set c := (extChartAt (𝓡 3) q).symm
  have key : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k q →
      DifferentiableAt ℝ (k ∘ c) (extChartAt (𝓡 3) q q) ∧
        (differential (𝓡 3) 𝓘(ℝ, ℝ) k q : E3 →L[ℝ] ℝ) =
          fderiv ℝ (k ∘ c) (extChartAt (𝓡 3) q q) := fun hk ↦ by
    have h1 := (mdifferentiableAt_iff _ _).1 hk
    refine ⟨by simpa [writtenInExtChartAt, c, comp_def, differentiableWithinAt_univ,
      chartAt_self_eq] using h1.2, ?_⟩
    rw [differential, hk.mfderiv]
    simp [writtenInExtChartAt, c, comp_def, fderivWithin_univ, chartAt_self_eq]
  obtain ⟨hd, he⟩ := key hg
  obtain ⟨hd', he'⟩ := key hg'
  have hc : (g ∘ c) (extChartAt (𝓡 3) q q) = 0 := by simp [c, h0]
  have hc' : (g' ∘ c) (extChartAt (𝓡 3) q q) = 0 := by simp [c, h0']
  have hnn : ∀ u, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g q u →
      0 ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) g' q u := fun u hu ↦ by
    rw [he] at hu
    rw [he']
    exact fderiv_nonneg_of_sign_eq hd hd' hc hc' (.of_forall fun z ↦ hsign _) hu
  by_contra hn
  obtain ⟨w, hw⟩ : ∃ w, differential (𝓡 3) 𝓘(ℝ, ℝ) g q w ≠ 0 := by
    by_contra hc₀
    exact hreg (ContinuousLinearMap.ext fun u ↦ not_not.1 fun hu ↦ hc₀ ⟨u, hu⟩)
  obtain ⟨w, hw⟩ : ∃ w, differential (𝓡 3) 𝓘(ℝ, ℝ) g q w < 0 := by
    rcases hw.lt_or_gt with h | h
    exacts [⟨w, h⟩, ⟨-w, by rw [map_neg]; exact neg_neg_of_pos h⟩]
  have hlim : Tendsto (fun ε : ℝ ↦ differential (𝓡 3) 𝓘(ℝ, ℝ) g' q (v + ε • w)) (𝓝[>] 0)
      (𝓝 (differential (𝓡 3) 𝓘(ℝ, ℝ) g' q v)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simp only [map_add, map_smul, smul_eq_mul]
    exact (by fun_prop : Continuous fun ε : ℝ ↦ differential (𝓡 3) 𝓘(ℝ, ℝ) g' q v +
      ε * differential (𝓡 3) 𝓘(ℝ, ℝ) g' q w).tendsto' 0 _ (by simp)
  refine (le_of_tendsto hlim ?_).not_gt hv
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h1 := hnn (-(v + ε • w)) (by
    simp only [map_neg, map_add, map_smul, smul_eq_mul]
    nlinarith [not_lt.1 hn, mul_neg_of_pos_of_neg hε hw])
  rw [map_neg] at h1
  linarith

/-- Functions with the same signs have the same outward sides at their regular zeros. -/
theorem IsOutward.of_sign_eq {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] {oS : ManifoldOrientation (𝓡 2) S} {o : ManifoldOrientation (𝓡 3) N}
    {g g' : N → ℝ} {e : S → N} {y : S} (h : IsOutward oS o g e y)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (e y))
    (hg' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g' (e y)) (h0 : g (e y) = 0)
    (hreg : differential (𝓡 3) 𝓘(ℝ, ℝ) g (e y) ≠ 0)
    (hsign : ∀ z, SignType.sign (g' z) = SignType.sign (g z)) : IsOutward oS o g' e y :=
  fun _ hv ↦ h _ (differential_pos_of_sign_eq hg hg' h0 hreg hsign hv)

end Canon.SphereHandle

end

/-
Tests of the closeness of Riemannian metrics.
-/
import Canon.Lemmas.Published5.MetricDifference
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Published5.RicciSurgery.Close

/-!
# Tests for `Published5.RicciSurgery.IsCloseOn`
-/

namespace Published5.RicciSurgery.IsCloseOn

open scoped ContDiff
open Riemannian Riemannian.Coord

variable {n : ℕ} {ε ε' : ℝ} {g h g' h' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
  {U U' : Set (Space n)}

/-- The multiples `c g` within `ε` of a metric `g` in dimension `n` are those with
`n (c - 1)² < ε²`. -/
theorem smul_iff (hε : 0 < ε) (hg : IsMetricOn g U) (hU : U.Nonempty) (c : ℝ) :
    IsCloseOn ε g (fun y => c • g y) U ↔ (c - 1) ^ 2 * n < ε ^ 2 := by
  have key (y : Space n) (hy : y ∈ U) : ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1), compSq g (covIter g k
      fun a z => gram (fun y => c • g y) z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n (2 + k)) y =
        (c - 1) ^ 2 * n := by
    have : (fun a z => gram (fun y => c • g y) z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n 2) =
        fun a z => (c - 1) * gram g z (a 0) (a 1) := by
      funext a z
      simp [gram, sub_mul]
    simp only [this, compSq_covIter_smul_gram hg _ hy]
    simp
  obtain ⟨y, hy⟩ := hU
  exact ⟨fun ⟨_, b, hb, h⟩ => (key y hy).symm.trans_le (h y hy) |>.trans_lt hb,
    fun h => ⟨hε, _, h, fun z hz => (key z hz).le⟩⟩

/-- Every metric is close to itself. -/
theorem refl (hg : IsMetricOn g U) (hε : 0 < ε) : IsCloseOn ε g g U := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨hε, 0, pow_pos hε 2, fun y hy => hy.elim⟩
  · have := (smul_iff hε hg hU 1).2 (by simpa using pow_pos hε 2)
    simpa using this

/-- Metrics that are close are less close on smaller sets. -/
theorem mono (hg : IsMetricOn g U) (hεε' : ε ≤ ε') (hU : U' ⊆ U) (h1 : IsCloseOn ε g h U) :
    IsCloseOn ε' g h U' := by
  obtain ⟨hε, c, hc, h1⟩ := h1
  refine ⟨hε.trans_le hεε', c, hc.trans_le (pow_le_pow_left₀ hε.le hεε' 2), fun y hy => le_trans ?_ (h1 y (hU hy))⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by gcongr))
    fun k _ _ => compSq_nonneg hg (hU hy) _

/-- Closeness does not depend on the coordinates. -/
theorem of_pullback {τ : Space n → Space n} (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') (hh' : IsMetricOn h' U') (hτ : ContDiffOn ℝ ∞ τ U)
    (hU : Set.MapsTo τ U U')
    (hgτ : ∀ y ∈ U, ∀ u v, g y u v = g' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v))
    (hhτ : ∀ y ∈ U, ∀ u v, h y u v = h' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v))
    (h1 : IsCloseOn ε g' h' U') : IsCloseOn ε g h U := by
  obtain ⟨hε, c, hc, h1⟩ := h1
  refine ⟨hε, c, hc, fun y hy => (Finset.sum_congr rfl fun k _ => ?_).trans_le (h1 (τ y) (hU hy))⟩
  have hyU := hg.isOpen.mem_nhds hy
  have hp : PullsBackNear g g' τ y := Filter.eventually_of_mem hyU hgτ
  have h0 : CompPullsBack τ (fun a z => gram h z (a 0) (a 1) - gram g z (a 0) (a 1) : Comp n 2)
      (fun a z => gram h' z (a 0) (a 1) - gram g' z (a 0) (a 1)) y := by
    refine Filter.eventually_of_mem hyU fun z hz a => ?_
    have := apply_apply_eq_sum_jac (τ := τ) (z := z) (bilinLM (h' (τ z)) - bilinLM (g' (τ z))) (a 0)
      (a 1)
    rw [sum_pair]
    simpa [gram, hgτ z hz, hhτ z hz] using this
  have hk := h0.covIter hg hg' hy (hU hy)
    ((hτ.contDiffAt hyU).of_le (WithTop.coe_le_coe.2 le_top)) hp
    (fun b => (contDiffOn_gram hh' _ _).sub (contDiffOn_gram hg' _ _)) k
  exact hk.compInner_eq hg hy hp hk

/-- In dimension one the metric `(1 + s x) dx²` is not within `ε ≤ 1` of `dx²` if `s ≥ 1`, even at
the origin: the first derivatives count. -/
theorem not_isCloseOn_linear {ε s : ℝ} (hε : ε ≤ 1) (hs : 1 ≤ s) :
    ¬ IsCloseOn (n := 1) ε (fun _ => innerSL ℝ) (fun y => (1 + s * y 0) • innerSL ℝ) {0} := by
  rintro ⟨h0, c, hc, h1⟩
  have hg : IsMetricOn (fun _ : Space 1 => innerSL ℝ) Set.univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ u v => real_inner_comm v u, fun _ _ u hu =>
      real_inner_self_pos.2 hu⟩
  have h11 : (innerSL ℝ : Space 1 →L[ℝ] Space 1 →L[ℝ] ℝ) (vec 0) (vec 0) = 1 :=
    (real_inner_self_eq_norm_sq (vec (0 : Fin 1))).trans (by simp)
  have hS : (fun a z => gram (fun y : Space 1 => (1 + s * y 0) • innerSL ℝ) z (a 0) (a 1) -
      gram (fun _ => innerSL ℝ) z (a 0) (a 1) : Comp 1 2) = fun _ z => s * z 0 := by
    funext a z
    simp [gram, Subsingleton.elim (a _) 0, add_mul, h11]
  have hd : pd 0 (fun z : Space 1 => s * z 0) 0 = s := by
    have := ((EuclideanSpace.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).hasFDerivAt (x := 0)).const_mul s
    exact (congrArg (fun L : Space 1 →L[ℝ] ℝ => L (vec 0)) this.fderiv).trans (by simp)
  have hk : 1 ∈ Finset.range (⌊ε⁻¹⌋₊ + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by simpa using (one_le_inv₀ h0).2 hε)))
  have h2 := (Finset.single_le_sum (fun k _ => compSq_nonneg hg (Set.mem_univ _) _) hk).trans
    (h1 0 rfl)
  have h3 := sq_apply_le hg (Set.mem_univ (0 : Space 1))
    (covIter (fun _ => innerSL ℝ) 1 fun _ z => s * z 0 : Comp 1 3) fun _ => 0
  rw [hS] at h2
  simp only [covIter, cov, hd, gram, Matrix.of_apply, h11, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero, Finset.prod_const_one, mul_one] at h3
  have := (h3.trans h2).trans_lt hc
  nlinarith

/-- In dimension one the metric `(1 + a + s x + b x²) dx²` is within `ε` of `dx²` at the origin, for
`1/2 < ε ≤ 1`, when `a² + s² < ε²`: the first derivatives count and the second do not. -/
theorem line_iff {ε a s b : ℝ} (h : 1 / 2 < ε) (h' : ε ≤ 1) :
    IsCloseOn (n := 1) ε (fun _ => innerSL ℝ)
      (fun y => (1 + a + s * y 0 + b * y 0 ^ 2) • innerSL ℝ) {0} ↔ a ^ 2 + s ^ 2 < ε ^ 2 := by
  have h0 : 0 < ε := one_half_pos.trans h
  have hn : ⌊ε⁻¹⌋₊ = 1 := (Nat.floor_eq_iff (inv_nonneg.2 h0.le)).2
    ⟨by simpa using (one_le_inv₀ h0).2 h',
      ((inv_lt_comm₀ two_pos h0).1 (by simpa using h)).trans_eq (by norm_num)⟩
  have h11 : (innerSL ℝ : Space 1 →L[ℝ] Space 1 →L[ℝ] ℝ) (vec 0) (vec 0) = 1 :=
    (real_inner_self_eq_norm_sq (vec (0 : Fin 1))).trans (by simp)
  have hS : (fun c z => gram (fun y : Space 1 => (1 + a + s * y 0 + b * y 0 ^ 2) • innerSL ℝ) z
      (c 0) (c 1) - gram (fun _ => innerSL ℝ) z (c 0) (c 1) : Comp 1 2) =
        fun _ z => a + s * z 0 + b * z 0 ^ 2 := by
    funext c z
    simp [gram, Subsingleton.elim (c _) 0, h11]
    ring
  have hp : HasFDerivAt (fun z : Space 1 => z 0) (EuclideanSpace.proj 0 : Space 1 →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).hasFDerivAt
  have hd : pd 0 (fun z : Space 1 => a + s * z 0 + b * z 0 ^ 2) 0 = s := by
    have := ((hp.const_mul s).const_add a).add ((hp.pow 2).const_mul b)
    exact (congrArg (fun L : Space 1 →L[ℝ] ℝ => L (vec 0)) this.fderiv).trans (by simp)
  have hΓ : ∀ k i j : Fin 1, gamma (fun _ : Space 1 => innerSL ℝ) k i j 0 = 0 := by
    intro k i j
    simp [gamma, christoffel, christoffelLower]
  have key : ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1), compSq (fun _ => innerSL ℝ)
      (covIter (fun _ => innerSL ℝ) k fun c z =>
        gram (fun y : Space 1 => (1 + a + s * y 0 + b * y 0 ^ 2) • innerSL ℝ) z (c 0) (c 1) -
          gram (fun _ => innerSL ℝ) z (c 0) (c 1) : Comp 1 (2 + k)) 0 = a ^ 2 + s ^ 2 := by
    rw [hS, hn]
    simp [Finset.sum_range_succ, covIter, cov, compSq, compInner, ginv, hΓ, hd]
    rw [show gram (fun _ : Space 1 => innerSL ℝ) 0 0 0 = 1 from h11]
    ring
  exact ⟨fun ⟨_, c, hc, h1⟩ => (key.symm.trans_le (h1 0 rfl)).trans_lt hc,
    fun h => ⟨h0, _, h, by rintro _ rfl; exact key.le⟩⟩

end Published5.RicciSurgery.IsCloseOn

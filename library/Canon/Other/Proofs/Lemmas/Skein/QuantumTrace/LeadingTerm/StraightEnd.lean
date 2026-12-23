import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening the start of a path at a line

A smooth path of the upper half plane that leaves the axis transversally can be changed near its
start, inside any box about its starting point, so that it starts vertically at a given slow speed
and still climbs strictly.

## Main results

* `Canon.exists_straightStart`: such a change, for every speed below some bound.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- A path `q` on `[0, δ₀]` starting upwards at `(s₀, 0)` agrees after some time `δ` with paths
that start vertically, at every small speed `κ`, stay in a given box about the starting point
until `δ`, and climb with positive speed up to a time `δ₁`. -/
theorem exists_straightStart {q : ℝ → ℝ × ℝ} {s₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hq : ContDiffOn ℝ ∞ q (Icc 0 δ₀)) (h0 : q 0 = (s₀, 0))
    (hd : 0 < derivWithin (fun u => (q u).2) (Icc 0 δ₀) 0) :
    ∃ δ₁ ∈ Ioc 0 δ₀, ∀ ε > 0, ∃ δ ∈ Ioo 0 δ₁, ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∃ Q : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ Q (Iic δ₁) ∧ (∀ u ≤ δ / 3, Q u = (s₀, κ * u)) ∧
      (∀ u, δ ≤ u → Q u = q u) ∧
      (∀ u ∈ Icc 0 δ, |(Q u).1 - s₀| < ε ∧ (Q u).2 < ε) ∧
      (∀ u ∈ Icc 0 δ₁, 0 < derivWithin (fun u => (Q u).2) (Icc 0 δ₁) u) ∧
      StrictMonoOn (fun u => (Q u).2) (Icc 0 δ₁) := by
  set τ : ℝ → ℝ := fun u => (q u).2
  set d : ℝ → ℝ := fun u => derivWithin τ (Icc 0 δ₀) u
  have hτ : ContDiffOn ℝ ∞ τ (Icc 0 δ₀) := hq.snd
  have hu0 : UniqueDiffOn ℝ (Icc (0 : ℝ) δ₀) := uniqueDiffOn_Icc hδ₀
  have hdc : ContinuousOn d (Icc 0 δ₀) := hτ.continuousOn_derivWithin hu0 (by simp)
  set c := d 0 / 2 with hc
  have hc0 : 0 < c := half_pos hd
  -- the path climbs faster than `c` for a while
  obtain ⟨δ₁, hδ₁, hclimb⟩ : ∃ δ₁ ∈ Ioc 0 δ₀, ∀ u ∈ Icc 0 δ₁, c < d u := by
    have := (hdc 0 ⟨le_rfl, hδ₀.le⟩).eventually_const_lt (show c < d 0 by linarith)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨r, hr, h⟩ := this
    refine ⟨min δ₀ (r / 2), ⟨lt_min hδ₀ (half_pos hr), min_le_left _ _⟩, fun u hu => ?_⟩
    have hle := hu.2.trans (min_le_right _ _)
    refine h ?_ ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith
  refine ⟨δ₁, hδ₁, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hbox⟩ : ∃ δ ∈ Ioo 0 δ₁, ∀ u ∈ Icc 0 δ, |(q u).1 - s₀| < ε ∧ |τ u| < ε := by
    have h1 := (hq.continuousOn 0 ⟨le_rfl, hδ₀.le⟩).eventually_mem (Metric.ball_mem_nhds (q 0) hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨r, hr, h⟩ := h1
    refine ⟨min (δ₁ / 2) (r / 2), ⟨lt_min (half_pos hδ₁.1) (half_pos hr),
      (min_le_left _ _).trans_lt (half_lt_self hδ₁.1)⟩, fun u hu => ?_⟩
    have h₁ := hu.2.trans (min_le_left _ _)
    have h₂ := hu.2.trans (min_le_right _ _)
    have hr' : dist u 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith
    have hb := h hr' ⟨hu.1, by linarith [hδ₁.2, hδ₁.1]⟩
    rw [h0, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hb
    exact hb
  refine ⟨δ, hδ, c, hc0, fun κ hκ => ?_⟩
  set ψ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u / δ - 1) with hψdef
  have hψs : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)
  have hψ0 : ∀ u ≤ δ / 3, ψ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hδ.1]
      linarith)
  have hψ1 : ∀ u, δ ≤ u → ψ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
      linarith [hδ.1])
  have hψI : ∀ u, ψ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hψm : Monotone ψ := fun a b h => by
    refine Real.smoothTransition.monotone ?_
    have := hδ.1
    gcongr
  set Q : ℝ → ℝ × ℝ := fun u => (s₀ + ψ u * ((q u).1 - s₀), κ * u + ψ u * (τ u - κ * u))
  have hQ0 : ∀ u ≤ δ / 3, Q u = (s₀, κ * u) := fun u hu => by simp [Q, hψ0 u hu]
  have hQs : ContDiffOn ℝ ∞ Q (Iic δ₁) := by
    intro u hu
    by_cases h : u < δ / 3
    · refine (((contDiff_const (c := s₀)).prodMk (contDiff_const.mul contDiff_id)).contDiffAt
        (x := u)).contDiffWithinAt.congr_of_eventuallyEq (f := fun u => (s₀, κ * u)) ?_ (hQ0 u h.le)
      exact eventually_nhdsWithin_of_eventually_nhds
        ((eventually_le_nhds h).mono fun v hv => hQ0 v hv)
    · have hu0 : 0 < u := lt_of_lt_of_le (div_pos hδ.1 three_pos) (not_lt.1 h)
      have hI : Icc 0 δ₀ ∈ 𝓝[Iic δ₁] u :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hu0, fun v hv => ⟨hv.1.le, hv.2.trans hδ₁.2⟩⟩
      have hqu : ContDiffWithinAt ℝ ∞ q (Iic δ₁) u :=
        (hq u ⟨hu0.le, hu.trans hδ₁.2⟩).mono_of_mem_nhdsWithin hI
      exact ((contDiffWithinAt_const.add (hψs.contDiffWithinAt.mul
        (hqu.fst.sub contDiffWithinAt_const))).prodMk
        ((contDiffWithinAt_const.mul contDiffWithinAt_id).add (hψs.contDiffWithinAt.mul
          (hqu.snd.sub (contDiffWithinAt_const.mul contDiffWithinAt_id)))))
  have hτd : ∀ u ∈ Icc 0 δ₁, HasDerivWithinAt τ (d u) (Icc 0 δ₁) u := fun u hu =>
    ((hτ.differentiableOn (by simp) u ⟨hu.1, hu.2.trans hδ₁.2⟩).hasDerivWithinAt).mono
      (Icc_subset_Icc le_rfl hδ₁.2)
  -- the climb stays above the slow line
  have habove : ∀ u ∈ Icc 0 δ₁, κ * u ≤ τ u := by
    intro u hu
    have hmono : MonotoneOn (fun u => τ u - κ * u) (Icc 0 δ₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun u => d u - κ * 1)
        (((hτ.continuousOn).mono (Icc_subset_Icc le_rfl hδ₁.2)).sub
          (continuousOn_const.mul continuousOn_id)) (fun x hx => ?_) fun x hx => ?_
      · exact ((hτd x (interior_subset hx)).sub ((hasDerivWithinAt_id _ _).const_mul κ)).mono
          interior_subset
      · have := hclimb x (interior_subset hx)
        have := hκ.2
        linarith
    have := hmono ⟨le_rfl, hδ₁.1.le⟩ hu hu.1
    simp only [τ, h0, mul_zero, sub_zero] at this
    linarith
  set Q' : ℝ → ℝ := fun u => κ + (deriv ψ u * (τ u - κ * u) + ψ u * (d u - κ))
  have hQd : ∀ u ∈ Icc 0 δ₁, HasDerivWithinAt (fun u => (Q u).2) (Q' u) (Icc 0 δ₁) u := by
    intro u hu
    have h1 := ((hψs.differentiable (by simp)) u).hasDerivAt.hasDerivWithinAt (s := Icc 0 δ₁)
    have h2 := (hasDerivWithinAt_id u (Icc 0 δ₁)).const_mul κ
    simp only [mul_one] at h2
    exact h2.add (h1.mul ((hτd u hu).sub h2))
  have hpos : ∀ u ∈ Icc 0 δ₁, 0 < Q' u := fun u hu => by
    have h1 : 0 ≤ deriv ψ u * (τ u - κ * u) :=
      mul_nonneg hψm.deriv_nonneg (sub_nonneg.2 (habove u hu))
    have h2 : 0 ≤ ψ u * (d u - κ) :=
      mul_nonneg (hψI u).1 (by linarith [hclimb u hu, hκ.2])
    simp only [Q']
    linarith [hκ.1]
  have hcont : ContinuousOn (fun u => (Q u).2) (Icc 0 δ₁) :=
    (hQs.snd.continuousOn).mono Icc_subset_Iic_self
  refine ⟨Q, hQs, hQ0, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · simp [Q, τ, hψ1 u hu]
  · obtain ⟨hb1, hb2⟩ := hbox u hu
    obtain ⟨hp0, hp1⟩ := hψI u
    refine ⟨lt_of_le_of_lt ?_ hb1, lt_of_le_of_lt ?_ hb2⟩
    · simp only [Q, add_sub_cancel_left, abs_mul, abs_of_nonneg hp0]
      exact mul_le_of_le_one_left (abs_nonneg _) hp1
    · have hge := habove u ⟨hu.1, hu.2.trans hδ.2.le⟩
      refine le_trans ?_ (le_abs_self (τ u))
      simp only [Q]
      nlinarith
  · rw [(hQd u hu).derivWithin (uniqueDiffOn_Icc hδ₁.1 u hu)]
    exact hpos u hu
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont (f' := Q')
      (fun x hx => (hQd x (interior_subset hx)).mono interior_subset) fun x hx =>
        hpos x (interior_subset hx)

end Canon

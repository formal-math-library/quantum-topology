import Canon.Lemmas.TangleGeneral.ContractPath
import Canon.TangleGeneral.Generation.Proofs.Arc.Basic

/-!
# The root coordinate of a nondegenerate minimum with parameters

A smooth function of a time and a parameter which has a critical value `0` at time `0`, with
positive second derivative at one parameter, is near it a positive multiple of the profile
`v² / (1 + v²)` of a smooth coordinate `v` which increases through `0` at time `0`.

## Main results

* `TangleGeneral.Generation.exists_rootCoordinate`: the Morse lemma with parameters in this form.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative in the time of a function which is smooth at a point. -/
theorem hasDerivAt_prodMk_const {f : ℝ × W → ℝ} {a : ℝ} {w : W} (hf : ContDiffAt ℝ ∞ f (a, w)) :
    HasDerivAt (fun t => f (t, w)) (fderiv ℝ f (a, w) (1, 0)) a :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a w))

/-- **The root coordinate**: near a nondegenerate minimum of value `0` at time `0` a function is
a positive multiple of the profile of a smooth coordinate with the sign of the time. -/
theorem exists_rootCoordinate {H : ℝ × W → ℝ} {U : Set (ℝ × W)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) {D : W → ℝ} {O : Set W} (hO : IsOpen O) (hD : ContDiffOn ℝ ∞ D O)
    {w₀ : W} (hw₀ : (0, w₀) ∈ U) (hw₀' : w₀ ∈ O) (hDpos : 0 < D w₀)
    (h0 : ∀ w, (0, w) ∈ U → H (0, w) = 0)
    (h1 : ∀ w, (0, w) ∈ U → HasDerivAt (fun a => H (a, w)) 0 0)
    (h2 : 0 < deriv (deriv fun a => H (a, w₀)) 0) :
    ∃ (ρ : ℝ) (Ψ : ℝ × W → ℝ), 0 < ρ ∧ ball (0, w₀) ρ ⊆ U ∧
      ContDiffOn ℝ ∞ Ψ (ball (0, w₀) ρ) ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => Ψ (a, w₀)) d 0) ∧
      ∀ q ∈ ball (0, w₀) ρ, (0 < q.1 → 0 < Ψ q) ∧ (q.1 < 0 → Ψ q < 0) ∧ (q.1 = 0 → Ψ q = 0) ∧
        H q = D q.2 * profile (Ψ q) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hU.inter (hO.preimage continuous_snd)) (0, w₀) ⟨hw₀, hw₀'⟩
  set B : Set (ℝ × W) := ball (0, w₀) r
  have hBU : B ⊆ U := fun q hq => (hball hq).1
  have hstar : ∀ q ∈ B, ∀ a ∈ Icc (0 : ℝ) 1, ((a * q.1, q.2) : ℝ × W) ∈ B := fun q hq a ha => by
    simp only [B, mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg ha.1] at hq ⊢
    exact lt_of_le_of_lt (max_le_max (mul_le_of_le_one_left (abs_nonneg _) ha.2) le_rfl) hq
  set M := meanVelocity H
  set φ := meanVelocity M
  have hM : ContDiffOn ℝ ∞ M B := contDiffOn_meanVelocity isOpen_ball hstar (hH.mono hBU)
  have hφ : ContDiffOn ℝ ∞ φ B := contDiffOn_meanVelocity isOpen_ball hstar hM
  have hz : ∀ q ∈ B, ((0, q.2) : ℝ × W) ∈ B := fun q hq => by
    simpa using hstar q hq 0 (left_mem_Icc.2 zero_le_one)
  have hM0 : ∀ w, (0, w) ∈ B → M (0, w) = 0 := fun w hw => by
    rw [show M = meanVelocity H from rfl, meanVelocity_zero]
    exact (hasDerivAt_prodMk_const (hH.contDiffAt (hU.mem_nhds (hBU hw)))).unique (h1 w (hBU hw))
  have hHM : ∀ q ∈ B, H q = q.1 * M q := fun q hq => by
    have := smul_meanVelocity isOpen_ball hstar (hH.mono hBU) hq
    rw [h0 _ (hBU (hz q hq)), sub_zero, smul_eq_mul] at this
    exact this.symm
  have hfac : ∀ q ∈ B, H q = q.1 ^ 2 * φ q := fun q hq => by
    have := smul_meanVelocity isOpen_ball hstar hM hq
    rw [hM0 _ (hz q hq), sub_zero, smul_eq_mul] at this
    rw [hHM q hq, ← this]
    ring
  have hmem : ((0, w₀) : ℝ × W) ∈ B := mem_ball_self hr
  have hφpos : 0 < φ (0, w₀) := by
    have hcont : Continuous fun a : ℝ => ((a, w₀) : ℝ × W) := by fun_prop
    have hmd : ∀ᶠ a in 𝓝 (0 : ℝ), ((a, w₀) : ℝ × W) ∈ B :=
      hcont.continuousAt.eventually (isOpen_ball.mem_nhds hmem)
    set m := fun a => M (a, w₀)
    set m' := fun a => fderiv ℝ M (a, w₀) (1, 0)
    have hm : ∀ a, ((a, w₀) : ℝ × W) ∈ B → HasDerivAt m (m' a) a := fun a ha =>
      hasDerivAt_prodMk_const (hM.contDiffAt (isOpen_ball.mem_nhds ha))
    have hm' : HasDerivAt m' (deriv m' 0) 0 := by
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × W => fderiv ℝ M q (1, 0)) (0, w₀) :=
        ((hM.fderiv_of_isOpen isOpen_ball le_rfl).contDiffAt (isOpen_ball.mem_nhds hmem)).clm_apply
          contDiffAt_const
      exact (hasDerivAt_prodMk_const hd).differentiableAt.hasDerivAt
    have he : deriv (fun a => H (a, w₀)) =ᶠ[𝓝 0] fun a => m a + a * m' a := by
      filter_upwards [hmd.eventually_nhds] with a ha
      have hd : HasDerivAt (fun t => t * m t) (m a + a * m' a) a :=
        ((hasDerivAt_id a).fun_mul (hm a ha.self_of_nhds)).congr_deriv (by simp)
      rw [← hd.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [ha] with t ht using hHM (t, w₀) ht
    have hd2 : HasDerivAt (fun a => m a + a * m' a) (2 * m' 0) 0 :=
      ((hm 0 hmem).fun_add ((hasDerivAt_id (0 : ℝ)).fun_mul hm')).congr_deriv (by simp; ring)
    rw [he.deriv_eq, hd2.deriv] at h2
    rw [show φ = meanVelocity M from rfl, meanVelocity_zero]
    linarith
  have hcq : ContinuousAt (fun q : ℝ × W => q.1 ^ 2 * φ q) (0, w₀) :=
    (continuous_fst.pow 2).continuousAt.mul
      (hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem))
  have hcd : ContinuousAt (fun q : ℝ × W => D q.2) (0, w₀) :=
    (hD.continuousOn.continuousAt (hO.mem_nhds hw₀')).comp_of_eq continuous_snd.continuousAt rfl
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds hmem)
    (((hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)).eventually_const_lt hφpos).and
      ((hcd.sub hcq).eventually_const_lt
        (show (0 : ℝ) < D w₀ - (0 : ℝ) ^ 2 * φ (0, w₀) by simpa using hDpos))))
  refine ⟨ρ, fun q => q.1 * √(φ q / (D q.2 - q.1 ^ 2 * φ q)), hρ,
    fun q hq => hBU (hρball hq).1, fun q hq => ?_, ⟨√(φ (0, w₀) / D w₀),
    Real.sqrt_pos.2 (div_pos hφpos hDpos), ?_⟩, fun q hq => ?_⟩
  · obtain ⟨hqB, hp, hd⟩ := hρball hq
    have hφq := hφ.contDiffAt (isOpen_ball.mem_nhds hqB)
    have hDq : ContDiffAt ℝ ∞ (fun q : ℝ × W => D q.2) q :=
      ContDiffAt.comp q (hD.contDiffAt (hO.mem_nhds (hball hqB).2)) contDiffAt_snd
    exact (contDiffAt_fst.mul ((hφq.div (hDq.sub ((contDiffAt_fst.pow 2).mul hφq)) hd.ne').sqrt
      (div_pos hp hd).ne')).contDiffWithinAt
  · have hφ0 : ContDiffAt ℝ ∞ (fun a : ℝ => φ (a, w₀)) 0 :=
      (hφ.contDiffAt (isOpen_ball.mem_nhds hmem)).comp (f := fun a : ℝ => (a, w₀)) (0 : ℝ)
        (contDiffAt_id.prodMk contDiffAt_const)
    have hc : ContDiffAt ℝ ∞ (fun a : ℝ => √(φ (a, w₀) / (D w₀ - a ^ 2 * φ (a, w₀)))) 0 := by
      refine (hφ0.div (contDiffAt_const.sub ((contDiffAt_id.pow 2).mul hφ0)) ?_).sqrt ?_
      · simpa using hDpos.ne'
      · simpa using (div_pos hφpos hDpos).ne'
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hc.differentiableAt (by simp)).hasDerivAt
  · obtain ⟨hqB, hp, hd⟩ := hρball hq
    have hs : 0 < √(φ q / (D q.2 - q.1 ^ 2 * φ q)) := Real.sqrt_pos.2 (div_pos hp hd)
    refine ⟨fun h => mul_pos h hs, fun h => mul_neg_of_neg_of_pos h hs,
      fun h => by simp [h], ?_⟩
    have hd' : 0 < D q.2 - q.1 ^ 2 * φ q := hd
    rw [hfac q hqB, profile, mul_pow, Real.sq_sqrt (div_pos hp hd').le]
    field_simp
    ring

end TangleGeneral.Generation

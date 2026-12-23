import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Assembly
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.Boxes
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.RateBounded
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.SaddleIntegral

/-!
# The asymptotics of the lattice sum at a dominating saddle

The lattice sum is the sum over the cells of high real rate in the square and in its two
translates, up to an exponentially smaller rest.  The translates are exponentially small, and the
square gives the integral through the saddle.

## Main results

* `WRT.FigureEightAsymptotics.hasLatticeAsymptotic_of_dominance`: the asymptotics.
-/

noncomputable section

open Complex Filter Topology Asymptotics MeasureTheory Metric Set
open VolumeConjecture.Expansion
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- Over the positive part of the collar the summand of the box is that of the square. -/
theorem boxSummand_eq {r : ℕ} (hr : 32 ≤ r) (p : ℤ) {u : Fin 2 → ℂ}
    (hu : ∀ i, 2 * π * (u i).re ∈ Ioo 0 (π / 2)) :
    boxSummand p r 0 0 0 u = boxPhase p r 0 0 (2 * π * u 0) (2 * π * u 1) *
      factor r (2 * π * u 0) * factor r (2 * π * u 1) := by
  have hre : ∀ i, (2 * (π : ℂ) * u i).re = 2 * π * (u i).re := fun i => by simp
  have hf : ∀ i, factorExt r (2 * π * u i) = factor r (2 * π * u i) := fun i => by
    refine factorExt_eq_factor hr ⟨?_, ?_⟩ ?_ <;> rw [hre] <;>
      linarith [(hu i).1, (hu i).2, Real.pi_pos]
  simp only [boxSummand, boxAngle, Prod.fst_zero, Prod.snd_zero, ofReal_zero, zero_div, add_zero,
    hf]
  ring

/-- An error of smaller exponential rate is `O(1/r)` relative to `γ exp (r Φ / 4π)`. -/
theorem isBigO_div_exp {l : Filter ℕ} (hl : l ≤ atTop) {f : ℕ → ℂ} {γ Φ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : f =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε))) :
    (fun r : ℕ => f r / (γ * cexp (r * Φ / (4 * π)))) =O[l] fun r : ℕ => (r : ℝ)⁻¹ := by
  have hd : (fun r : ℕ => ((γ * cexp (r * Φ / (4 * π))))⁻¹) =O[l]
      fun r : ℕ => (Real.exp (r / (4 * π) * Φ.re))⁻¹ := by
    refine IsBigO.of_bound ‖γ⁻¹‖ (Eventually.of_forall fun r => le_of_eq ?_)
    rw [mul_inv, norm_mul, norm_inv (cexp _), norm_exp, norm_inv (Real.exp _), Real.norm_eq_abs,
      Real.abs_exp]
    congr 3
    rw [show (r : ℂ) * Φ / (4 * π) = (((r : ℝ) / (4 * π) : ℝ) : ℂ) * Φ by push_cast; ring,
      re_ofReal_mul]
  refine ((hf.mul hd).congr_left fun r => (div_eq_mul_inv _ _).symm).trans ?_
  have hp := (isBigO_pow_mul_exp_neg (show 0 < ε / (4 * π) by positivity) 0 1).mono hl
  refine IsBigO.congr' hp (Eventually.of_forall fun r => ?_)
    (Eventually.of_forall fun r => by simp)
  simp only [pow_zero, one_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  field_simp
  ring

variable {p : ℤ} {α₀ β₀ : ℂ} {ρ θ : ℝ}

/-- **The asymptotics of the lattice sum at a dominating saddle.** -/
theorem hasLatticeAsymptotic_of_dominance (hp : 5 ≤ p) (h : IsSaddle p α₀ β₀)
    (hd : Dominance p α₀ β₀ ρ θ) : HasLatticeAsymptotic p (potential p α₀ β₀) := by
  set l : Filter ℕ := atTop ⊓ 𝓟 (Set.ofPred fun r : ℕ => Odd r)
  have hl : l ≤ atTop := inf_le_left
  set Φ := potential p α₀ β₀
  set x₀ : ℝ × ℝ := (α₀.re, β₀.re)
  set v : ℝ × ℝ := (α₀.im, β₀.im)
  have hρ := hd.collar_mem
  have hc := continuousOn_envelope_box hρ.2.le
  set T := boxCells ρ θ
  have hTl : ∀ᶠ r in l, ∀ k, k ∈ T r ↔
      scale (cellCenter r k) ∈ box ρ ∧ θ ≤ realRate (scale (cellCenter r k)) :=
    ((eventually_gt_atTop 0).mono fun r hr k => mem_boxCells hr hρ).filter_mono hl
  obtain ⟨k, l₁, v₁, hs₁⟩ := hd.translated 1 (Or.inl rfl)
  obtain ⟨k', l₂, v₂, hs₂⟩ := hd.translated (-1) (Or.inr rfl)
  have hsq : x₀ ∈ interior (box ρ) := by
    rw [box, interior_prod_eq, interior_Icc]
    obtain ⟨h1, h2⟩ := h.re_mem_left
    obtain ⟨h3, h4⟩ := h.re_mem_right
    exact ⟨⟨by linarith [hρ.1], by linarith [hρ.1]⟩, by linarith [hρ.1], by linarith [hρ.1]⟩
  obtain ⟨ς, hθς, hςΦ⟩ := exists_between hd.threshold_lt
  obtain ⟨c, c', hc1, hc1', hrest⟩ :=
    exists_isBigO_latticeSum_sub (p := p) hρ hd.outside hd.corner hθς k l₁ k' l₂
  -- the translates
  obtain ⟨ε₁, hε₁, hO₁⟩ := exists_isBigO_sum hl hc hd.edge hs₁
    (isRateBounded_boxSummand p hρ π _ (-π, 0) hl) hTl
  obtain ⟨ε₂, hε₂, hO₂⟩ := exists_isBigO_sum hl hc hd.edge hs₂
    (isRateBounded_boxSummand p hρ (-π) _ (0, -π) hl) hTl
  have hbdd : ∀ {a : ℕ → ℂ}, (∀ r, ‖a r‖ ≤ 1) → a =O[l] fun _ => (1 : ℝ) := fun {a} ha =>
    IsBigO.of_bound 1 (Eventually.of_forall fun r => by simpa using ha r)
  -- the square
  obtain ⟨γ, hγ, hint⟩ := exists_isBigO_saddle_integral hp h
  have hmain := exists_isBigO_sum_sub_integral hl hc hd.edge hsq hd.saddle_mem hd.main
    (isRateBounded_boxSummand p hρ 0 0 0 hl) hTl
  have hnhds : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall (unscale x₀) R, ∀ i,
      2 * π * x i ∈ Ioo 0 (π / 2) := by
    have hev : ∀ᶠ x in 𝓝 (unscale x₀), ∀ i, 2 * π * x i ∈ Ioo 0 (π / 2) := by
      refine eventually_all.2 fun i => (continuous_const.mul (continuous_apply i)).continuousAt
        |>.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      obtain ⟨e₀, e₁⟩ : 2 * π * unscale x₀ 0 = α₀.re ∧ 2 * π * unscale x₀ 1 = β₀.re := by
        simpa [scale, x₀] using scale_unscale x₀
      fin_cases i
      · exact mem_of_eq_of_mem e₀ h.re_mem_left
      · exact mem_of_eq_of_mem e₁ h.re_mem_right
    obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR x hx
    exact hball ((mem_closedBall.1 hx).trans_lt hR.2)
  obtain ⟨R, ⟨ε₀, hε₀, hO₀⟩, hIR, hR⟩ := (hmain.and (hint.and hnhds)).exists
  set I₀ : ℕ → ℂ := fun r =>
    (r : ℂ) ^ 2 * ∫ x in closedBall (unscale x₀) R,
      boxSummand p r 0 0 0 (complexPoint x (unscale v))
  have hI : (fun r : ℕ => I₀ r / (γ * cexp (r * Φ / (4 * π))) - 1) =O[l]
      fun r : ℕ => (r : ℝ)⁻¹ := by
    refine (hIR.mono hl).congr' ?_ .rfl
    filter_upwards [(eventually_ge_atTop 32).filter_mono hl] with r hr
    simp only [I₀]
    rw [mul_div_right_comm (r : ℂ) Φ, setIntegral_congr_fun measurableSet_closedBall fun x hx =>
      boxSummand_eq hr p (u := complexPoint x (unscale v)) fun i => by simpa using hR x hx i]
  set S₀ : ℕ → ℂ := fun r =>
    ∑ j ∈ T r, boxSummand p r 0 0 0 (complexPoint (cellCenter r j) 0)
  set S₁ : ℕ → ℂ := fun r => ∑ j ∈ T r, boxSummand p r π
    (-(p * π / 2) + 2 * π + 4 * π * k, p * π / 2 + 4 * π * l₁) (-π, 0)
    (complexPoint (cellCenter r j) 0)
  set S₂ : ℕ → ℂ := fun r => ∑ j ∈ T r, boxSummand p r (-π)
    (p * π / 2 + 4 * π * k', -(p * π / 2) + 2 * π + 4 * π * l₂) (0, -π)
    (complexPoint (cellCenter r j) 0)
  have h₀ : (fun r => S₀ r - I₀ r) =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε₀)) := hO₀
  have h₁ : S₁ =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε₁)) :=
    hO₁.congr_left fun r => Finset.sum_congr rfl fun j _ => by
      congr 2 <;> push_cast <;> ring
  have h₂ : S₂ =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε₂)) :=
    hO₂.congr_left fun r => Finset.sum_congr rfl fun j _ => by
      congr 2 <;> push_cast <;> ring
  have e₁ : (fun r => c r * S₁ r) =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε₁)) :=
    ((hbdd hc1).mul h₁).congr_right fun r => one_mul _
  have e₂ : (fun r => c' r * S₂ r) =O[l] fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - ε₂)) :=
    ((hbdd hc1').mul h₂).congr_right fun r => one_mul _
  have e₃ : (fun r : ℕ => latticeSum p r - (S₀ r + c r * S₁ r + c' r * S₂ r)) =O[l]
      fun r : ℕ => Real.exp (r / (4 * π) * (Φ.re - (Φ.re - ς))) :=
    hrest.congr_right fun r => by rw [sub_sub_cancel]
  refine ⟨γ, hγ, ((((isBigO_div_exp (γ := γ) hl (sub_pos.2 hςΦ) e₃).add
    (isBigO_div_exp (γ := γ) hl hε₁ e₁)).add (isBigO_div_exp (γ := γ) hl hε₂ e₂)).add
    (isBigO_div_exp (γ := γ) hl hε₀ h₀)).add hI |>.congr_left fun r => ?_⟩
  ring

end WRT.FigureEightAsymptotics

end

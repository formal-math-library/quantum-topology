import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The two curves across the first hole

Every vertical half-plane from the centre of the first hole that points away from the other
holes meets only two boundary circles of the standard handlebody, that of the hole and the rim.
So it cuts the surface in a closed curve, and turning it carries the curve across the first hole
on one side of the axis to the one on the other side.

## Main results

* `Canon.StandardSurface.isIsotopic_arcCurve_sides`: the two curves are isotopic.
-/

noncomputable section

open Set Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ} {α : ℝ}

variable (g) in
/-- The distance from the centre of the first hole to the rim in a direction. -/
def turnRim (α : ℝ) : ℝ := √((3 * (g : ℝ) + 2) ^ 2 - 9 * Real.sin α ^ 2) - 3 * Real.cos α

variable (g) in
/-- The distance from the centre at a parameter of the section in a direction. -/
def turnDist (α t : ℝ) : ℝ :=
  (1 + turnRim g α) / 2 + (turnRim g α - 1) / 2 * Real.cos (2 * Real.pi * t)

variable (g) in
/-- The stretch of the heights at a distance from the centre in a direction. -/
def turnStretch (α r : ℝ) : ℝ :=
  (r + 1) * (r + turnRim g α + 6 * Real.cos α) *
    (collarRatio (r ^ 2 - 1) *
      collarRatio ((3 * (g : ℝ) + 2) ^ 2 - (r ^ 2 + 6 * r * Real.cos α + 9))) / edge

variable (g) in
/-- The point of space at a parameter of the section in a direction. -/
def turnPoint (α t : ℝ) : Space :=
  !₂[3 + turnDist g α t * Real.cos α, turnDist g α t * Real.sin α,
    (turnRim g α - 1) / 2 * Real.sin (2 * Real.pi * t) * √(turnStretch g α (turnDist g α t))]

/-- In a direction away from the other holes the rim is beyond the hole, and the other point of
the rim on the line is behind the centre. -/
theorem turnRim_spec (hg : 0 < g) (hα : Real.cos α ≤ 0) :
    1 < turnRim g α ∧ 0 < turnRim g α + 6 * Real.cos α ∧
      0 < (3 * (g : ℝ) + 2) ^ 2 - 9 * Real.sin α ^ 2 := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : 16 ≤ (3 * (g : ℝ) + 2) ^ 2 - 9 * Real.sin α ^ 2 := by
    nlinarith [Real.sin_sq_le_one α]
  have h4 : 4 ≤ √((3 * (g : ℝ) + 2) ^ 2 - 9 * Real.sin α ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have := Real.neg_one_le_cos α
  exact ⟨by unfold turnRim; linarith, by unfold turnRim; linarith, by linarith⟩

/-- Where the section is. -/
theorem turnDist_spec (hg : 0 < g) (hα : Real.cos α ≤ 0) (t : ℝ) :
    1 ≤ turnDist g α t ∧ 0 < turnStretch g α (turnDist g α t) := by
  obtain ⟨h1, h2, -⟩ := turnRim_spec hg hα
  have hr : 1 ≤ turnDist g α t := by
    unfold turnDist; nlinarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  exact ⟨hr, div_pos (mul_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (collarRatio_spec.2.1 _) (collarRatio_spec.2.1 _))) edge_pos⟩

/-- The section lies on the surface. -/
theorem rounded_turnPoint (hg : 0 < g) (hα : Real.cos α ≤ 0) (t : ℝ) :
    rounded g (turnPoint g α t) = 0 := by
  obtain ⟨-, -, hB⟩ := turnRim_spec hg hα
  obtain ⟨hr, hS⟩ := turnDist_spec hg hα t
  set r := turnDist g α t with hrdef
  have hk : turnPoint g α t 0 = 3 + r * Real.cos α ∧ turnPoint g α t 1 = r * Real.sin α := by
    simp [turnPoint, hrdef]
  have hfar : ∀ l : Fin g, l ≠ ⟨0, hg⟩ → 1 / 2 ≤ factor g (some l) (turnPoint g α t) :=
    fun l hl => by
    have h1 : (1 : ℝ) ≤ (l : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e => hl (Fin.ext e)
    simp only [factor, hk.1, hk.2]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hr) hα,
      sq_nonneg (r * Real.sin α)]
  have e1 : factor g (some ⟨0, hg⟩) (turnPoint g α t) = r ^ 2 - 1 := by
    simp only [factor, hk.1, hk.2]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α
  have e2 : factor g none (turnPoint g α t) =
      (3 * (g : ℝ) + 2) ^ 2 - (r ^ 2 + 6 * r * Real.cos α + 9) := by
    simp only [factor, hk.1, hk.2]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq α
  have e3 : (3 * (g : ℝ) + 2) ^ 2 - (r ^ 2 + 6 * r * Real.cos α + 9) =
      (turnRim g α - r) * (r + turnRim g α + 6 * Real.cos α) := by
    have hs := Real.sq_sqrt hB.le
    unfold turnRim
    linear_combination -hs + 9 * Real.sin_sq_add_cos_sq α
  have e4 : (r - 1) * (turnRim g α - r) =
      ((turnRim g α - 1) / 2) ^ 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
    rw [hrdef, turnDist]
    linear_combination -((turnRim g α - 1) / 2) ^ 2 *
      Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hz : turnPoint g α t 2 ^ 2 =
      ((turnRim g α - 1) / 2) ^ 2 * Real.sin (2 * Real.pi * t) ^ 2 * turnStretch g α r := by
    simp [turnPoint, mul_pow, ← hrdef, Real.sq_sqrt hS.le]
  rw [rounded, profile_eq_collar_mul ⟨0, hg⟩ hfar, hz, e1, e2, ← collarRatio_spec.2.2,
    ← collarRatio_spec.2.2, turnStretch, ← e4, ← mul_div_assoc, div_sub_div_same, e3,
    div_eq_zero_iff]
  exact .inl (by ring)

/-- The sections depend smoothly on the direction and the parameter. -/
theorem contDiff_turnPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a t : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t) (hg : 0 < g) (h : ∀ u, Real.cos (a u) ≤ 0) :
    ContDiff ℝ ∞ fun u => turnPoint g (a u) (t u) := by
  have hK := collarRatio_spec.1
  have hc : ContDiff ℝ ∞ fun u => Real.cos (a u) := ha.cos
  have hs : ContDiff ℝ ∞ fun u => Real.sin (a u) := ha.sin
  have hR : ContDiff ℝ ∞ fun u => turnRim g (a u) :=
    ((contDiff_const.sub (contDiff_const.mul (hs.pow 2))).sqrt
      fun u => (turnRim_spec hg (h u)).2.2.ne').sub (contDiff_const.mul hc)
  have hr : ContDiff ℝ ∞ fun u => turnDist g (a u) (t u) :=
    ((contDiff_const.add hR).div_const _).add
      (((hR.sub contDiff_const).div_const _).mul (contDiff_const.mul ht).cos)
  have hS : ContDiff ℝ ∞ fun u => turnStretch g (a u) (turnDist g (a u) (t u)) :=
    (((hr.add contDiff_const).mul ((hr.add hR).add (contDiff_const.mul hc))).mul
      ((hK.comp ((hr.pow 2).sub contDiff_const)).mul (hK.comp (contDiff_const.sub
        (((hr.pow 2).add ((contDiff_const.mul hr).mul hc)).add contDiff_const))))).div_const _
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [turnPoint] using contDiff_const.add (hr.mul hc)
  · simpa [turnPoint] using hr.mul hs
  · simpa [turnPoint] using (((hR.sub contDiff_const).div_const _).mul
      (contDiff_const.mul ht).sin).mul (hS.sqrt fun u => (turnDist_spec hg (h u) (t u)).2.ne')

/-- The section in a direction is a simple closed curve. -/
theorem exists_turnCurve (hg : 0 < g) (hα : Real.cos α ≤ 0) :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), ∀ t, incl (γ t) = turnPoint g α t := by
  have hR : turnRim g α - 1 ≠ 0 := (sub_pos.2 (turnRim_spec hg hα).1).ne'
  have hc : ContDiff ℝ ∞ fun t => turnPoint g α t :=
    contDiff_turnPoint contDiff_const contDiff_id hg fun _ => hα
  have hdist : ∀ t, (turnPoint g α t 0 - 3) * Real.cos α + turnPoint g α t 1 * Real.sin α =
      turnDist g α t := fun t => by
    simp [turnPoint]
    linear_combination turnDist g α t * Real.sin_sq_add_cos_sq α
  refine exists_simpleClosedCurve_of_incl hc (rounded_turnPoint hg hα)
    (fun t => by simp [turnPoint, turnDist, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun s t e => ?_) fun t ht => ?_
  · have hd := hdist s
    rw [e, hdist t] at hd
    have hcs : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      simp only [turnDist, add_right_inj] at hd
      exact (mul_left_cancel₀ (div_ne_zero hR two_ne_zero) hd).symm
    have hz : turnPoint g α s 2 = turnPoint g α t 2 := by rw [e]
    simp [turnPoint, hd, hR, (Real.sqrt_pos.2 (turnDist_spec hg hα s).2).ne'] at hz
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcs hz)
    exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩
  · have hd := (hc.differentiable (by simp) t).hasDerivAt
    rw [ht] at hd
    have hp : ∀ i : Fin 3, HasDerivAt (fun u => turnPoint g α u i) 0 t := fun i =>
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd |>.congr_deriv
        (by simp)
    have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hr := (((hl.cos).const_mul ((turnRim g α - 1) / 2)).const_add
      ((1 + turnRim g α) / 2)).unique ((((hp 0).sub_const 3).mul_const (Real.cos α)).add
        ((hp 1).mul_const (Real.sin α)) |>.congr_of_eventuallyEq
          (.of_forall fun u => (hdist u).symm))
    simp [hR, Real.pi_ne_zero] at hr
    have hw : DifferentiableAt ℝ (fun u => √(turnStretch g α (turnDist g α u))) t := by
      refine DifferentiableAt.sqrt ?_ (turnDist_spec hg hα t).2.ne'
      have := collarRatio_spec.1.differentiable (by simp)
      unfold turnStretch turnDist
      fun_prop
    have h2 := (hp 2).unique (((hl.sin.const_mul ((turnRim g α - 1) / 2)).mul
      hw.hasDerivAt).congr_of_eventuallyEq (.of_forall fun u => by simp [turnPoint]))
    simp [hr, hR, Real.pi_ne_zero, (Real.sqrt_pos.2 (turnDist_spec hg hα t).2).ne'] at h2
    simpa [hr, h2] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)

/-- The section in a direction along the second axis is a curve across the first hole. -/
theorem turnPoint_eq_arcCurve (hg : 0 < g) {s : Bool} (hc : Real.cos α = 0)
    (hs : Real.sin α = sign s) (t : ℝ) : turnPoint g α t = incl (arcCurve g s hg t) := by
  show _ = incl (arcBand g 0 s (t, 0))
  rw [incl_arcBand hg]
  have hx : arcAbscissa 0 0 = 3 := by simp [arcAbscissa, holeAbscissa]
  have hR : turnRim g α = rim g 3 := by
    simp [turnRim, rim, hc, hs]; norm_num
  have hH : holeEdge 0 3 = 1 := by simp [holeEdge, holeAbscissa]
  have hd : turnDist g α t = (arcPlane g 0 (t, 0)).2 := by
    simp [turnDist, arcPlane, arcMiddle, arcRadius, hR, hx, hH]
  have hS : turnStretch g α (arcPlane g 0 (t, 0)).2 = arcStretch g 0 (arcPlane g 0 (t, 0)) := by
    have h3 : (arcPlane g 0 (t, 0)).1 = 3 := hx
    simp [turnStretch, arcStretch, hR, hc, h3, hH, holeAbscissa]
    ring_nf
  ext i
  fin_cases i
  · simp [turnPoint, arcPoint, hc, arcPlane, hx]
  · simp [turnPoint, arcPoint, hs, hd, mul_comm]
  · simp [turnPoint, arcPoint, hd, hS, hR, arcRadius, hx, hH]

/-- The curves across the first hole on the two sides of the axis are isotopic. -/
theorem isIsotopic_arcCurve_sides (hg : 0 < g) :
    (arcCurve g true hg).IsIsotopic (arcCurve g false hg) := by
  let a : ℝ → ℝ := fun s => Real.pi / 2 + Real.pi * Real.smoothTransition s
  have ha : ∀ s, Real.cos (a s) ≤ 0 := fun s => by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> dsimp only [a]
    · nlinarith [Real.pi_pos, Real.smoothTransition.nonneg s]
    · nlinarith [Real.pi_pos, Real.smoothTransition.le_one s]
  choose Φ hΦ using fun s => exists_turnCurve hg (ha s)
  refine ⟨Φ, ?_, funext fun t => isEmbedding_incl.injective ?_,
    congrArg Set.range (funext fun t => isEmbedding_incl.injective ?_)⟩
  · refine contMDiff_of_incl ?_
    rw [show incl ∘ (fun p : ℝ × ℝ => Φ p.1 p.2) = fun p : ℝ × ℝ => turnPoint g (a p.1) p.2 from
      funext fun p => hΦ p.1 p.2, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_turnPoint (contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))) contDiff_snd hg fun p =>
        ha p.1).contMDiff
  · exact (hΦ 0 t).trans (turnPoint_eq_arcCurve hg (by simp [a]) (by simp [a, sign]) t)
  · exact (hΦ 1 t).trans (turnPoint_eq_arcCurve hg (by simp [a]) (by simp [a, sign]) t)

end Canon.StandardSurface

end

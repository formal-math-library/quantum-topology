import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs

/-!
# Reparametrised and halved discs

A loop running once round the unit circle extends to a homeomorphism of the plane that preserves
norms. The diameter cuts the disc into two halves, each parametrised by the disc.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real unitInterval

namespace Canon

/-- A loop which runs once round the unit circle is the restriction of a norm preserving
homeomorphism of the plane. -/
theorem exists_radial_extension {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1) (hi : InjOn γ (Ico 0 1)) (hend : γ 1 = γ 0) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ x, ‖R x‖ = ‖x‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, R (Circle.exp (2 * π * t)) = γ t := by
  let p : Path (⟨γ 0, mem_sphere_zero_iff_norm.2 (hn 0 (left_mem_Icc.2 zero_le_one))⟩ : Circle)
      ⟨γ 0, mem_sphere_zero_iff_norm.2 (hn 0 (left_mem_Icc.2 zero_le_one))⟩ :=
    { toFun := fun t => ⟨γ t, mem_sphere_zero_iff_norm.2 (hn t t.2)⟩
      continuous_toFun := (hc.comp_continuous continuous_subtype_val fun t => t.2).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa using hend) }
  have hp : ∀ t : I, (p.circleCurve (Circle.exp (2 * π * t)) : ℂ) = γ t := fun t => by
    rw [p.circleCurve_exp t]
    rfl
  have hinj : Injective p.circleCurve := by
    intro z w h
    obtain ⟨x, hx, rfl⟩ := exists_exp_pi_mul_eq z
    obtain ⟨y, hy, rfl⟩ := exists_exp_pi_mul_eq w
    have e : ∀ x : ℝ, π * x = 2 * π * (x / 2) := fun x => by ring
    have h' := congrArg (Subtype.val : Circle → ℂ) h
    rw [e x, e y] at h'
    rw [hp ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩,
      hp ⟨y / 2, by linarith [hy.1], by linarith [hy.2]⟩] at h'
    have := hi ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h'
    rw [show x = y by linarith]
  let H : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective p.circleCurve
      ⟨hinj, surjective_of_injective_circle p.circleCurve.continuous hinj⟩) p.circleCurve.continuous
  let c : sphere (0 : ℂ) 1 ≃ₜ Circle :=
    { toFun := fun y => ⟨y, y.2⟩
      invFun := fun z => ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨radialHomeomorph ((c.trans H).trans c.symm), fun x => norm_radialHomeomorph _ x,
    fun t ht => ?_⟩
  exact (radialHomeomorph_coe ((c.trans H).trans c.symm)
    ⟨Circle.exp (2 * π * t), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩).trans (hp ⟨t, ht⟩)

/-- The image of the closed disc under a norm preserving homeomorphism is the closed disc, and
likewise for the open disc and the circle. -/
lemma image_ball_of_norm_eq {R : ℂ ≃ₜ ℂ} (h : ∀ x, ‖R x‖ = ‖x‖) :
    R '' ball 0 1 = ball 0 1 ∧ R '' sphere 0 1 = sphere 0 1 ∧
      R '' closedBall 0 1 = closedBall 0 1 := by
  have h' : ∀ x, ‖R.symm x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← R.apply_symm_apply x]
    exact (h _).symm
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [R.image_eq_preimage_symm]
    ext x
    simp [h']

/-- The two halves of the disc, each parametrised by the disc so that the first half of the circle
runs along the diameter from `1` to `-1` and the second along the half circle back to `1`: above
for the first map, below for the second. -/
theorem exists_halves :
    ∃ P₁ P₂ : ℂ → ℂ,
      (ContinuousOn P₁ (closedBall 0 1) ∧ InjOn P₁ (closedBall 0 1) ∧
        MapsTo P₁ (ball 0 1) (ball 0 1)) ∧
      (ContinuousOn P₂ (closedBall 0 1) ∧ InjOn P₂ (closedBall 0 1) ∧
        MapsTo P₂ (ball 0 1) (ball 0 1)) ∧
      P₁ '' closedBall 0 1 ∪ P₂ '' closedBall 0 1 = closedBall 0 1 ∧
      P₁ '' closedBall 0 1 ∩ P₂ '' closedBall 0 1 ⊆
        (fun s : ℝ => (1 : ℂ) - 2 * s) '' Icc 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (P₁ (Circle.exp (π * s)) = 1 - 2 * s ∧ P₂ (Circle.exp (π * s)) = 1 - 2 * s) ∧
        P₁ (Circle.exp (π * (1 + s))) = Circle.exp (π * (1 - s)) ∧
        P₂ (Circle.exp (π * (1 + s))) = Circle.exp (π * (1 + s)) := by
  have hu : IsDiscArc fun s : ℝ => (1 : ℂ) - 2 * s := by
    refine ⟨Continuous.continuousOn (by fun_prop), fun s _ t _ h => ?_, by simp, by norm_num,
      fun s hs => ?_⟩
    · simpa using congrArg Complex.re h
    · rw [mem_ball_zero_iff, show (1 : ℂ) - 2 * s = ((1 - 2 * s : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
  obtain ⟨P₁, P₂, ⟨hc₁, hi₁, hS₁⟩, ⟨hc₂, hi₂, hS₂⟩, hK, hI, hb₁, hb₂⟩ :=
    exists_sides hu (α := 0) (β := π) Real.pi_pos (by linarith [Real.pi_pos]) (by simp)
      (by norm_num [Complex.exp_pi_mul_I])
  refine ⟨P₁, P₂, ⟨hc₁, hi₁, hb₁⟩, ⟨hc₂, hi₂, hb₂⟩, hK, hI, fun s hs => ?_⟩
  have hs₀ : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
  have hs₁ : 1 + s ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have a₀ : ∀ b, (1 : ℂ) - 2 * ((1 : ℝ) : ℂ) = circularArc π b 0 := fun b => by
    norm_num [circularArc, Complex.exp_pi_mul_I]
  have a₁ : circularArc π 0 1 = (1 : ℂ) - 2 * ((0 : ℝ) : ℂ) := by simp [circularArc]
  have a₂ : circularArc π (0 + 2 * π) 1 = (1 : ℂ) - 2 * ((0 : ℝ) : ℂ) := by
    simp [circularArc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hS₁, joinCurve_exp (a₀ _) a₁ hs₀]; simp [joinArcs, hs.2]
  · rw [hS₂, joinCurve_exp (a₀ _) a₂ hs₀]; simp [joinArcs, hs.2]
  · rw [hS₁, joinCurve_exp (a₀ _) a₁ hs₁, joinArcs_one_add (a₀ _) hs.1, circularArc]
    congr 2; ring
  · rw [hS₂, joinCurve_exp (a₀ _) a₂ hs₁, joinArcs_one_add (a₀ _) hs.1, circularArc]
    congr 2; ring

end Canon

end

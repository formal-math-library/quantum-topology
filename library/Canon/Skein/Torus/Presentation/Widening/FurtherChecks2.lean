import Canon.Skein.Torus.Presentation


noncomputable section

namespace TorusPresentation.FurtherChecks2

theorem exp_lift_increment (n : ℤ) (g : ℝ → ℝ) (hg : Continuous g)
    (hlift : ∀ t, Circle.exp (g t) = Circle.exp t ^ n) (t : ℝ) :
    g (t + 2 * Real.pi) - g t = 2 * Real.pi * n := by
  have hm : ∀ s, ∃ m : ℤ, g s = n * s + m * (2 * Real.pi) := fun s =>
    Circle.exp_eq_exp.1 ((hlift s).trans (Circle.exp_intCast_mul s n).symm)
  choose k hk using hm
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have e : ((↑) : ℤ → ℝ) ∘ k = fun s => (g s - n * s) / (2 * Real.pi) := by
      funext s
      rw [Function.comp_apply, hk s, add_sub_cancel_left, mul_div_assoc, div_self hpi,
        mul_one]
    rw [e]
    fun_prop
  have hc : k (t + 2 * Real.pi) = k t := PreconnectedSpace.constant inferInstance hkc
  rw [hk (t + 2 * Real.pi), hk t, hc]
  ring

theorem torusCurve_exp (p q : ℤ) (t : ℝ) :
    torusCurve p q (Circle.exp t) = (Circle.exp (p * t), Circle.exp (q * t)) := by
  rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]
  rfl

theorem torusCurve_winds (p q : ℤ) (g₁ g₂ : ℝ → ℝ) (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (hl₁ : ∀ t, Circle.exp (g₁ t) = (torusCurve p q (Circle.exp t)).1)
    (hl₂ : ∀ t, Circle.exp (g₂ t) = (torusCurve p q (Circle.exp t)).2) (t : ℝ) :
    g₁ (t + 2 * Real.pi) - g₁ t = 2 * Real.pi * p ∧
      g₂ (t + 2 * Real.pi) - g₂ t = 2 * Real.pi * q :=
  ⟨exp_lift_increment p g₁ h₁ hl₁ t, exp_lift_increment q g₂ h₂ hl₂ t⟩

theorem torusCurve_winds_lift (p q : ℤ) (t : ℝ) :
    (∀ s : ℝ, Circle.exp (p * s) = (torusCurve p q (Circle.exp s)).1) ∧
      (∀ s : ℝ, Circle.exp (q * s) = (torusCurve p q (Circle.exp s)).2) ∧
      (p : ℝ) * (t + 2 * Real.pi) - p * t = 2 * Real.pi * p ∧
      (q : ℝ) * (t + 2 * Real.pi) - q * t = 2 * Real.pi * q :=
  ⟨fun s => by rw [torusCurve_exp], fun s => by rw [torusCurve_exp], by ring, by ring⟩

end TorusPresentation.FurtherChecks2

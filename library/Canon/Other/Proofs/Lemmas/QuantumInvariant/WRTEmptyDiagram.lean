import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# The surgery invariants of the empty diagram

The empty diagram presents the 3-sphere; there `θ_p` and `τ_ζ` are `1`, and `⟨·⟩'_r` is the
constant `η'_r`, which is `2 sin (2π/r) / √r` at `A = exp (πi/r)`.
-/

noncomputable section

namespace Canon.LinkDiagram

theorem index_circles_zero : (circles 0).positiveIndex = 0 ∧ (circles 0).negativeIndex = 0 := by
  have := isEmpty_component_circles_zero
  constructor
  · have := sigPos_le_finrank (IntegralForm.realForm (circles 0).doubledLinkingMatrix)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at this
    exact Nat.le_zero.mp this
  · have := sigPos_le_finrank (-IntegralForm.realForm (circles 0).doubledLinkingMatrix)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at this
    exact Nat.le_zero.mp this

theorem thetaValue_circles_zero (p : ℕ) (a : ℂˣ) : (circles 0).thetaValue p a = 1 := by
  simp [thetaValue, kirbyBracket_circles_zero, index_circles_zero.1, index_circles_zero.2]

theorem wrtValue_circles_zero (r : ℕ) (z : ℂˣ) : (circles 0).wrtValue r z = 1 := by
  simp [wrtValue, kirbyJones_circles_zero, index_circles_zero.1, index_circles_zero.2]

theorem so3RTValue_circles_zero (r : ℕ) (a : ℂˣ) :
    (circles 0).so3RTValue r a = so3Eta r a := by
  have h0 : (circles 0).numComponents = 0 := by decide +kernel
  simp [so3RTValue, index_circles_zero.1, index_circles_zero.2, h0, evenKirbyBracket_circles_zero]

/-- At `A = exp (πi/r)` the constant `η'_r` is `2 sin (2π/r) / √r`. -/
theorem so3Eta_of_eq_exp {r : ℕ} {a : ℂˣ} (ha : (a : ℂ) = Complex.exp (Real.pi * Complex.I / r)) :
    so3Eta r a = ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
  have h : Complex.exp (Real.pi * Complex.I / r) ^ 2 -
      (Complex.exp (Real.pi * Complex.I / r) ^ 2)⁻¹ =
        2 * (Real.sin (2 * Real.pi / r) : ℂ) * Complex.I := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [show (2 : ℂ) * (Real.pi * Complex.I / r) = 2 * Real.pi / r * Complex.I by ring, ← neg_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [so3Eta, ha, h, mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]
  push_cast
  rfl

end Canon.LinkDiagram

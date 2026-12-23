/-
The Knizhnik–Zamolodchikov form along a path of configurations.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Knizhnik–Zamolodchikov form along a path

For elements `T_ab` of an algebra over the complex numbers the form
`ω = (2πi)⁻¹ ∑_{a<b} T_ab d log (z_a - z_b)` lives on the space of `n` distinct complex points. Its
pull-back along a path of such points is the coefficient of the equation `I' = ω(γ') I` of the
parallel transport.

## Main definitions

* `Published2.KZ.pathForm T γ`: the pull-back of the form along the path `γ`.
-/

namespace Published2.KZ

/-- The **pull-back of the Knizhnik–Zamolodchikov form** `ω = (2πi)⁻¹ ∑_{a<b} T_ab d log (z_a - z_b)`,
for elements `T_ab` of an algebra over the complex numbers, along the path `γ` of `n` distinct
complex points: its value at the time `s` is that of `ω` on the velocity of the path,
`(2πi)⁻¹ ∑_{a<b} (γ_a'(s) - γ_b'(s)) / (γ_a(s) - γ_b(s)) T_ab`.

See more: cdm-vassiliev-book p.279
See more: cdm-vassiliev-book p.277
Convention: normalised with the factor `(2πi)⁻¹`; any elements `T_ab`, one for each pair `a < b`. Meant for differentiable paths of distinct points. -/
noncomputable def pathForm {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (T : {p : Fin n × Fin n // p.1 < p.2} → A) (γ : ℝ → Fin n → ℂ) (s : ℝ) : A :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ p : {p : Fin n × Fin n // p.1 < p.2},
    ((deriv γ s p.1.1 - deriv γ s p.1.2) / (γ s p.1.1 - γ s p.1.2)) • T p

end Published2.KZ

/-
Quantum modular forms with values in a vector space.
-/
import Canon.QuantumModular.Form
import Mathlib.Analysis.Complex.Basic

/-!
# Vector-valued quantum modular forms

A vector-valued quantum modular form is a function `f` on the rational numbers with values in a
complex vector space, on which a subgroup `Γ` of finite index of `SL₂(ℤ)` acts up to a power of
`cx + d`, and whose failure to be modular is smooth: for every `γ = (a b; c d)` of `Γ` the
difference `f(x) - (cx + d)^(-w) ρ(γ) f(γx)` extends from the rational numbers to a real-analytic
function on the real line without the pole `-d/c` of `γ`.

## Main definitions

* `Published3.QuantumModular.IsVectorQuantumModularForm w Γ ρ f`: the function `f` is a quantum
  modular form of weight `w` on `Γ` with the multiplier `ρ`.
-/

open Matrix QuantumModular

namespace Published3.QuantumModular

/-- The function `f` on the rational numbers, with values in a complex normed space `V`, is a
**vector-valued quantum modular form** of weight `w` on the subgroup `Γ` of `SL₂(ℤ)` with the
multiplier system `ρ`, a map from `Γ` to the linear automorphisms of `V`.

In full: `Γ` has finite index in `SL₂(ℤ)`; with `j(γ, x)` for `(cx + d)^(-w)`, `γ = (a b; c d)`,
where `cx + d < 0` the boundary value at `x` of the principal branch of `(cz + d)^(-w)` from the
lower half-plane, the multiplier satisfies `j(γδ, x) ρ(γδ) = j(γ, δx) j(δ, x) ρ(δ) ρ(γ)` at every
real `x` that is a pole neither of `δ` nor of `γδ`; and for every `γ` in `Γ` there is a function
that is real-analytic on the set of the real numbers `x` with `cx + d ≠ 0`, and whose value at every
rational such `x` is `f x - (cx + d)^(-w) ρ(γ) (f((ax + b)/(cx + d)))`.

See more: Zagier, Quantum modular forms (2010), definition of a quantum modular form
Convention: where `cx + d < 0`, the power `(cx + d)^(-w)` is the boundary value from the lower half-plane, as for Eichler integrals; values in a vector space; `ρ(γ)` itself, not its inverse, multiplies `f(γx)`; as in `QuantumModular.IsQuantumModularForm`, `f` is given on all rationals, `∞` is unused. -/
def IsVectorQuantumModularForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (w : ℝ)
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) (ρ : Γ → V ≃L[ℂ] V) (f : ℚ → V) : Prop :=
  Γ.FiniteIndex ∧
    (∀ γ δ : Γ, ∀ x : ℝ, (δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1 ≠ 0 →
      ((γ * δ).1.1 1 0 : ℝ) * x + (γ * δ).1.1 1 1 ≠ 0 →
      ∀ v : V, automorphyFactor w (γ * δ).1 x • ρ (γ * δ) v =
        (automorphyFactor w γ.1
            (((δ.1.1 0 0 : ℝ) * x + δ.1.1 0 1) / ((δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1)) *
          automorphyFactor w δ.1 x) • ρ δ (ρ γ v)) ∧
    ∀ γ : Γ, ∃ h : ℝ → V,
      AnalyticOnNhd ℝ h {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} ∧
        ∀ x : ℚ, (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 ≠ 0 →
          h x = f x - automorphyFactor w γ.1 x •
            ρ γ (f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)))

end Published3.QuantumModular

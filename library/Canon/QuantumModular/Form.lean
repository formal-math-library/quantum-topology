/-
Quantum modular forms of real weight.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Quantum modular forms

A quantum modular form is a function on the rational numbers, with no continuity of any kind,
whose failure to be modular is smooth: for every `γ = (a b; c d)` of a subgroup of finite index
of `SL₂(ℤ)` the difference `f(x) - v(γ) (cx + d)^(-w) f(γx)` extends from the rational numbers to
a real-analytic function on the real line without the pole `-d/c` of `γ`.  Here `v` is a
multiplier system of weight `w`: the products `v(γ) (cx + d)^(-w)` are multiplicative in `γ`, so
that `f ↦ v(γ) (cx + d)^(-w) f(γx)` is a right action of the group.

For a weight `w` that is no integer the power `(cx + d)^(-w)` has two boundary values on the real
line where `cx + d < 0`.  The one taken here is the boundary value from the lower half-plane, into
which the Eichler integrals of the sources continue across the rational numbers.

## Main definitions

* `QuantumModular.automorphyFactor w γ x`: the power `(cx + d)^(-w)`, from below.
* `QuantumModular.IsQuantumModularForm w Γ v f`: the function `f` is a quantum modular form of
  weight `w` on `Γ` with the multiplier `v`.
-/

open Matrix ComplexConjugate

namespace QuantumModular

/-- The factor `(cx + d)^(-w)` of the weight `w` for the matrix `γ = (a b; c d)` at the real
number `x`: the boundary value at `x`, from the lower half-plane, of the principal branch of
`z ↦ (cz + d)^(-w)`.  Where `cx + d > 0` it is the positive real power.  Where `cx + d < 0` it is
the principal power if `c ≤ 0`, and the complex conjugate of the principal power if `0 < c`, as
`cz + d` then approaches the negative axis from below.  The value at the pole `cx + d = 0` is
not used. -/
noncomputable def automorphyFactor (w : ℝ) (γ : SpecialLinearGroup (Fin 2) ℤ) (x : ℝ) : ℂ :=
  if 0 < γ.1 1 0 then conj ((((γ.1 1 0 : ℝ) * x + γ.1 1 1 : ℝ) : ℂ) ^ (-(w : ℂ)))
  else (((γ.1 1 0 : ℝ) * x + γ.1 1 1 : ℝ) : ℂ) ^ (-(w : ℂ))

/-- The function `f` on the rational numbers is a quantum modular form of weight `w` on the
subgroup `Γ` of `SL₂(ℤ)` with the multiplier system `v`, a map from `Γ` to the complex numbers of
modulus `1`.

In full: `Γ` has finite index in `SL₂(ℤ)`; with `j(γ, x)` for `(cx + d)^(-w)`, `γ = (a b; c d)`,
the multiplier satisfies `v(γδ) j(γδ, x) = v(γ) v(δ) j(γ, δx) j(δ, x)` at every real `x` that is
a pole neither of `δ` nor of `γδ`; and for every `γ` in `Γ` there is a function that is
real-analytic on the set of the real numbers `x` with `cx + d ≠ 0`, and whose value at every
rational such `x` is `f x - v(γ) (cx + d)^(-w) f((ax + b)/(cx + d))`.

See more: Zagier, Quantum modular forms (2010), definition of a quantum modular form
Convention: `v(γ)` itself, not its inverse, times `(cx+d)^(-w)` (branch from the lower half-plane) multiplies `f(γx)`; `v` is a multiplier system, so that this is an action; as for the series of the sources served, the exceptional set is empty (`f` on all rationals) and `∞` is unused. -/
def IsQuantumModularForm (w : ℝ) (Γ : Subgroup (SpecialLinearGroup (Fin 2) ℤ))
    (v : Γ → Circle) (f : ℚ → ℂ) : Prop :=
  Γ.FiniteIndex ∧
    (∀ γ δ : Γ, ∀ x : ℝ, (δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1 ≠ 0 →
      ((γ * δ).1.1 1 0 : ℝ) * x + (γ * δ).1.1 1 1 ≠ 0 →
      (v (γ * δ) : ℂ) * automorphyFactor w (γ * δ).1 x =
        (v γ : ℂ) * v δ *
            automorphyFactor w γ.1
              (((δ.1.1 0 0 : ℝ) * x + δ.1.1 0 1) / ((δ.1.1 1 0 : ℝ) * x + δ.1.1 1 1)) *
          automorphyFactor w δ.1 x) ∧
    ∀ γ : Γ, ∃ h : ℝ → ℂ,
      AnalyticOnNhd ℝ h {x : ℝ | (γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1 ≠ 0} ∧
        ∀ x : ℚ, (γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1 ≠ 0 →
          h x = f x - (v γ : ℂ) * automorphyFactor w γ.1 x *
            f (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1))

end QuantumModular

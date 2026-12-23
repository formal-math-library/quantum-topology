/-
The terms of a polyhomogeneous expansion at a boundary, for functions with complex values.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Terms of polyhomogeneous expansions

In coordinates `(x, y)` with `y > 0` in the interior, the expansion of a field at the boundary
`y = 0` consists of terms `y^γ (log y)^p c(x)`, where `γ` is a complex number, `p` a natural number
and the coefficient `c` a smooth function on the boundary.

## Main definitions

* `Published3.NahmPole.complexTerm γ p c`: the function `y^γ (log y)^p c(x)`.
* `Published3.NahmPole.finiteExpansions U F`: the complex vector space of the finite sums of such
  terms over the open subset `U` of the boundary.
-/

open scoped ContDiff

noncomputable section

namespace Published3.NahmPole

open KapustinWitten

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **term** `y^γ (log y)^p c(x)` of a polyhomogeneous expansion at `y = 0`, for a coefficient
`c` with values in a complex vector space: the power of the normal coordinate `y` with the complex
exponent `γ`, times the power `p` of its logarithm, times a function of the tangential coordinates.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: `y` is the last of the four coordinates; the term is meant for `y > 0`, where `y^γ` is `exp (γ log y)`. -/
def complexTerm (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → F) (z : Coord) : F :=
  ((z 3 : ℂ) ^ γ * (Real.log (z 3) : ℂ) ^ p) • c (Fin.init z)

/-- The complex vector space of the **finite polyhomogeneous sums** over the subset `U` of the
boundary: the functions of `(x, y)`, with `x` in `U` and `y > 0`, that are sums of finitely many
terms `y^γ (log y)^p c(x)` whose coefficients `c` are smooth on `U`.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: `U` is open; these are the finite parts of the expansions of the source, for any exponents; a function is given on `x ∈ U`, `y > 0` only. -/
def finiteExpansions (U : Set (Fin 3 → ℝ)) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Submodule ℂ ({z : Coord // Fin.init z ∈ U ∧ 0 < z 3} → F) :=
  Submodule.span ℂ {f | ∃ (γ : ℂ) (p : ℕ) (c : (Fin 3 → ℝ) → F), ContDiffOn ℝ ∞ c U ∧
    ∀ z, f z = complexTerm γ p c z}

end Published3.NahmPole

end

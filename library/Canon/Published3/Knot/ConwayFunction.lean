import Canon.Alexander.SymmetrizedRoots
import Canon.Diagram.NumberedDiagram
import Canon.LinkPoly.ConwayPotential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Alexander–Conway function of a link

The Alexander–Conway function `∇_L`, also called the Conway potential function, of an oriented
link `L` with `n ≥ 1` numbered components is a rational function of `n` variables `t₁, …, tₙ`.  Up
to sign it is the multivariable Alexander polynomial in the squares of the variables, made
symmetric, and divided by `t - t⁻¹` for a knot; its sign is fixed by the orientation of the link.
Here it is given by its values at `tᵢ = e^{uᵢ}`, as a function of `u ∈ ℂⁿ`.

## Main definitions

* `Published3.IsConwayFunction L F`: `F(u) = ∇_L(e^{u₁}, …, e^{uₙ})`.
* `Published3.IsConwayFunctionUpToSign L F`: `F` is this function or its negative, in terms of the
  multivariable Alexander polynomial.
-/

open scoped Manifold
open Complex Metric

namespace Published3

variable {n : ℕ}

/-- The function `F` on `ℂⁿ` is the **Alexander–Conway function** of the oriented link `L` of the
3-sphere with `n ≥ 1` numbered components, in the logarithms of its variables: the value
`F(u₁, …, uₙ)` is `∇_L(e^{u₁}, …, e^{uₙ})`.  The rational function `∇_L`, the Conway potential
function of `L`, is read off an oriented diagram of `L` whose components carry the numbers of the
components of `L` (`LinkPoly.conwayPotential`).  It does not depend on the diagram.  It is
`1 / (t - t⁻¹)` for the unknot, so that `F` has the value `1 / (e^u - e^{-u})`, and `1` for the
Hopf link with linking number `1`.

See more: turaev-surgery-formula-torsions-sw p.26
See more: bcgp-non-semisimple-tqft p.51
Convention: the sign is that of `LinkPoly.conwayPotential`, for which the Hopf link with linking number `1` has the value `1`; at the poles `t = 1` and `t = -1` of a knot `F` has the value `0`; the empty link has no such function. -/
def IsConwayFunction
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (F : (Fin n → ℂ) → ℂ) : Prop :=
  n ≠ 0 ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
    D.IsNumberedDiagramOfSphere o L e ∧
      ∀ u, F u = LinkPoly.conwayPotential D o fun a => Units.mk0 (exp (u (e a))) (exp_ne_zero _)

/-- The value at `tᵢ = e^{uᵢ}` of the Laurent polynomial `P` in `t₁, …, tₙ`. -/
noncomputable def valueAtExp (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) (u : Fin n → ℂ) : ℂ :=
  P.coeff.sum fun s a => (a : ℂ) * exp (∑ i, (s i : ℂ) * u i)

/-- The function `F` on `ℂⁿ` is, **up to sign, the Alexander–Conway function** of the link `L` of
the 3-sphere with `n ≥ 1` numbered components, in the logarithms of its variables.  Let
`D(t₁, …, tₙ)` be the symmetrised multivariable Alexander polynomial `Δ(t₁², …, tₙ²)` of `L` at
the squares of the variables, which is determined up to sign.  For `n ≥ 2` the function is
`F(u) = D(e^{u₁}, …, e^{uₙ})`.  For a knot, `D` is the one with `D(1) = 1`, and
`F(u) = D(e^u) / (e^u - e^{-u})`, the value at `t = e^u` of `Δ(t²) / (t - t⁻¹)`.

See more: turaev-surgery-formula-torsions-sw p.26
See more: turaev-surgery-formula-torsions-sw p.27
Convention: a knot has exactly one such function, a link with two or more components has one and its negative; at the poles `t = 1` and `t = -1` of a knot `F` has the value `0`; the empty link has no such function. -/
def IsConwayFunctionUpToSign
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ D : AddMonoidAlgebra ℤ (Fin n → ℤ), L.IsSymmetrizedAlexanderPolynomialInRoots D ∧
    (2 ≤ n ∧ (∀ u, F u = valueAtExp D u) ∨
      n = 1 ∧ valueAtExp D 0 = 1 ∧
        ∀ u, F u = valueAtExp D u / ∏ i, (exp (u i) - exp (-u i)))

end Published3

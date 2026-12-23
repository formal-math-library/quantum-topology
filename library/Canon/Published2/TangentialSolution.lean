/-
The solution of a linear differential equation at a tangential base point.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Solutions at a tangential base point

A linear differential equation with a simple pole at `0` has no solution with a given value at `0`.
In its place the asymptotic behaviour at `0` is prescribed: near `0` the solution is to look like
`t ^ C`, where `C` is the residue of the equation.  This depends on the coordinate `t` to first
order only, that is on a tangent vector at `0`.

## Main definition

* `Published2.TangentialSolution.IsTangentialSolution C R b G`: the function `G` solves the equation
  `G' = (C / t + R) G` on the interval from `0` to `b`, with this behaviour at `0`.
-/

namespace Published2.TangentialSolution

open Filter Set Topology

/-- The function `G` is the **solution at the tangential base point** `∂/∂t` of the differential
equation `G' = (C / t + R(t)) G` for functions on the interval `(0, b)` with values in a Banach
algebra: it satisfies the equation, and `t ^ (-C) G(t)` tends to `1` for `t → 0`, where
`t ^ (-C) = exp (-C log t)`.  The Drinfeld associator compares two such solutions.

Original citation: Deligne, Le groupe fondamental de la droite projective moins trois points; Drinfeld, On quasitriangular quasi-Hopf algebras.
See more: standard notion (Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev Knot Invariants,
arXiv:1103.5628, 10.1.8; Oi and Ueno, Fundamental solutions of the Knizhnik-Zamolodchikov equation
of one variable and the Riemann-Hilbert problem, arXiv:1301.5102, Proposition 6 (after Deligne,
1989, and Drinfeld, 1990))
Convention: any residue `C` is allowed, in the sources it is nilpotent, and then it does not matter on which side `t ^ (-C)` stands. -/
def IsTangentialSolution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (C : A) (R : ℝ → A) (b : ℝ)
    (G : ℝ → A) : Prop :=
  (∀ t ∈ Ioo 0 b, HasDerivAt G ((t⁻¹ • C + R t) * G t) t) ∧
    Tendsto (fun t => NormedSpace.exp (-Real.log t • C) * G t) (𝓝[>] 0) (𝓝 1)

end Published2.TangentialSolution

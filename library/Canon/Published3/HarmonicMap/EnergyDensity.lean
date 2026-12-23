/-
The energy density and the Hopf differential of a map of the plane into a Riemannian manifold.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Energy density and Hopf differential

Let `u` be a map of the complex plane, with the coordinate `z = x + i y`, into a Riemannian
manifold. The metric of the target is given in coordinates by a function `G` from a real normed
space `E` to the bilinear forms on `E`, and `u_x`, `u_y` are the partial derivatives of `u`.

## Main definitions

* `Published3.HarmonicMap.energyDensity G u z`: the energy density `(|u_x|² + |u_y|²) / 2`.
* `Published3.HarmonicMap.hopfDifferential G u z`: the coefficient
  `|u_x|² - |u_y|² - 2 i ⟨u_x, u_y⟩` of the Hopf differential.
-/

noncomputable section

namespace Published3.HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **energy density** `(|u_x|² + |u_y|²) / 2` at the point `z` of a map `u` of the complex
plane into a Riemannian manifold with the metric `G`. Its integral is the Dirichlet energy of the
map.

See more: Daskalopoulos–Wentworth, Harmonic Maps and Teichmüller Theory, arXiv:math/0604403, Section
2.2.1, eq. (2.19)-(2.20) (after Eells–Sampson, 1964); Frauenfelder, Zehmisch, Gromov compactness for
holomorphic discs with totally real boundary conditions, arXiv:1403.6139; Whang, Nonlinear descent
on moduli of local systems, arXiv:1710.01848
Convention: the metric `G` and the values of `u` are given in coordinates; the domain has the flat metric of the plane; derivatives that do not exist count as `0`. -/
def energyDensity (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) : ℝ :=
  (G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
    G (u z) (fderiv ℝ u z Complex.I) (fderiv ℝ u z Complex.I)) / 2

/-- The coefficient `φ (z) = |u_x|² - |u_y|² - 2 i ⟨u_x, u_y⟩` of the **Hopf differential** `φ dz²`
of a map `u` of the complex plane into a Riemannian manifold with the metric `G`. It is four times
the square of `∂u / ∂z` for the complex bilinear extension of the metric. It vanishes where `u` is
conformal, and it is a holomorphic function if `u` is harmonic.

Original citation: Schoen, Analytic aspects of the harmonic map problem.
See more: Daskalopoulos–Wentworth, Harmonic Maps and Teichmüller Theory, arXiv:math/0604403, Section
2.2.3, eq. (2.34) (after Schoen, 1984)
Convention: the metric `G` and the values of `u` are given in coordinates; derivatives that do not exist count as `0`. -/
def hopfDifferential (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) : ℂ where
  re := G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) -
    G (u z) (fderiv ℝ u z Complex.I) (fderiv ℝ u z Complex.I)
  im := -2 * G (u z) (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)

end Published3.HarmonicMap

end

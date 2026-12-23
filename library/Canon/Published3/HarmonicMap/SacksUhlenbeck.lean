/-
The perturbed energy of Sacks and Uhlenbeck for maps of surfaces.
-/
import Canon.Published3.HarmonicMap.EnergyDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The perturbed energy of Sacks and Uhlenbeck

On a surface with a Riemannian metric the Dirichlet energy of maps has no good minimising
sequences, since it does not change under conformal maps of the surface.  Sacks and Uhlenbeck
replace it by the integral of `(1 + |du|²) ^ α` with `α > 1`.

The surface is given by an isothermal coordinate `z = x + i y` and its metric `σ |dz|²`, with a
positive function `σ`.  Thus `σ z = 4 / (1 + |z|²)²` is the round sphere without a point, in the
stereographic coordinate.

## Main definitions

* `Published3.HarmonicMap.surfaceEnergyDensity σ G u z`: the energy density `|du|² / 2`.
* `Published3.HarmonicMap.perturbedDensity σ G α u z`: the density `(1 + |du|²) ^ α`.
* `Published3.HarmonicMap.perturbedEnergy σ G α Ω u`: its integral for the area of the surface.
-/

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace Published3.HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **energy density** `|du|² / 2` at the point `z` of a map `u` of a surface with the metric
`σ |dz|²` into a Riemannian manifold with the metric `G`.  It is the energy density of `u` for the
flat metric `|dz|²`, divided by `σ`.

See more: Daskalopoulos–Wentworth, Harmonic Maps and Teichmüller Theory, arXiv:math/0604403, Section
2.2.1, eq. (2.19) (after Eells–Sampson, 1964); Aramayona, Souto, Homomorphisms between mapping class
groups, arXiv:1011.1855; Lamm, Malchiodi, Micallef, Limits of α-harmonic maps, arXiv:1508.00976, 2.2
Convention: the norm of `du` is the Hilbert-Schmidt norm; `σ` is positive; the metric `G` and the values of `u` are given in coordinates. -/
def surfaceEnergyDensity (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) : ℝ :=
  energyDensity G u z / σ z

/-- The density `(1 + |du|²) ^ α` at the point `z` of the perturbed energy of a map `u` of a surface
with the metric `σ |dz|²` into a Riemannian manifold with the metric `G`.

See more: Lamm, Malchiodi, Micallef, Limits of α-harmonic maps, arXiv:1508.00976, Section 1; Morgan,
Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607 (after Sacks, Uhlenbeck, 1981)
Convention: the exponent is a real number, usually `α ≥ 1`; the norm of `du` is the Hilbert-Schmidt norm, so that `|du|²` is twice the energy density. -/
def perturbedDensity (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) (u : ℂ → E) (z : ℂ) : ℝ :=
  (1 + 2 * surfaceEnergyDensity σ G u z) ^ α

/-- The **perturbed energy** `E_α(u) = ∫ (1 + |du|²) ^ α dμ` of a map `u` of a surface into a
Riemannian manifold with the metric `G`, where `μ` is the area of the surface.  The surface is the
part `Ω` of the plane with the metric `σ |dz|²`, so that `dμ = σ dx dy`.

See more: Lamm–Malchiodi–Micallef, Limits of α-harmonic maps, arXiv:1508.00976, Section 1 (after
Sacks–Uhlenbeck, 1981); Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607
Convention: the area of the surface is not normalised to be one; the energy is a non-negative extended real number, infinite if the density is not integrable. -/
def perturbedEnergy (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) (Ω : Set ℂ) (u : ℂ → E) :
    ℝ≥0∞ :=
  ∫⁻ z in Ω, ENNReal.ofReal (perturbedDensity σ G α u z * σ z)

end Published3.HarmonicMap

end

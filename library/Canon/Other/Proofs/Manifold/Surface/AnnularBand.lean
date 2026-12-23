import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Annular bands in surfaces

An annular band in a surface is an embedded open annulus with a parametrisation.

## Main definitions

* `Canon.IsAnnularBand`: parametrised embedded open annuli in surfaces.
-/

open Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An annular band: an embedded annulus in a surface. The map of the plane is smooth, has period
one in the first variable, is injective modulo the period and has bijective differentials.


-/
structure IsAnnularBand (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (e : ℝ × ℝ → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e
  /-- The first variable has period one. -/
  periodic : ∀ x s, e (x + 1, s) = e (x, s)
  /-- The map is injective modulo the period. -/
  injective_mod : ∀ p q, e p = e q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m
  /-- The differentials are bijective. -/
  bijective_mfderiv : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e q)

end Canon

/-
The Cauchy-Riemann operator on a strip with boundary punctures.
-/
import Canon.Published2.PuncturedStrip

/-!
# The Cauchy-Riemann operator on a strip with boundary punctures

The linearised equation of a holomorphic polygon is a Cauchy-Riemann equation on a strip without
some boundary points. For a metric with strip-like ends and an exponential weight it is a bounded
operator between Sobolev spaces.

## Main definition

* `Published2.PuncturedStrip.cauchyRiemann hρ σ F₀ F₁ p`: the operator `∂̄`.
-/

open scoped ENNReal
open MeasureTheory ContinuousLinearMap

noncomputable section

namespace Published2.PuncturedStrip

variable {P₀ P₁ : Finset ℝ} {ρ : ℝ × ℝ → ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V]

/-- The **Cauchy-Riemann operator** `∂̄` on the strip with boundary punctures, with a metric
`ρ² (ds² + dt²)` that has strip-like ends and an exponential weight `e^σ`: the bounded operator from
the sections of class `W^{1,p}` with this weight and with given boundary conditions to the maps of
class `L^p` with the same weight that takes `u` to `ρ⁻¹ (∂_s u + i ∂_t u)`. As in the source, a map
in the target stands for its product with the weight.

See more: standard ; eens-knot-contact-homology p.94 ; ozsvath-szabo-holomorphic-disks p.27
Convention: values in a complex vector space, read in the orthonormal frame `ρ⁻¹ ∂_s`, `ρ⁻¹ ∂_t`; `∂̄` without the factor one half. -/
def cauchyRiemann (hρ : HasStripLikeEnds P₀ P₁ ρ) (σ : ExponentialWeight P₀ P₁)
    (F₀ F₁ : ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sections hρ σ F₀ F₁ p →L[ℝ] Lp V p (area P₀ P₁ ρ) :=
  let delBar := (fst ℝ V V + Complex.I • snd ℝ V V).comp (snd ℝ V (V × V))
  (delBar.compLpL p (area P₀ P₁ ρ)).comp (sections hρ σ F₀ F₁ p).subtypeL

end Published2.PuncturedStrip

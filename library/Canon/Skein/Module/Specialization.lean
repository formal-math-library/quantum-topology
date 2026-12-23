import Canon.Skein.Module.Relation
import Mathlib.RingTheory.QuotSMulTop


noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff

namespace LaurentPolynomial

variable (V : Type*) [AddCommGroup V] [Module ℂ[T;T⁻¹] V] (ξ : ℂˣ)

abbrev specialization : Type _ :=
  QuotSMulTop (T 1 - C (ξ : ℂ) : ℂ[T;T⁻¹]) V

end LaurentPolynomial

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

abbrev skeinModuleAt (ξ : ℂˣ) : Type _ :=
  specialization (skeinModule M o ℂ[T;T⁻¹] (isUnit_T 1).unit) ξ

end Kauffman

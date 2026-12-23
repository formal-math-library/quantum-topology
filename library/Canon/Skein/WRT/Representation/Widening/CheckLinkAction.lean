import Canon.Skein.WRT.Representation
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

open Set

namespace WRTRepresentationWidening.CheckLinkAction

open Kauffman
open scoped Manifold ContDiff

variable {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {𝓜 : ModelWithCorners ℝ E₃ H₃}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₃ Y] [IsManifold 𝓜 ∞ Y]
  [SecondCountableTopology Y] [Fact (Module.finrank ℝ E₃ = 3)] {o' : ManifoldOrientation 𝓜 Y}
  {o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {A : ℂˣ} {φ₁ φ₂ : C(Y, ℝ × ℝ × ℝ)}
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {𝓝 : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₂ F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E₂ = 2)]
  {o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Ioo (-1 : ℝ) 1)}
  {i : C(F × Ioo (-1 : ℝ) 1, Y)}

/-- A primitive `N`-th root of unity `A` in `ℂ`, `N ≠ 0`, has norm `1`. -/
theorem norm_eq_one_of_isPrimitiveRoot (A : ℂ) (N : ℕ) (hA : IsPrimitiveRoot A N) (hN : N ≠ 0) :
    ‖A‖ = 1 :=
  hA.norm'_eq_one hN

end WRTRepresentationWidening.CheckLinkAction

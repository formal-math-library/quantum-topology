import Canon.Skein.Triangulation.LeadTerm
import Canon.Skein.Surface.DehnThurstonParameter
import Canon.Algebra.Central.DivisionRing.Trace
import Canon.Skein.Algebra.Localization
import Canon.Skein.Chebyshev.Threading
import Canon.Skein.Stated.Frobenius
import Canon.Skein.Stated.RepresentationVariety
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Parity
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

open Set unitInterval SurfaceFramedLink ArcMarkedSurface
open scoped nonZeroDivisors

namespace Kauffman

section Localized

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (modelWithCornersSelf ℝ ℝ)) (F ×
      (Ioo (-1 : ℝ) 1))) (R : Type*) [CommRing R]
  (A : Rˣ)

abbrev CentrallyLocalizedSkeinAlgebra : Type _ :=
  LocalizedModule (Subring.center (SkeinAlgebra F o R A))⁰ (SkeinAlgebra F o R A)

instance CentrallyLocalizedSkeinAlgebra.instAlgebra :
    Algebra (FractionRing (Subring.center (SkeinAlgebra F o R A)))
      (CentrallyLocalizedSkeinAlgebra o R A) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

def pantsCurveSkeins (P : PantsDecomposition 𝓝 F) : Set (SkeinAlgebra F o R A) :=
  {x | ∃ i, ∃ (K : FramedLink (F × (Ioo (-1 : ℝ) 1))) (k : K.ι), (∀ j, j = k) ∧ IsVertical K ∧
    (Function.uncurry (core K)).Injective ∧ range (core K k) = range (P.toFun i) ∧
      SkeinAlgebra.of F o R A K = x}

def pantsCurveSubalgebra (P : PantsDecomposition 𝓝 F) : Subalgebra R (SkeinAlgebra F o R A) :=
  Algebra.adjoin R (pantsCurveSkeins o R A P)

def localizedPantsSubalgebra (P : PantsDecomposition 𝓝 F) :
    Subalgebra (FractionRing (Subring.center (SkeinAlgebra F o R A)))
      (CentrallyLocalizedSkeinAlgebra o R A) :=
  Algebra.adjoin _ (LocalizedModule.mkLinearMap _ _ '' pantsCurveSkeins o R A P)

end Localized

end Kauffman

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

def circleFactorLoop (x : X) : FundamentalGroup (X × Circle) (x, 1) :=
  fromPath ⟦{ toFun := fun s => (x, Circle.exp (2 * Real.pi * s))
              continuous_toFun := by fun_prop
              source' := by simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
              target' := by simp only [Set.Icc.coe_one, mul_one, Circle.exp_two_pi] }⟧

open Classical in
def circleFactorSign {x : X}
    (ρ : {ρ : FundamentalGroup (X × Circle) (x, 1) →* Matrix.SpecialLinearGroup (Fin 2) ℂ //
      ρ (circleFactorLoop x) = 1 ∨ ρ (circleFactorLoop x) = -1}) : ℤˣ :=
  if ρ.1 (circleFactorLoop x) = 1 then 1 else -1

end FundamentalGroup

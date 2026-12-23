import Canon.Skein.Module.Specialization
import Canon.Skein.Algebra.Surface
import Canon.Skein.Chebyshev.Threading


noncomputable section

open Set LaurentPolynomial SurfaceFramedLink
open scoped Polynomial Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

abbrev PresentedAlgebra (R X : Type*) [CommSemiring R] (r : Set (FreeAlgebra R X)) : Type _ :=
  RingQuot fun a b : FreeAlgebra R X => a ∈ r ∧ b = 0

def PresentedAlgebra.mk (R X : Type*) [CommSemiring R] (r : Set (FreeAlgebra R X)) :
    FreeAlgebra R X →ₐ[R] PresentedAlgebra R X r :=
  RingQuot.mkAlgHom R _

def deformedCommutator {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (u : Rˣ) (a b : B) : B :=
  (u : R) • (a * b) - (↑u⁻¹ : R) • (b * a)

def openThickeningFlip (F : Type*) [TopologicalSpace F] : F × 𝕀 ≃ₜ F × 𝕀 where
  toFun p := (p.1, ⟨-(p.2 : ℝ), by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  invFun p := (p.1, ⟨-(p.2 : ℝ), by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)

namespace Kauffman

/-- The element `δ = A² - A⁻²` of a commutative ring `R`, for a unit `A` of `R`, the skein
variable of the Kauffman bracket; `A⁻²` is the square of the inverse of `A`.

See more: bullock-przytycki-multiplicative p.2 -/
def delta {R : Type*} [CommRing R] (A : Rˣ) : R := (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The polynomial `p` is *central at* the complex number `ξ`: on every oriented Hausdorff surface,
threading the components of a framed link by `p` gives a central element of the skein algebra with
skein variable `ξ`.  The main examples are Chebyshev polynomials at roots of unity. -/
def IsCentralAt (p : ℂ[X]) (ξ : ℂˣ) : Prop :=
  ∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (𝓝 : ModelWithCorners ℝ E H) (F : Type) [TopologicalSpace F] [T2Space F]
    [ChartedSpace H F] [IsManifold 𝓝 ∞ F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × 𝕀))
    (L : FramedLink (F × 𝕀)), SkeinAlgebra.ofSkeinModule F o ℂ ξ
      (threadComponents _ o ℂ ξ L fun _ => p) ∈ Subalgebra.center ℂ (SkeinAlgebra F o ℂ ξ)

end Kauffman

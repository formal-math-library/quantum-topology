import Canon.Skein.Algebra.Kauffman
import Canon.Skein.Surface.IntersectionForm
import Canon.Skein.Surface.SimpleDiagram
import Canon.Skein.Surface.Transport
import Canon.Surface.EvenSimpleDiagram
import Mathlib.RingTheory.Polynomial.Chebyshev

noncomputable section

open Set LaurentPolynomial SurfaceFramedLink
open scoped Polynomial Manifold ContDiff

namespace Kauffman

section Thread

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

open scoped Classical in
def threadComponents (L : FramedLink M) (P : L.ι → R[X]) : skeinModule M o R A :=
  ∑ f ∈ Fintype.piFinset fun k => (P k).support, (∏ k, (P k).coeff (f k)) •
    Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (L.cable f)) 1)

end Thread

def chebyshevFrobeniusOrder (ζ : ℂˣ) : ℕ := orderOf (ζ ^ 4)

end Kauffman

namespace FiniteTypeSurface

variable (g : ℕ) (V : Finset (ClosedSurface g))

def centralChebyshevDiagrams (ζ : ℂˣ) :
    Set (FramedLinkClass (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :=
  {c | c ∈ simpleDiagrams (FiniteTypeSurface g V) ∧
    ∃ L₁ L₂ L' : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1), IsSimpleDiagram L₁ ∧
    IsPeripheral L₁ ∧ IsSimpleDiagram L₂ ∧
    (4 ∣ orderOf ζ → Surface.IsEvenSimpleDiagram (⋃ k, range (core L₂ k))) ∧
    Disjoint L₁.ribbon (L₂.cable fun _ => Kauffman.chebyshevFrobeniusOrder ζ).ribbon ∧
    L'.ribbon = L₁.ribbon ∪ (L₂.cable fun _ => Kauffman.chebyshevFrobeniusOrder ζ).ribbon ∧
    Quot.mk _ L' = c}

open scoped Classical in
def intersectionFormModPeripheral :
    FirstHomologyModPeripheral g V →+ FirstHomologyModPeripheral g V →+ ℤ :=
  if h : ∃ B : FirstHomologyModPeripheral g V →+ FirstHomologyModPeripheral g V →+ ℤ, ∀ x y,
    B (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = intersectionForm g V x y
  then h.choose else 0

def twistedRel (x y : FreeAlgebra ℂ (FirstHomologyModPeripheral g V)) : Prop :=
  (∃ γ, x = FreeAlgebra.ι ℂ γ * FreeAlgebra.ι ℂ γ ∧ y = 1) ∨
  ∃ γ γ', x = FreeAlgebra.ι ℂ γ * FreeAlgebra.ι ℂ γ' ∧
    y = Complex.I ^ intersectionFormModPeripheral g V γ' γ • FreeAlgebra.ι ℂ (γ + γ')

abbrev TwistedGroupAlgebra : Type := RingQuot (twistedRel g V)

def TwistedGroupAlgebra.of (γ : FirstHomologyModPeripheral g V) : TwistedGroupAlgebra g V :=
  RingQuot.mkAlgHom ℂ (twistedRel g V) (FreeAlgebra.ι ℂ γ)

def twistedClass (L : FramedLink (FiniteTypeSurface g V × Ioo (-1 : ℝ) 1)) :
    TwistedGroupAlgebra g V :=
  TwistedGroupAlgebra.of g V (QuotientAddGroup.mk (∑ k, loopClass ℤ
    ⟨core L k, continuous_fst.comp ((L.toFun k).continuous.comp (by fun_prop))⟩))

end FiniteTypeSurface

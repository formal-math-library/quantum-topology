import Canon.Skein.SkeinModule

namespace Canon.Skein

open scoped ContDiff
open LaurentPolynomial Set Topology

variable
  {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Type*} [TopologicalSpace B]
  {mdl : ModelWithCorners ℝ V B}
  (N : Type*) [TopologicalSpace N]
  [ChartedSpace B N]
  (S : Set N) (ori : ManifoldOrientation mdl N)

namespace Kauffman

/- Multiplication on the character skein module of a 3-manifold: a bilinear map that sends
the classes of two tame framed links whose ribbons do not meet to the class of their union. -/
structure CharacterSkeinProduct [IsManifold mdl ∞ N]
    [SecondCountableTopology N] [Fact (Module.finrank ℝ V = 3)] where
  mul : characterSkeinModule N S ori →ₗ[ℂ] characterSkeinModule N S ori →ₗ[ℂ]
    characterSkeinModule N S ori
  mul_union (L₁ L₂ L : FramedLink N S) (t₁ : L₁.InteriorTame)
    (t₂ : L₂.InteriorTame) (t : L.InteriorTame) :
    Disjoint L₁.ribbon L₂.ribbon → L.ribbon = L₁.ribbon ∪ L₂.ribbon →
      mul (Submodule.Quotient.mk (.single (L₁.tameClass t₁) 1))
        (Submodule.Quotient.mk (.single (L₂.tameClass t₂) 1)) =
      Submodule.Quotient.mk (.single (L.tameClass t) 1)

end Kauffman

end Canon.Skein

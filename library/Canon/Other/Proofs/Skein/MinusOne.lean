import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Analysis.Complex.Basic

/-!
# The skein module at `A = -1`

The specialisation of the skein module over `ℤ[A, A⁻¹]` at `A = -1` over the complex numbers, and
the condition on a bilinear product of skein classes that it multiplies disjoint links to their
union.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct LaurentPolynomial

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Skein

/-- The ring homomorphism `ℤ[A, A⁻¹] → ℂ` sending `A` to `-1`. -/
def evalMinusOne : ℤ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1 : ℂˣ)

end Skein

/-- The skein module at `A = -1`: the skein module over `ℤ[A, A⁻¹]` tensored with `ℂ`, on which
`A` acts as `-1`.
-/
def SkeinModuleAtMinusOne (o : ManifoldOrientation I M) : Type _ :=
  letI := Skein.evalMinusOne.toAlgebra
  ℂ ⊗[ℤ[T;T⁻¹]] SkeinModule o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit

namespace SkeinModuleAtMinusOne

variable {o : ManifoldOrientation I M}

instance : AddCommGroup (SkeinModuleAtMinusOne o) :=
  letI := Skein.evalMinusOne.toAlgebra
  (TensorProduct.addCommGroup :
    AddCommGroup (ℂ ⊗[ℤ[T;T⁻¹]] SkeinModule o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

instance : Module ℂ (SkeinModuleAtMinusOne o) :=
  letI := Skein.evalMinusOne.toAlgebra
  (TensorProduct.leftModule :
    Module ℂ (ℂ ⊗[ℤ[T;T⁻¹]] SkeinModule o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit))

variable (o) in
/-- The class of a framed link in the skein module at `A = -1`.
-/
def mk (L : FramedLink I M) : SkeinModuleAtMinusOne o :=
  letI := Skein.evalMinusOne.toAlgebra
  show ℂ ⊗[ℤ[T;T⁻¹]] SkeinModule o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit from
    (1 : ℂ) ⊗ₜ SkeinModule.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L

end SkeinModuleAtMinusOne

/-- A bilinear product on a module in which framed links have classes is a union product if the
product of the classes of two disjoint links is the class of their union.


-/
def IsUnionProduct {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (cls : FramedLink I M → V) (μ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ L₁ L₂ L : FramedLink I M, L₁.IsDisjointUnion L₂ L → μ (cls L₁) (cls L₂) = cls L

end Canon

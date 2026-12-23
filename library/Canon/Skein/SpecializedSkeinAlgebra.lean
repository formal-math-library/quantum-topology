/-
The skein algebra of a surface specialized at a nonzero complex number.
-/
import Canon.Skein.KauffmanBracketSkeinAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The skein algebra specialized at a nonzero complex number

The Kauffman bracket skein algebra `K(F, A)` of an oriented surface `F` over the ring
`ℤ[A, A⁻¹]` of Laurent polynomials, at the variable `A`, is the universal one: every nonzero
complex number `u` gives a ring homomorphism `ℤ[A, A⁻¹] → ℂ` with `A ↦ u`, and extending the
scalars of `K(F, A)` along it gives a complex algebra `K(F, u)`, the skein algebra specialized at
`u`.

## Main definitions

* `Skein.SpecializedSkeinAlgebra o u`: the complex algebra `K(F, u) = ℂ ⊗ K(F, A)`.
* `Skein.SpecializedSkeinAlgebra.of o u`: the specialization `K(F, A) → K(F, u)`, `x ↦ 1 ⊗ x`,
  a homomorphism of rings.
* `Skein.SpecializedSkeinAlgebra.mk o u L`: the class `1 ⊗ [L]` of a framed link `L` of the
  thickened surface.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **skein algebra specialized at a nonzero complex number** `u`: the complex algebra
`K(F, u) = ℂ ⊗ K(F, A)` of the oriented surface `F`.  Here `K(F, A)` is the Kauffman bracket
skein algebra of `F` over the ring `ℤ[A, A⁻¹]` of Laurent polynomials with integer coefficients,
at the variable `A`; the field `ℂ` is an algebra over `ℤ[A, A⁻¹]` by the homomorphism of rings
with `A ↦ u`; and the tensor product is taken over `ℤ[A, A⁻¹]`.  It is the extension of scalars
of `K(F, A)` along that homomorphism: the product is `(z ⊗ x) (w ⊗ y) = z w ⊗ x y` and the
complex numbers act on the factor `ℂ`.

See more: marche-sqrt-minus-one p.1
Convention: the factor `ℂ` stands on the left of the tensor product; the surface is any oriented smooth manifold in Mathlib's sense, compact or not, with the conventions of `Skein.KauffmanBracketSkeinAlgebra` for its thickening; the algebra is bundled as an object of Mathlib's category of complex algebras. -/
def SpecializedSkeinAlgebra [T2Space F] (o : Manifold.Orientation I F) (u : ℂˣ) : AlgCat ℂ :=
  letI : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u).toAlgebra
  AlgCat.of ℂ
    (ℂ ⊗[ℤ[T;T⁻¹]] KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)

/-- The specialization `K(F, A) → K(F, u)`, `x ↦ 1 ⊗ x`, a homomorphism of rings. -/
def SpecializedSkeinAlgebra.of [T2Space F] (o : Manifold.Orientation I F) (u : ℂˣ) :
    KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit →+*
      SpecializedSkeinAlgebra o u :=
  letI : Algebra ℤ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u).toAlgebra
  (Algebra.TensorProduct.includeRight : KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹]
    (LaurentPolynomial.isUnit_T 1).unit →ₐ[ℤ[T;T⁻¹]] ℂ ⊗[ℤ[T;T⁻¹]]
      KauffmanBracketSkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit).toRingHom

/-- The class `1 ⊗ [L]` of a framed link `L` of the thickened surface in the skein algebra
specialized at `u`. -/
def SpecializedSkeinAlgebra.mk [T2Space F] (o : Manifold.Orientation I F) (u : ℂˣ)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : SpecializedSkeinAlgebra o u :=
  SpecializedSkeinAlgebra.of o u
    (KauffmanBracketSkeinAlgebra.mk o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit L)

end Skein

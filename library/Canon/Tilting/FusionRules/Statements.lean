import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Determinant
import Canon.Tilting.Category
import Canon.RootSystem.Alcove
import Canon.RootSystem.Datum
import Canon.RootSystem.Multiplicity
import Canon.TensorCat.Basic
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Simples

/-!
# Fusion rules of the tilting modules modulo negligible morphisms

The quantum Racah formula for the quotient of the category of tilting modules of the restricted
quantum group at an odd root of unity by the negligible morphisms: the multiplicities of the
tensor products of its simple objects are alternating sums, over the affine Weyl group, of the
multiplicities of the tensor products of the simple modules of the Lie algebra.

As in `Canon.Tilting.Category.Statements`, the first two assertions of the statement are that the
tilting modules are closed under duals and under tensor products and contain the unit; with the
pivotal element `K_{2ρ}` of the quantum group they make the tilting modules a pivotal monoidal
category, of which the remaining assertions speak.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The quantum Racah formula for the tilting modules modulo negligible morphisms.** Let `C`
be the Cartan datum of a simple Lie algebra and `ζ` a complex root of unity of odd order `ℓ`,
at least the Coxeter number and not divisible by `3` in type `G₂`.  Then the tilting modules of
the restricted quantum group at `ζ` form a pivotal monoidal category, and its quotient by the
tensor ideal of negligible morphisms is a fusion category which has a braiding and a twist that
make it a ribbon category.  For every weight `x` of the fundamental alcove at `ℓ`, bounded by the
highest short root, there is an indecomposable tilting module of highest weight `x`, and the
image of such a module in the quotient is simple; the images for two different weights of the
alcove are not isomorphic; and every simple object of the quotient is isomorphic to such an
image.  For weights `x`, `y`, `z` of the alcove and indecomposable tilting
modules `T(x)`, `T(y)`, `T(z)` of these highest weights, the multiplicity of the image of `T(z)`
in the tensor product of the images of `T(x)` and `T(y)` is the sum over the elements `w` of the
affine Weyl group `W_ℓ` of the sign of `w`, the determinant of its linear part, times the
multiplicity of the simple module of highest weight `w · z` in the tensor product of the simple
modules of highest weights `x` and `y` of the Lie algebra, where `w · z` is the dot action; only
finitely many terms of this sum are not zero.

Catalogue: qt-thm-newst-143
First proved or stated (we believe): Andersen, Paradowski (1995), Fusion categories arising from semisimple Lie algebras [weights in the root lattice]; Sawin (2003), Quantum groups at roots of unity and modularity [all weights]. -/
theorem fusionCoeff_quotient_negligible_eq_finsum (hC : C.IsSimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hodd : Odd (orderOf ζ)) (hh : C.coxeterNumber ≤ orderOf ζ)
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      (∃ (_ : BraidedCategory
            (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
          (θ : 𝟭 (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≅ 𝟭 _),
          TensorCat.IsRibbon θ) ∧
      (∀ x ∈ C.alcove (orderOf ζ),
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          Simple ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      (∀ x ∈ C.alcove (orderOf ζ), ∀ y ∈ C.alcove (orderOf ζ),
        ∀ T T' : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
        Nonempty ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
        x = y) ∧
      (∀ X : (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient, Simple X →
        ∃ x ∈ C.alcove (orderOf ζ), ∃ T : (isTilting C ζ).FullSubcategory,
          IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      ∀ x ∈ C.alcove (orderOf ζ), ∀ y ∈ C.alcove (orderOf ζ), ∀ z ∈ C.alcove (orderOf ζ),
        ∀ Tx Ty Tz : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x Tx.obj → IsIndecomposableTilting C ζ y Ty.obj →
        IsIndecomposableTilting C ζ z Tz.obj →
        (Function.support fun w : C.affineWeylGroup (orderOf ζ) =>
          ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
            C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite ∧
        (TensorCat.fusionCoeff ℂ
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tx)
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Ty)
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz) :
            ℤ) =
          ∑ᶠ w : C.affineWeylGroup (orderOf ζ),
            ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
              C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) :=
  sorry

end Tilting

import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Canon.Tilting.Category
import Canon.RootSystem.Alcove
import Canon.RootSystem.Datum
import Canon.RootSystem.MaxCoxeter
import Canon.RootSystem.Semisimple
import Canon.TensorCat.Basic
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.SemisimpleSpherical

/-!
# Tilting modules at roots of unity: quantum dimensions and the semisimple quotient

Statements about the category of tilting modules of the restricted quantum group of a
finite-dimensional semisimple Lie algebra at a complex root of unity `ζ`, and about its quotient
by the negligible morphisms.

In each statement the first two assertions are that the tilting modules are closed under duals,
and that they are closed under tensor products and contain the unit.  They make the full
subcategory of tilting modules a pivotal monoidal category, with the pivotal structure of the
finite-dimensional representations given by `K_{2ρ}`, of which the remaining assertions speak.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **Andersen's criterion for the quantum dimension of indecomposable tilting modules.** Let
`C` be the Cartan datum of a simple Lie algebra, `ζ` a complex root of unity and `ℓ` the order of
`ζ ^ 2`, with `ℓ` at least the Coxeter number and prime to the lacing number.  Then the tilting
modules of the restricted quantum group at `ζ` form a pivotal monoidal category; for every
dominant weight `x` there is an indecomposable tilting module of highest weight `x`; the
dimension of such a module in the category of tilting modules is not zero exactly when `x` lies
in the fundamental alcove bounded by the highest short root at `ℓ`; and when `x` lies outside
this alcove, the module is negligible: its identity belongs to the tensor ideal of negligible
morphisms of the tilting modules, and every endomorphism of the module has left and right trace
zero.

Catalogue: qt-thm-newst-141
First proved or stated (we believe): Andersen (1992), Tensor products of quantized tilting modules [certain odd-order roots of unity]; Andersen, Paradowski (1995), Fusion categories arising from semisimple Lie algebras [general orders, root-lattice weights]; Sawin (2003), Quantum groups at roots of unity and modularity [general orders, all weights]. -/
theorem dim_ne_zero_iff_mem_alcove (hC : C.IsSimple) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (hh : C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (hd : (orderOf (ζ ^ 2)).Coprime C.lacingNumber) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      ∀ x : I → ℤ, C.IsDominant x →
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2))) ∧
          (x ∉ C.alcove (orderOf (ζ ^ 2)) →
            𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T ∧
            ∀ f : T ⟶ T, PivotalCategoryB.leftTrace f = 0 ∧ PivotalCategoryB.rightTrace f = 0) :=
  sorry

/-- **Semisimplicity of the quotient of the tilting modules by the negligible morphisms.** Let
`C` be the Cartan datum of a simple Lie algebra with lacing number `d`, `ζ` a complex root of
unity and `ℓ` the order of `ζ ^ 2`; assume that `ℓ` is at least the Coxeter number if `d` does
not divide `ℓ`, and that `ℓ / d` is at least the dual Coxeter number if `d` divides `ℓ`.  Then
the tilting modules of the restricted quantum group at `ζ` form a spherical monoidal category,
and its quotient by the tensor ideal of negligible morphisms, with the induced duals and pivotal
structure, is spherical and is a fusion category over `ℂ`.  For
every weight `x` of the Weyl alcove at `ℓ` there is an indecomposable tilting module of highest
weight `x`, and the image of such a module in the quotient is simple; the images for two
different weights of the alcove are not isomorphic; and every simple object of the quotient is
isomorphic to one of these images.

Catalogue: qt-thm-newst-142
First proved or stated (we believe): Andersen (1992), Tensor products of quantized tilting modules [certain odd-order roots of unity]; Andersen, Paradowski (1995), Fusion categories arising from semisimple Lie algebras [general orders, root-lattice weights]; Sawin (2003), Quantum groups at roots of unity and modularity [general orders, all weights]. -/
theorem isFusion_quotient_negligible (hC : C.IsSimple) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      IsSpherical (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      (∀ x ∈ C.alcove (orderOf (ζ ^ 2)),
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          Simple ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      (∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
        ∀ T T' : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
        Nonempty ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
        x = y) ∧
      ∀ X : (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient, Simple X →
        ∃ x ∈ C.alcove (orderOf (ζ ^ 2)), ∃ T : (isTilting C ζ).FullSubcategory,
          IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) :=
  sorry

/-- **Tilting modules at roots of unity give non-degenerate finite spherical categories.** Let
`C` be the Cartan datum of a finite-dimensional semisimple Lie algebra, and `ζ` a complex root
of unity whose order `k` is odd, at least the Coxeter number of the Lie algebra, the greatest of
the Coxeter numbers of its simple factors, and not divisible by `3` if the Lie algebra has a
factor of type `G₂`.  Then the tilting modules of the restricted quantum group
at `ζ` form a pivotal monoidal category which is spherical; its quotient by the tensor ideal of
negligible morphisms is an additive spherical category over `ℂ` which is non-degenerate, the
trace pairing of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` being non-degenerate for all
objects, and which is a finite semisimple spherical category, with finitely many simple objects
up to isomorphism; and the dimension of the quotient, the sum over the isomorphism classes of
its simple objects of the squares of their dimensions, is not zero.

Catalogue: qt-thm-tilting-modules-for-quantum-groups-at-roots-of-unity-give-3
First proved or stated (we believe): Andersen (1992), Tensor products of quantized tilting modules; Barrett, Westbury (1996), Invariants of piecewise-linear 3-manifolds. -/
theorem isSpherical_and_quotient_categoryDim_ne_zero (hC : C.IsSemisimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hh : C.maxCoxeterNumber ≤ orderOf ζ) (hodd : Odd (orderOf ζ))
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      ∃ _ : IsAdditiveSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
        IsNonDegenerate (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        IsFiniteSemisimpleSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        IsAdditiveSpherical.categoryDim ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≠ 0 :=
  sorry

end Tilting

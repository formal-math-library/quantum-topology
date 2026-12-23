/-
The Witt-class criterion for surface defects between Reshetikhin–Turaev theories: statement.
-/
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.FPdim
import Canon.TensorCat.FusionCenter
import Canon.TensorCat.LagrangianAlgebra
import Canon.TensorCat.Modular
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.WittRelation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Surface defects and Witt classes

By folding, a topological surface defect between the theories of two modular fusion categories
`C` and `D` is a topological boundary of the theory of `C ⊠ D^rev`, that is, a Lagrangian algebra
of `C ⊠ D^rev`.  Such defects exist exactly when `C` and `D` lie in one Witt class.

* `TensorCat.exists_isLagrangianAlgebra_iff_isWittRelated`: the criterion.
-/

universe u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- **The Witt-class criterion for surface defects.**  Let `C` and `D` be modular fusion
categories over `ℂ`.  A Deligne product of `C` and of `D` with the reversed braiding
`c'_{X,Y} = (c_{Y,X})⁻¹` exists, and for every such product `P = C ⊠ D^rev`:

* `P` has a Lagrangian algebra if and only if `C` and `D` are Witt equivalent, that is, `P` is
  braided equivalent to the Drinfeld centre of a fusion category;
* if moreover the dimensions `d(X)` of the simple objects of `C` and of `D` are their
  Frobenius–Perron dimensions, as in the unitary case, then the dimension in the Lagrangian condition
  `dim(L)² = dim(P)` is the spherical one as well, and `P` has a Lagrangian algebra if and only
  if it is braided equivalent to the Drinfeld centre of a spherical fusion category.

So a topological surface defect between the two Reshetikhin–Turaev theories exists precisely
when `C` and `D` are in the same Witt class.

Catalogue: qt-thm-w-witt-equivalence-criterion-for-surface-defects-b
Convention: Lagrangian uses Frobenius–Perron dimensions and Witt equivalence any fusion category; with spherical dimensions the criterion is false: for the toric code with d(e) = d(m) = -1, a Drinfeld centre, 1 ⊕ e and 1 ⊕ m have dimension 0; the spherical form is given for positive dimensions.
First proved or stated (we believe): Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories. -/
theorem exists_isLagrangianAlgebra_iff_isWittRelated
    (C : Type u₁) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θC : 𝟭 C ≅ 𝟭 C) (hC : IsModular ℂ θC)
    (D : Type u₂) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D) (hD : IsModular ℂ θD) :
    (∃ (P : Type (max u₁ u₂ 1)) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P) (T : C × D ⥤ P)
      (_ : T.Monoidal), IsDeligneProduct ℂ T ∧ (letI := reverseBraidedCategory D; IsProdBraided T)) ∧
    ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
      [BraidedCategory P] [IsFusion ℂ P] (T : C × D ⥤ P) [T.Monoidal],
      IsDeligneProduct ℂ T → (letI := reverseBraidedCategory D; IsProdBraided T) →
        ((∃ (L : P) (_ : MonObj L), IsLagrangianAlgebra ℂ L) ↔ IsWittRelated ℂ C D) ∧
        ((∀ X : C, Simple X → ribbonScalarDim ℂ θC X = (FPdim X : ℂ)) →
          (∀ X : D, Simple X → ribbonScalarDim ℂ θD X = (FPdim X : ℂ)) →
          ((∃ (L : P) (_ : MonObj L), IsLagrangianAlgebra ℂ L) ↔
            ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A)
              (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear ℂ A)
              (_ : RightRigidCategory A) (_ : PivotalCategoryB A)
              (_ : Preadditive (DrinfeldCenter A)) (_ : Linear ℂ (DrinfeldCenter A)),
              IsSphericalFusion ℂ A ∧ DrinfeldCenter.IsInherited ℂ A ∧
                IsBraidedEquivalent ℂ P (DrinfeldCenter A))) :=
  sorry

end TensorCat

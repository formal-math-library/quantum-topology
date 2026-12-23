import Canon.PropertyF.Basic
import Canon.TensorCat.Modular
import Canon.TensorCat.Unitary
import Canon.TensorCat.FPdim

/-!
# The property F conjecture

The conjecture of Rowell that relates property F of a modular category to the squares of the
dimensions of its simple objects.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory

universe v u

/-- The property F conjecture. Let `C` be a modular category over `ℂ` with twist `θ`.

* If `C` is unitary, that is, carries a dagger for which it is a unitary braided fusion category,
  then `C` has property F if and only if the square of the quantum dimension of every simple
  object is a natural number, and the latter holds if and only if the global dimension of `C`,
  the sum of these squares over the classes of simple objects, is a natural number.
* In general `C` has property F if and only if the square of the Frobenius–Perron dimension of
  every simple object is a natural number.

Catalogue: qt-prop-property-f-criterion-via-frobenius-perron-dimension-integral
First proved or stated (we believe): Rowell, Stong, Wang (2007), On classification of modular tensor categories [conjecture, attributed there to Rowell]. -/
theorem hasPropertyF_iff_sq_dim_mem_nat {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [TensorCat.IsFusion ℂ C] (θ : 𝟭 C ≅ 𝟭 C) (hC : TensorCat.IsModular ℂ θ) :
    (∀ [TensorCat.DaggerCategory C], TensorCat.IsUnitaryBraidedFusion C →
      (HasPropertyF ℂ C ↔
        ∀ X : C, Simple X → ∃ n : ℕ, TensorCat.ribbonScalarDim ℂ θ X ^ 2 = n) ∧
      ((∀ X : C, Simple X → ∃ n : ℕ, TensorCat.ribbonScalarDim ℂ θ X ^ 2 = n) ↔
        ∃ n : ℕ, TensorCat.premodularDim ℂ θ = n)) ∧
    (HasPropertyF ℂ C ↔ ∀ X : C, Simple X → ∃ n : ℕ, TensorCat.FPdim X ^ 2 = n) :=
  sorry

end PropertyF

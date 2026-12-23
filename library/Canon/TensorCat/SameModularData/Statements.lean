import Canon.TensorCat.Centralizer
import Canon.TensorCat.Functor
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.Pivotal
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.SameModularData
import Mathlib.Data.Complex.Basic

/-!
# Modular categories are not determined by their modular data

The theorem of Mignard and Schauenburg in two forms: two modular tensor categories with the
same modular data that are not braided equivalent
(`TensorCat.exists_haveSameModularData_not_isBraidedEquivalent`), and arbitrarily many modular
categories that pairwise have the same modular data and are pairwise braided inequivalent
(`TensorCat.exists_family_haveSameModularData_not_isBraidedEquivalent`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Modular data do not classify modular tensor categories.** There are two modular tensor
categories `C` and `D` over `ℂ` — braided fusion categories with a spherical pivotal structure
and a non-degenerate braiding, that is, one whose transparent objects are finite sums of the
unit — that have the same modular data for the ribbon twists of their spherical structures and
between which there is no braided tensor equivalence, which is `ℂ`-linear like any tensor
functor.

The traces in the S-matrix are those of the spherical structures: the twist `θ` of a pivotal
structure `ψ` is determined by `ψ_X = u_X ∘ θ_X`, with `u` the Drinfeld morphism.

Catalogue: qt-thm-w-modular-data-do-not-classify-modular-tensor-cate
First proved or stated (we believe): Mignard, Schauenburg (2017), Modular categories are not determined by their modular data. -/
theorem exists_haveSameModularData_not_isBraidedEquivalent :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RigidCategory C)
      (_ : PivotalCategoryB C)
      (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RigidCategory D)
      (_ : PivotalCategoryB D),
      (IsFusion ℂ C ∧ IsSpherical C ∧ HasTrivialMugerCenter C) ∧
      (IsFusion ℂ D ∧ IsSpherical D ∧ HasTrivialMugerCenter D) ∧
      HaveSameModularData ℂ (pivotalTwist C pivotalIso pivotalIso_naturality)
        (pivotalTwist D pivotalIso pivotalIso_naturality) ∧
      ¬ IsBraidedEquivalent ℂ C D :=
  sorry

/-- **Arbitrarily large families of modular categories sharing their modular data.** For every
`n ≥ 1` there are modular categories `C₁, …, Cₙ` over `ℂ` — braided fusion categories with a
ribbon structure, equivalently a spherical structure, whose S-matrix is invertible — of which
any two have the same modular data and no two different ones are related by a `ℂ`-linear
braided monoidal equivalence.

Catalogue: qt-thm-w-arbitrarily-large-families-of-modular-categories
First proved or stated (we believe): Mignard, Schauenburg (2017), Modular categories are not determined by their modular data. -/
theorem exists_family_haveSameModularData_not_isBraidedEquivalent (n : ℕ) (hn : 1 ≤ n) :
    ∃ (C : Fin n → Type 1) (_ : ∀ i, Category.{0} (C i)) (_ : ∀ i, Preadditive (C i))
      (_ : ∀ i, Linear ℂ (C i)) (_ : ∀ i, MonoidalCategory (C i))
      (_ : ∀ i, BraidedCategory (C i)) (_ : ∀ i, RightRigidCategory (C i))
      (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)),
      (∀ i, IsModularTensorCategory ℂ (θ i)) ∧
      (∀ i j, HaveSameModularData ℂ (θ i) (θ j)) ∧
      ∀ i j, i ≠ j → ¬ IsBraidedEquivalent ℂ (C i) (C j) :=
  sorry

end TensorCat

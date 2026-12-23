import Canon.TensorCat.UnitaryEquivalence

/-!
# Reutter's uniqueness theorems for unitary fusion categories

Linear monoidal equivalences of unitary fusion categories, braided or not, are monoidally
isomorphic to unitary ones, and a fusion category underlies at most one unitary fusion category
up to unitary monoidal equivalence.

A unitary fusion category is `TensorCat.IsCStarFusion`: besides `f† ∘ f = 0` only for `f = 0` its
dagger has `f† ∘ f` positive, so that it is a C*-category.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [IsFusion ℂ D] [DaggerCategory D] [IsCStarFusion D]

/-- **Monoidal equivalences of unitary fusion categories can be made unitary.** A `ℂ`-linear
monoidal functor `F` between unitary fusion categories that is an equivalence of categories, and
need not respect the daggers, is monoidally naturally isomorphic to a unitary monoidal
equivalence.

Catalogue: qt-thm-w-monoidal-equivalences-of-unitary-fusion-categori
First proved or stated (we believe): Reutter (2023), Uniqueness of unitary structure for unitarizable fusion categories [preprint 2019].
See more: reutter-uniqueness-unitary-structure p.1
Convention: a unitary fusion category is a C*-category, as on the source's p.6: `f† ∘ f` is positive in addition to vanishing only for `f = 0`; without this the statement is false, for daggers with twisted signs. -/
theorem exists_monoidalIso_isUnitaryMonoidalEquivalence (F : C ⥤ D) [F.Monoidal] [F.Additive]
    [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Monoidal) (η : F ≅ G),
      IsUnitaryMonoidalEquivalence G ∧ NatTrans.IsMonoidal η.hom := sorry

/-- **Unitary structures on a unitarizable fusion category are unique.** If the underlying
fusion categories of two unitary fusion categories are both `ℂ`-linearly monoidally equivalent to
one fusion category `E`, then there is a unitary monoidal equivalence between the two unitary
fusion categories.

Catalogue: qt-thm-w-unitary-structures-on-a-unitarizable-fusion-cate
First proved or stated (we believe): Reutter (2023), Uniqueness of unitary structure for unitarizable fusion categories [preprint 2019]; Ciamprone, Giannone, Pinzari (2021), Unitary coboundary weak quasi-Hopf algebras in the Kazhdan–Lusztig–Finkelberg theorem [independent proof].
See more: reutter-uniqueness-unitary-structure p.1
Convention: a unitary fusion category is a C*-category, as on the source's p.6: `f† ∘ f` is positive in addition to vanishing only for `f = 0`; without this the statement is false, for daggers with twisted signs. -/
theorem exists_isUnitaryMonoidalEquivalence_of_isTensorEquivalent {E : Type u₀}
    [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E] [IsFusion ℂ E]
    (h₁ : IsTensorEquivalent ℂ E C) (h₂ : IsTensorEquivalent ℂ E D) :
    ∃ (G : C ⥤ D) (_ : G.Monoidal), IsUnitaryMonoidalEquivalence G := sorry

/-- **Braided equivalences of unitary braided fusion categories can be made unitary.** A
`ℂ`-linear braided monoidal functor `F` between unitary braided fusion categories that is an
equivalence of categories admits a monoidal natural isomorphism to a unitary braided monoidal
equivalence.

Catalogue: qt-thm-w-reutter-s-theorem-braided-case-braided-equivalen
First proved or stated (we believe): Reutter (2023), Uniqueness of unitary structure for unitarizable fusion categories.
See more: reutter-uniqueness-unitary-structure p.2
Convention: a unitary fusion category is a C*-category, as on the source's p.6: `f† ∘ f` is positive in addition to vanishing only for `f = 0`; without this the statement is false, for daggers with twisted signs. The braiding is unitary by hypothesis, as in the definition on the source's p.7. -/
theorem exists_monoidalIso_isUnitaryBraidedEquivalence [BraidedCategory C] [BraidedCategory D]
    [IsUnitaryBraidedFusion C] [IsUnitaryBraidedFusion D] (F : C ⥤ D) [F.Braided] [F.Additive]
    [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : C ⥤ D) (_ : G.Braided) (η : F ≅ G),
      IsUnitaryMonoidalEquivalence G ∧ NatTrans.IsMonoidal η.hom := sorry

end TensorCat

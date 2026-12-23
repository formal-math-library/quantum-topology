/-
Dualizability in the Morita categories of tensor categories and of braided tensor categories.
-/
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.KDualizable
import Canon.PrTensor.Presentation
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Mathlib.Algebra.CharZero.Defs
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Dualizability of the Morita theories

Statements of Brochier, Jordan and Snyder about the symmetric monoidal Morita 3-category
`Tens` of tensor categories and the Morita 4-category `BrTens` of braided tensor categories
in the presentable setting, and about its sub-4-category `BrFus`, in the model of
`Canon.HigherCat`: a symmetric monoidal n-category is a functor from Segal's category `Γ`
to n-uple simplicial spaces that is symmetric monoidal and has complete n-fold Segal spaces
as values, and `PrTensor.TensPresentation`, `PrTensor.BrTensPresentation` say that its
cells, composition and monoidal product are those of the Morita theory. A statement about
`Tens`, `BrTens` or `BrFus` says that such a symmetric monoidal n-category exists and that
every one of them has the property.

* `PrTensor.exists_isBrFus_and_brFus_hasDuals`: in characteristic zero `BrFus` is a
  sub-4-category of `BrTens` and is fully dualizable.
* `PrTensor.exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals`:
  compact-preserving centered bimodule functors between finite semisimple centered bimodule
  categories have both adjoints, and `BrFus` is fully dualizable.
* `PrTensor.exists_tens_isKDualizable_and_exists_brTens_isKDualizable`: `Tens` is
  1-dualizable and `BrTens` is 2-dualizable.
* `PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter`: the ind-completion of a braided
  fusion category is invertible in `BrTens` exactly when its Müger centre is trivial.
-/

namespace PrTensor

open CategoryTheory HigherCat

universe u

/-- Let `k` be a field of characteristic zero. There is a sub-4-category `BrFus` of the
symmetric monoidal Morita 4-category `BrTens` of braided tensor categories over `k`, closed
under the monoidal product and under composition at each level, whose objects are the
braided fusion categories, whose 1-morphisms are the multifusion central algebras, whose
2-morphisms are the finite semisimple centered bimodule categories, whose 3-morphisms are
the centered bimodule functors that preserve compact objects and whose 4-morphisms are all
bimodule transformations between these; and `BrFus` is fully dualizable as a symmetric
monoidal 4-category: there is a symmetric monoidal complete 4-fold Segal space presented as
`BrFus` that has duals for objects and adjoints for 1-morphisms, 2-morphisms and
3-morphisms, and so has every symmetric monoidal complete 4-fold Segal space presented as
`BrFus`.

Catalogue: qt-thm-brfus-is-fully-4-dualizable

Convention: BrFus is given by its cells: a presentation is essentially surjective on cells of all dimensions, bijective on classes of top morphisms and matches identities, composites and products, so it fixes the Segal space up to equivalence; the claim is for every presented space; one is claimed to exist
First proved or stated (we believe): Brochier, Jordan, Snyder (2021), On dualizability of braided tensor categories. -/
theorem exists_isBrFus_and_brFus_hasDuals (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
        IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) ∧ HasDuals B) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
          Nonempty (BrTensPresentation S B) → HasDuals B :=
  sorry

/-- Let `k` be a field of characteristic zero, `A` and `B` braided fusion categories over `k`
and `C` and `D` two `A`–`B`-central algebras that are fusion categories; the endomorphisms of
the unit objects need not be scalars. Consider the 2-category of the finite semisimple centered
bimodule categories between `C` and `D`, the centered bimodule functors between them that
preserve compact objects, and the bimodule transformations. Every 1-morphism `F` of this
2-category has a left adjoint and a right adjoint in it. Consequently the Morita 4-category
`BrFus` of braided fusion categories over `k` is fully dualizable: it exists as a
sub-4-category of `BrTens`, a symmetric monoidal complete 4-fold Segal space presented as
`BrFus` exists, and every such space has duals for objects and adjoints for 1-morphisms,
2-morphisms and 3-morphisms.

Catalogue: qt-thm-centered-bimodule-functors-between-braided-fusion-categories

Convention: BrFus is given by its cells: a presentation is essentially surjective on cells of all dimensions, bijective on classes of top morphisms and matches identities, composites and products, so it fixes the Segal space up to equivalence; the claim is for every presented space; one is claimed to exist
First proved or stated (we believe): Brochier, Jordan, Snyder (2021), On dualizability of braided tensor categories. -/
theorem exists_adjunction_of_preservesCompactObjects_and_exists_brFus_hasDuals (k : Type u)
    [Field k] [CharZero k] :
    (∀ (A B : BrTensCat k) (C D : CentralAlg A B) (M N : CenteredBimod C D) (F : M ⟶ N),
        IsPrFusion k A.carrier → IsPrFusion k B.carrier →
        IsPrFusion k C.toTensCat.carrier → IsPrFusion k D.toTensCat.carrier →
        IsFiniteSemisimple k M.carrier → IsFiniteSemisimple k N.carrier →
        PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor →
        (∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction G F)) ∧
          ∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction F G)) ∧
      (∃ S : SubBrTens k, S.IsBrFus) ∧
        ∀ S : SubBrTens k, S.IsBrFus →
          (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
            IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B)) ∧
            ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
              Nonempty (BrTensPresentation S B) → HasDuals B :=
  sorry

/-- Let `k` be a field. The symmetric monoidal Morita 3-category `Tens` of tensor categories
over `k` in the presentable setting is 1-dualizable: a symmetric monoidal complete 3-fold
Segal space presented as `Tens` exists, and in every such space every object has a dual.
The symmetric monoidal Morita 4-category `BrTens` of braided tensor categories is
2-dualizable: a symmetric monoidal complete 4-fold Segal space presented as `BrTens` exists,
and in every such space every object has a dual and every 1-morphism has a left and a right
adjoint. The spaces of both Segal objects live in the universe above that of `k`, the
categories being large.

Catalogue: qt-cor-tens-is-1-dualizable-and-brtens-is-2-dualizable

Convention: Tens and BrTens are given by their cells: a presentation is essentially surjective on cells, bijective on classes of top morphisms and matches identities, composites and products, so it fixes the Segal space up to equivalence; each claim is for every presented space; one is claimed to exist
First proved or stated (we believe): Lurie (2009), On the classification of topological field theories [part 1]; Gwilliam, Scheimbauer (2018), Duals and adjoints in higher Morita categories [proof for pointed Morita categories]; Brochier, Jordan, Snyder (2021), On dualizability of braided tensor categories [statement]. -/
theorem exists_tens_isKDualizable_and_exists_brTens_isKDualizable (k : Type u) [Field k] :
    ((∃ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
        IsSymmetricMonoidalComplete T ∧ Nonempty (TensPresentation k T)) ∧
      ∀ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3, IsSymmetricMonoidalComplete T →
        Nonempty (TensPresentation k T) → IsKDualizable 1 T) ∧
      (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
        IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) ∧
        ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A →
          Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) → IsKDualizable 2 A :=
  sorry

/-- Let `k` be an algebraically closed field of characteristic zero and `A₀` a braided fusion
category over `k`. The ind-completion of `A₀` exists as a braided tensor category in the
presentable setting: there are such a category `X` and a braided `k`-linear functor from `A₀`
to `X` that exhibits `X` as the ind-completion of `A₀`. The Morita 4-category `BrTens` of
braided tensor categories over `k` exists as a symmetric monoidal complete 4-fold Segal
space. For every such `X`, in every such space presented as `BrTens`, the object of `X` is
invertible if and only if `A₀` is non-degenerate: every object of `A₀` whose double braiding
with every object is the identity is a finite direct sum of copies of the unit object. The
spaces of the Segal object live in the universe above that of `k`, the categories being
large.

Catalogue: qt-thm-newst-020

Convention: BrTens is given by its cells: a presentation is essentially surjective on cells of all dimensions, bijective on classes of top morphisms and matches identities, composites and products, so it fixes the Segal space up to equivalence; the claim is for every presented space; one is claimed to exist
First proved or stated (we believe): Freed, Teleman (c. 2012) [unpublished; semisimple modular case]; Walker (n.d.) [unpublished; semisimple modular case]; Brochier, Jordan, Safronov, Snyder (2021), Invertible braided tensor categories [full equivalence]. -/
theorem isInvertibleObj_iff_hasTrivialMugerCenter (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (A₀ : Type (u + 1)) [Category.{u} A₀] [Preadditive A₀] [Linear k A₀]
    [MonoidalCategory A₀] [BraidedCategory A₀] [TensorCat.IsFusion k A₀] :
    (∃ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
        (_ : I.Linear k), IsIndCompletion I) ∧
      (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
        IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) ∧
        ∀ (X : BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided] [I.Additive] [I.Linear k],
          IsIndCompletion I →
          ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A →
            ∀ P : BrTensPresentation (⊤ : SubBrTens k) A,
              IsInvertibleObj A (P.obj ⟨X, trivial⟩) ↔ TensorCat.HasTrivialMugerCenter A₀ :=
  sorry

end PrTensor

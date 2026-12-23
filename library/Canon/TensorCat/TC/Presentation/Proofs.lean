/-
The 3-category of finite tensor categories exists.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC
import Canon.TensorCat.TC.Presentation.Statements

/-!
# Existence of relative Deligne tensor products and of the 3-category

Proofs of `TensorCat.exists_tcPresentation` and of
`TensorCat.exists_composite_and_exists_tcPresentation`.
-/

namespace TensorCat

open CategoryTheory HigherCat

universe w

/-- Over a perfect field the symmetric monoidal 3-category of finite tensor categories exists.

Route: that of Douglas, Schommer-Pries and Snyder. Johnson-Freyd and Scheimbauer's construction
gives the Morita category of finitely cocomplete linear categories
(`ComparisonTheorems.TCPresentation.exists_isAlgRowsEmbedding`), and the 3-category is its part on the
finite tensor categories (`Supplements.exists_isTC`). As in the source, this part is closed under
composition by relative Deligne products, Theorem 2.2.17
(`Canon.FiniteBimoduleCat.exists_isComposite`), and under products because products of finite tensor
categories over a perfect field are rigid, Deligne's Proposition 5.17
(`Canon.FiniteTensorCat.exists_externalProduct`). The sources leave out that its cells are labelled
by finite tensor categories and their bimodules, which is
`Supplements.nonempty_presentation_of_isTC`. -/
theorem exists_tcPresentation_proved (k : Type w) [Field k] [PerfectField k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
      IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
        Nonempty (TCPresentation k A) :=
  TCPresentation.exists_presentation k

/-- Relative Deligne tensor products exist, and over a perfect field the 3-category.

Route: Douglas, Schommer-Pries and Snyder quote both parts. The first is Theorem 2.2.17, from their
paper on balanced tensor products: `TensorCat.FinBimodCat.exists_composite`. Departure: there the
product consists of bimodules over algebra objects, here of modules over the endomorphism algebra of
a pair of projective generators (`Canon.exists_isBimoduleComposite`). The second is Theorem 2.2.18,
from Johnson-Freyd and Scheimbauer: `TensorCat.exists_tcPresentation_proved`. -/
theorem exists_composite_and_exists_tcPresentation_proved (k : Type w) [Field k] :
    (∀ (B C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k B C) (N : FinBimodCat k C D),
        ∃ P : FinBimodCat k B D, Nonempty (FinBimodCat.Composite M N P)) ∧
      (∀ [PerfectField k],
        ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
          IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
            Nonempty (TCPresentation k A)) :=
  ⟨fun _ _ _ M N => FinBimodCat.exists_composite M N,
    fun {_} => exists_tcPresentation_proved k⟩

end TensorCat

/-
Existence of the symmetric monoidal 3-category of finite tensor categories, of relative
Deligne tensor products, and of the framed field theory of a fusion category.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.MonoidalFun
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.TC.Presentation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect

/-!
# The 3-category of finite tensor categories exists

Statements about the symmetric monoidal 3-category of finite tensor categories over a field
`k`, in the model of `Canon.HigherCat`: a symmetric monoidal 3-category is a functor `A` from
Segal's category `Γ` to 3-uple simplicial spaces that is symmetric monoidal and has complete
3-fold Segal spaces as values, and `TensorCat.TCPresentation k A` says that its cells,
composition and monoidal product are those of finite tensor categories.

* `TensorCat.exists_tcPresentation`: over a perfect field such an `A` exists (Johnson-Freyd
  and Scheimbauer).
* `TensorCat.exists_composite_and_exists_tcPresentation`: finite bimodule categories have
  relative Deligne tensor products, and over a perfect field the 3-category exists.
* `TensorCat.exists_framed_fieldTheory`: over an algebraically closed field, a fusion
  category of nonzero global dimension is the value at the point of a 3-framed fully
  extended field theory.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat

universe w

/-- Over a perfect field `k` there is a symmetric monoidal (3,3)-category of finite tensor
categories: a symmetric monoidal complete 3-fold Segal space whose objects are the finite
tensor categories over `k`, whose 1-morphisms are the finite bimodule categories, whose
2-morphisms are the right exact bimodule functors and whose 3-morphisms are the bimodule
transformations, these forming discrete spaces; 1-morphisms are composed by the relative
Deligne tensor product and the monoidal product is the Deligne tensor product.

Catalogue: qt-thm-3-category-of-finite-tensor-categories-tc
First proved or stated (we believe): Johnson-Freyd, Scheimbauer (2015), (Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories [underlying construction]; Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories [statement]. -/
theorem exists_tcPresentation (k : Type w) [Field k] [PerfectField k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
      IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
        Nonempty (TCPresentation k A) :=
  sorry

/-- Let `k` be a field. For finite tensor categories `B`, `C`, `D` over `k`, a finite
bimodule category `M` from `B` to `C` and a finite bimodule category `N` from `C` to `D`,
the relative Deligne tensor product of `M` and `N` over `C` exists as a bimodule category
from `B` to `D`. If moreover `k` is perfect, there is a symmetric monoidal 3-category whose
objects are the finite tensor categories over `k`, whose 1-morphisms are the finite
bimodule categories, whose 2-morphisms are the right exact bimodule functors and whose
3-morphisms are the bimodule transformations.

Catalogue: qt-thm-existence-of-relative-deligne-tensor-products-and-the-3-cate
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2014), The balanced tensor product of module categories [tensor product]; Johnson-Freyd, Scheimbauer (2015), (Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories [construction underlying the 3-category]; Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories [statement for the 3-category]. -/
theorem exists_composite_and_exists_tcPresentation (k : Type w) [Field k] :
    (∀ (B C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k B C) (N : FinBimodCat k C D),
        ∃ P : FinBimodCat k B D, Nonempty (FinBimodCat.Composite M N P)) ∧
      (∀ [PerfectField k],
        ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3,
          IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
            Nonempty (TCPresentation k A)) :=
  sorry

/-- Let `k` be an algebraically closed field and `C` a fusion category over `k` whose
global dimension is not zero. Then `C` is the value at the positively framed point of a
3-framed fully extended 3-dimensional field theory with values in the symmetric monoidal
3-category of finite tensor categories: there is a symmetric monoidal complete 3-fold Segal
space with a presentation as that 3-category, and for every presentation `P` of such a
space `A`, some symmetric monoidal functor `Z` from the 3-framed bordisms to `A` has a value
at the point equivalent to the object of `C`.

Catalogue: qt-cor-3-framed-field-theory-of-a-fusion-category-of-nonzero-global

Convention: sets are the types of the lowest universe: `k` is a set, `C` locally small; field theories are symmetric monoidal functors from the 3-framed bordisms of Calaque–Scheimbauer, not completed (the same into a complete target), as homotopy coherent maps of Γ-objects; the point has its standard framing.
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories. -/
theorem exists_framed_fieldTheory (k : Type) [Field k] [IsAlgClosed k]
    (C : FinTensorCat.{0, 0, 1} k) [RightRigidCategory C.carrier] [IsFusion k C.carrier]
    (hC : globalDim k C.carrier ≠ 0) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
          Nonempty (TCPresentation k A)) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation k A,
        ∃ Z : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj,
          IsEquivalentObj (A.obj (1 : ℕ))
            ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
            (P.obj C) :=
  sorry

end TensorCat

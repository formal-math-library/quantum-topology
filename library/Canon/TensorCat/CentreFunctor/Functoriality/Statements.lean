/-
Functoriality of the Drinfeld centre on indecomposable multi-tensor categories and bimodules.
-/
import Canon.FurtherNotions.IndecomposableTensorCat
import Canon.FurtherNotions.MonoidalBimodule
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.TensorCat.CentralBimoduleProduct
import Canon.TensorCat.Centralizer
import Canon.TensorCat.TC.Composite
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre as a functor

* `TensorCat.drinfeldCenter_endBimodule_functorial`: sending an indecomposable finite multi-tensor
  category to its Drinfeld centre and a finite bimodule category to its category of bimodule
  endofunctors is well defined on equivalence classes, preserves identities and turns relative
  Deligne products of bimodule categories into relative products of monoidal bimodules.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits FurtherNotions ComparisonTheorems.MonoidalBimodule

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- **Functoriality of the Drinfeld centre.** Over an algebraically closed field, `C ↦ Z(C)` and
`M ↦ Fun_{C|D}(M, M)` define a functor from the category of indecomposable finite multi-tensor
categories and equivalence classes of finite bimodule categories to that of finite braided tensor
categories and equivalence classes of finite monoidal bimodules:

* the centre of an indecomposable category is a finite tensor category, with its braiding;
* `Fun_{C|D}(M, M)` is a finite monoidal category, and equivalent bimodule categories have
  equivalent monoidal `Z(C)`–`Z(D)`-bimodules;
* the regular bimodule category `C` gives `Z(C)` with its identity bimodule structure;
* `M ⊠_D N` exists, and `Fun_{C|E}(M ⊠_D N, M ⊠_D N)` is, uniquely up to equivalence, the relative
  product over `Z(D)` of `Fun_{C|D}(M, M)` and `Fun_{D|E}(N, N)`.

In characteristic zero the functor takes multifusion categories to nondegenerate braided fusion
categories and nonzero semisimple bimodule categories, which compose, to closed multifusion
bimodules.

Catalogue: qt-thm-w-functoriality-of-the-drinfeld-centre-on-multifus

First proved or stated (we believe): Kong, Zheng (2015), The center functor is fully faithful.
See more: kong-zheng-center-functor-fully p.25
Convention: the first four clauses are the cited theorem, for finite multi-tensor categories, the last the text's, for multifusion ones. Composites are given by their universal properties. Categories are small; every finite category is equivalent to a small one. -/
theorem drinfeldCenter_endBimodule_functorial :
    (∀ C : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
      IsTensor k (linearMonoidalCat k C.carrier) ∧
        IsFiniteMonoidal k (linearMonoidalCat k C.carrier)) ∧
    (∀ (C D : FinTensorCat.{w, v, v} k) (M : FinBimodCat k C D), IsFiniteMonoidal k M.endCat ∧
      ∀ N : FinBimodCat k C D, M.IsEquivalent N → M.endBimodule.IsEquivalent N.endBimodule) ∧
    (∀ C : FinTensorCat.{w, v, v} k, (FinBimodCat.regular C).endBimodule.IsEquivalent
      (CentralBimodule.identity (linearMonoidalCat k C.carrier))) ∧
    (∀ C D E : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat D →
      ∀ (M : FinBimodCat k C D) (N : FinBimodCat k D E),
        (∃ P : FinBimodCat k C E, Nonempty (FinBimodCat.Composite M N P)) ∧
          ∀ P : FinBimodCat k C E, Nonempty (FinBimodCat.Composite M N P) →
            Nonempty
              (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule P.endBimodule) ∧
            ∀ R : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
                (linearMonoidalCat k E.carrier), IsFiniteMonoidal k R.carrier →
              Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule R) →
                R.IsEquivalent P.endBimodule) ∧
    (CharZero k →
      (∀ C : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C → IsMultifusion k C.carrier →
        IsFusion k (linearMonoidalCat k C.carrier) ∧
          HasTrivialMugerCenter (linearMonoidalCat k C.carrier)) ∧
      (∀ C D : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
        IsMultifusion k C.carrier → IsIndecomposableTensorCat D → IsMultifusion k D.carrier →
        ∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsMultifusion k M.endCat ∧ M.endBimodule.IsClosed) ∧
      ∀ C D E : FinTensorCat.{w, v, v} k, IsIndecomposableTensorCat C →
        IsMultifusion k C.carrier → IsIndecomposableTensorCat D → IsMultifusion k D.carrier →
        IsIndecomposableTensorCat E → IsMultifusion k E.carrier →
        ∀ (M : FinBimodCat k C D) (N : FinBimodCat k D E) (P : FinBimodCat k C E),
          IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
          IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) →
          Nonempty (FinBimodCat.Composite M N P) →
            IsSemisimple P.carrier ∧ (∃ p : P.carrier, ¬ IsZero p) ∧
            ∀ R : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
                (linearMonoidalCat k E.carrier),
              Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule R) →
                R.IsEquivalent P.endBimodule) :=
  sorry

end TensorCat

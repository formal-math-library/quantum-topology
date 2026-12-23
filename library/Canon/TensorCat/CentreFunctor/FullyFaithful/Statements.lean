/-
Full faithfulness of the Drinfeld centre functor on equivalence classes of bimodules.
-/
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.IndecomposableMultifusion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The centre functor is bijective on equivalence classes

* `TensorCat.endBimodule_classes_bijective`: for indecomposable multifusion categories `C` and
  `D`, sending a nonzero semisimple bimodule category to its category of bimodule endofunctors
  is a bijection from equivalence classes of such bimodule categories to equivalence classes of
  closed multifusion `Z(C)`–`Z(D)`-bimodules.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : FinTensorCat.{w, v, v} k}

/-- **The centre functor is fully faithful on equivalence classes.** Let `C` and `D` be
indecomposable multifusion categories over an algebraically closed field of characteristic
zero. For every nonzero semisimple finite `C`–`D`-bimodule category `M` the bimodule
`Fun_{C|D}(M, M)` over `Z(C)` and `Z(D)` is multifusion and closed; two such bimodule categories
are equivalent exactly when these bimodules are; and every closed multifusion
`Z(C)`–`Z(D)`-bimodule is equivalent to one of this form.

Convention: the bijection is stated as these three properties. Categories are small; every multifusion category and every finite semisimple bimodule category is equivalent to a small one.

Catalogue: qt-thm-w-kongzheng-full-faithfulness-of-the-drinfeld-cent
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory [fusion case]; Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [fusion case]; Kong, Zheng (2015), The center functor is fully faithful [multifusion case]. -/
theorem endBimodule_classes_bijective
    (hC : IsIndecomposableMultifusion k C.carrier)
    (hD : IsIndecomposableMultifusion k D.carrier) :
    (∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsMultifusion k M.endCat ∧ M.endBimodule.IsClosed) ∧
      (∀ M N : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) →
          (M.IsEquivalent N ↔ M.endBimodule.IsEquivalent N.endBimodule)) ∧
      ∀ P : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
          (linearMonoidalCat k D.carrier), IsMultifusion k P.carrier → P.IsClosed →
        ∃ M : FinBimodCat k C D, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
          P.IsEquivalent M.endBimodule :=
  sorry

end TensorCat

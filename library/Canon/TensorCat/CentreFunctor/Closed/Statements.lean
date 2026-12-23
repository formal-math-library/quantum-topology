/-
The category of bimodule endofunctors is a closed multifusion bimodule over the two centres.
-/
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.IndecomposableMultifusion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Closedness of the bimodule of bimodule endofunctors

* `TensorCat.oppositeEndBimodule_isClosed_and_isEquivalent`: for indecomposable multifusion
  categories and a nonzero semisimple bimodule category, the category of bimodule endofunctors
  is multifusion, the centre of it is the Deligne product of the two centres through the
  canonical functor, and this structure depends only on the equivalence class of the bimodule
  category.
-/

universe w v

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : FinTensorCat.{w, v, v} k}

/-- **The bimodule endofunctors form a closed multifusion bimodule over the centres.** Let `C`
and `D` be indecomposable multifusion categories over an algebraically closed field of
characteristic zero and `M` a nonzero semisimple finite `C`–`D`-bimodule category. Then
`E = Fun_{C|D}(M, M)`, with `F ⊗ G = G ∘ F`, is multifusion, and the canonical braided monoidal
functor from `Z(C) × Z(D)^rev` to `Z(E)`, which sends `(z, w)` to `m ↦ (z ⊙ₗ m) ⊙ᵣ w`, exhibits
`Z(E)` as the Deligne product of the two centres. Equivalent bimodule categories give
equivalent multifusion bimodules.

Convention: composition in `E` is read in diagrammatic order, which puts the reversed braiding on `Z(D)`. Categories are small; every multifusion category and every finite semisimple bimodule category is equivalent to a small one.

Catalogue: qt-thm-w-the-bimodule-functor-category-of-a-bimodule-is-a
First proved or stated (we believe): Etingof, Ostrik (2003), Finite tensor categories [equivalence of centres]; Etingof, Nikshych, Ostrik (2005), On fusion categories [the endofunctors are multifusion]; Kong, Zheng (2015), The center functor is fully faithful [closed bimodules]. -/
theorem oppositeEndBimodule_isClosed_and_isEquivalent
    (hC : IsIndecomposableMultifusion k C.carrier)
    (hD : IsIndecomposableMultifusion k D.carrier) :
    (∀ M : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsMultifusion k M.oppositeEndCat ∧ M.oppositeEndBimodule.IsClosed) ∧
      ∀ M N : FinBimodCat k C D, IsSemisimple M.carrier → (∃ m : M.carrier, ¬ IsZero m) →
        IsSemisimple N.carrier → (∃ n : N.carrier, ¬ IsZero n) → M.IsEquivalent N →
          M.oppositeEndBimodule.IsEquivalent N.oppositeEndBimodule :=
  sorry

end TensorCat

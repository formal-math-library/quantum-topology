/-
Braided equivalences of braided linear monoidal categories, as a property of a functor.
-/
import Canon.TensorCat.Functor

/-!
# Braided equivalences

* `TensorCat.IsBraidedEquivalence k F`: the braided monoidal functor `F` between braided
  `k`-linear monoidal categories is a braided equivalence.

Two categories are braided equivalent (`TensorCat.IsBraidedEquivalent`) exactly when some
functor between them, with some braided monoidal structure, is a braided equivalence. The
property of the functor is needed to say where an equivalence takes a given object, as in
the classification of Tuba and Wenzl, whose equivalences take the object of the vector
representation to the object of the vector representation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

/-- A braided monoidal functor `F` between braided `k`-linear monoidal categories is a
**braided equivalence** (an equivalence of braided tensor categories) when it is a tensor
functor and an equivalence of categories. The braided monoidal structure of `F` is the
instance argument.

Convention: Definition 8.1.7 is for braided monoidal categories with no linear structure; on `k`-linear ones the equivalence is taken `k`-linear, the standard choice (Müger I p.6: equivalences of `k`-linear categories are `k`-linear; EGNO 4.2.5: tensor functors are); it is then faithful and exact.

See more: egno-tensor-categories p.213, egno-tensor-categories p.83, muger-subfactors-categories-i p.6 -/
def IsBraidedEquivalence (k : Type w) [Field k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] : Prop :=
  IsTensorFunctor k F ∧ F.IsEquivalence

end TensorCat

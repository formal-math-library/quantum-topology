import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.TensorCat.SimpleGroup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The pre-metric group of a pointed braided fusion category

In a pointed braided fusion category the isomorphism classes of simple objects form a finite
abelian group, and the braiding of a simple object with itself is a scalar that depends only on
its class.

## Main definitions

* `TensorCat.IsPreMetricGroupOf k C P`: the pre-metric group `P` is this group with this
  function.
-/

universe w v u x

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A pre-metric group `P = (A, q)` is the pre-metric group of a braided `k`-linear monoidal
category `C` when some family of objects identifies `A` with the group of isomorphism classes of
simple objects of `C` under the tensor product, every simple object being invertible, and the
braiding `c_{X,X}` of each object `X` in the class of `a` is `q a` times the identity of `X ⊗ X`.
The pre-metric group is determined up to isomorphism; it is given as a relation, as the existence
of `P` contains the theorem that the function `q` of a category is a quadratic form.

See more: dgno-braided-fusion-i p.18
See more: egno-tensor-categories p.221 -/
def IsPreMetricGroupOf (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (P : PreMetricGroup.{x} kˣ) : Prop :=
  ∃ f : Multiplicative P.carrier → C, IsGroupOfSimples f ∧
    ∀ (a : Multiplicative P.carrier) (X : C), Nonempty (X ≅ f a) →
      (β_ X X).hom = ((Additive.toMul (P.form a.toAdd) : kˣ) : k) • 𝟙 (X ⊗ X)

end TensorCat

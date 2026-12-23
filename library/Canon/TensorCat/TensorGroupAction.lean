/-
Actions of a group on a linear monoidal category by tensor autoequivalences.
-/
import Canon.TensorCat.Functor
import Canon.TensorCat.GroupAction

/-!
# Group actions on tensor categories

An action of a group `G` on a tensor category `C` over a field `k` is a monoidal functor from
the discrete monoidal category of `G` to the monoidal category of tensor autoequivalences of
`C`: every element of `G` acts by a tensor functor that is an equivalence, and the composites
are identified by isomorphisms of tensor functors, coherently.

* `TensorCat.TensorGroupAction k G C`: such an action.

The data and the coherence are those of `TensorCat.GroupAction G C`, an action on the monoidal
category `C`; what is added is that each element acts by a tensor functor over `k`. For an
equivalence this says that the functor is additive and `k`-linear.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w' w v u

/-- An action of the group `G` on the `k`-linear monoidal category `C` by tensor
autoequivalences: an action of `G` on the monoidal category `C` (for each `g` a monoidal
autoequivalence `F g`, for each pair an isomorphism of monoidal functors from `F g ∘ F h` to
`F (g * h)`, coherent for triples) in which every `F g` is a tensor functor over `k`. This is
a monoidal functor from the discrete monoidal category of `G` to the monoidal category whose
objects are the tensor autoequivalences of `C` and whose arrows are the isomorphisms of tensor
functors, with composition of functors as tensor product.

Convention: the category is any `k`-linear monoidal category, not only a tensor category; the conditions on the functors are those of `TensorCat.IsTensorFunctor`, of which faithfulness and exactness hold for every equivalence, so that what is asked beyond `TensorCat.GroupAction` is that each `F g` is additive and `k`-linear.

See more: dgno-braided-fusion-i p.38
See more: egno-tensor-categories p.103 -/
structure TensorGroupAction (k : Type w') [Field k] (G : Type w) [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] where
  /-- The action on the underlying monoidal category. -/
  action : GroupAction G C
  /-- Every element of the group acts by a tensor functor. -/
  isTensorFunctor (g : G) : IsTensorFunctor k (action.F g)

end TensorCat

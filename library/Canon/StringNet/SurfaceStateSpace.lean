import Canon.StringNet.LabelledStateSpace
import Canon.TensorCat.Simples
import Mathlib.Algebra.DirectSum.Module

/-!
# The Turaev–Viro state space of a surface

The state space of a cell decomposition of a closed oriented surface in the Turaev–Viro model
of a spherical fusion category `C` is the sum of the state spaces of the labelled surface,
`StringNet.labelledStateSpace`, over the labellings of the edges by simple objects, one
labelling from every class of labellings that are isomorphic edge by edge.

## Main definitions

* `StringNet.surfaceStateSpace`: the state space `H(N)` of a combinatorial map `N`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct DirectSum

/-- The Turaev–Viro state space `H(N)` of a surface, for a spherical fusion category `C` over
the field `k`. Here `M` is a combinatorial map, the combinatorial form of a cell decomposition
of a closed oriented surface, with an orientation `o` of its edges and a first side `base.1 f`
among the sides of every face `f`. Two labellings of the edges by simple objects are
equivalent when their objects are isomorphic on every edge, so a class of labellings is a
function `l` from the edges to the isomorphism classes of simple objects of `C`, and its
representative takes the chosen representative `(l e).out` of the class `l e` on every edge
`e`. The state space is the vector space over `k` that is the direct sum, over the classes
`l`, of the state spaces `H(N, l)` of the surface labelled by the representative of `l`
(`StringNet.labelledStateSpace`): the tensor product over the faces of the spaces of morphisms
from the unit object to the product of the labels of the sides of the face, read
counterclockwise from its first side.

See more: kirillov-balsam-turaev-viro-extended-tqft p.16
See more: kirillov-string-net-turaev-viro p.10
Convention: the representative of a class of labellings takes on every edge the chosen object of its class; `o` and `base` go to `StringNet.labelledStateSpace`, and other choices of them give isomorphic spaces. -/
noncomputable def surfaceStateSpace (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) : ModuleCat.{max w v u t} k :=
  ModuleCat.of k
    (⨁ l : E → SimpleClass C, labelledStateSpace k M o base fun e => (l e).out)

end StringNet

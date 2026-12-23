import Canon.StringNet.ExtendedLabelledStateSpace
import Canon.TensorCat.Simples
import Mathlib.Algebra.DirectSum.Module

/-!
# The state space of an extended surface

The state space of a cell decomposition of a closed oriented surface with embedded discs
coloured by objects of the Drinfeld centre, in the Turaev–Viro model of a pivotal linear
monoidal category `C`, is the sum of the state spaces of the labelled surface,
`StringNet.extendedLabelledStateSpace`, over the labellings of the edges by simple objects,
one labelling from every class of labellings that are isomorphic edge by edge.

## Main definitions

* `StringNet.extendedStateSpace`: the state space `H(N, {Y_α})` of a combinatorial map some
  of whose faces are embedded discs coloured by objects of the Drinfeld centre.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct DirectSum

/-- The state space `H(N, {Y_α})` of a coloured extended surface in the Turaev–Viro model.
Here `M` is a combinatorial map, a cell decomposition of a closed oriented surface, with an
orientation `o` of its edges and a choice `base` of a first side `base.1 f` of every face `f`;
a face `f` with `Y f = some y` is an embedded disc coloured by the object `y` of the Drinfeld
centre of `C`, with marked point the vertex at which its first side starts, and a face with
`Y f = none` is an ordinary 2-cell. Two labellings of the edges by simple objects are
equivalent when their objects are isomorphic on every edge, so a class of labellings is a
function `l` from the edges to the isomorphism classes of simple objects of `C`, represented
by the chosen objects `(l e).out`. The state space is the vector space over `k` that is the
direct sum, over the classes `l`, of the state spaces `H(N, {Y_α}, l)` of the surface labelled
by the representative of `l` (`StringNet.extendedLabelledStateSpace`): the tensor product over
all faces of the spaces of morphisms from the unit object to the product of the labels of the
sides of the face, preceded for an embedded disc by the object under its colour.

See more: kirillov-balsam-turaev-viro-extended-tqft p.25
Convention: a class of labellings is represented by the chosen objects of its classes; `o`, `base`, `Y` as in `StringNet.extendedLabelledStateSpace`: `Y f = some y` is an embedded disc coloured by `y`, read from the vertex where its side `base.1 f` starts; `C`: any pivotal linear monoidal category. -/
noncomputable def extendedStateSpace (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) :
    ModuleCat.{max w v u t} k :=
  ModuleCat.of k
    (⨁ l : E → SimpleClass C, extendedLabelledStateSpace k M o base Y fun e => (l e).out)

end StringNet

import Canon.StringNet.Basic
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The state space of a labelled extended surface

An extended surface is a surface with finitely many embedded discs, each with a marked point
on its boundary, and a colouring of it puts an object of the Drinfeld centre of a pivotal
monoidal category `C` on every embedded disc. In the Turaev–Viro model, a cell decomposition
of a closed oriented extended surface in which the embedded discs are 2-cells and the marked
points are vertices, with objects of `C` on its edges, has a state space: a 2-cell contributes
the space of morphisms from the unit object to the product of the labels of its sides,
preceded, for an embedded disc, by the object under its colour, and the sides of an embedded
disc are read from its marked point.

## Main definitions

* `StringNet.extendedLabelledStateSpace`: the state space `H(N, {Y_α}, l)` of a coloured
  extended surface with objects `l e` on its edges.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous
open scoped TensorProduct

/-- The word of a 2-cell of an extended surface whose sides have the product `W`: the word `W`
for an ordinary 2-cell, and for an embedded disc coloured by the object `y` of the Drinfeld
centre the object under `y` followed by `W`. -/
def discWord {C : Type u} [Category.{v} C] [MonoidalCategory C] : Option (Center C) → C → C
  | none, W => W
  | some y, W => y.1 ⊗ W

/-- The state space `H(N, {Y_α}, l)` of a coloured extended surface with labelled edges in the
Turaev–Viro model. Here `M` is a combinatorial map, a cell decomposition of a closed oriented
surface, `o` an orientation of its edges, `l e` an object of `C` on every edge `e`, and `base`
a choice of a first side `base.1 f` of every face `f`. A face `f` with `Y f = some y` is an
embedded disc coloured by the object `y` of the Drinfeld centre of `C`, with marked point the
vertex at which its first side starts; a face with `Y f = none` is an ordinary 2-cell. The
state space is the vector space over `k` that is the tensor product over all faces `f` of the
spaces `H(f, l)`. For an ordinary 2-cell this is the space of morphisms from the unit object
to the product `l(e₁) ⊗ ⋯ ⊗ l(eₙ)` of the labels of the sides `e₁, …, eₙ` of `f`,
counterclockwise from its first side: the positive dart of an edge contributes its label, the
other dart the right dual of the label. For an embedded disc coloured by `y` it is the space
of morphisms from the unit object to `Y ⊗ l(e₁) ⊗ ⋯ ⊗ l(eₙ)`, with `Y` the object of `C`
under `y` and the sides read counterclockwise from the marked point. The category is pivotal,
so the spaces of morphisms from the unit object are cyclically invariant: the first side of an
ordinary 2-cell does not matter, up to isomorphism.

See more: kirillov-balsam-turaev-viro-extended-tqft p.25
Convention: `Y f = some y`: face `f` is an embedded disc coloured by `y`, marked at the vertex where its first side `base.1 f` starts; labels sit on the positive darts of `o`; `C` is any pivotal linear monoidal category, as spherical fusion; another first side of an ordinary 2-cell gives an isomorphic space. -/
noncomputable def extendedLabelledStateSpace (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (l : E → C) :
    ModuleCat.{max w v t} k :=
  ModuleCat.of k
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f)))))

end StringNet

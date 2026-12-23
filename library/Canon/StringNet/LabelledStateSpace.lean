import Canon.StringNet.Basic
import Canon.TensorCat.SphericalFusion
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The state space of a labelled surface

In the Turaev–Viro model of a spherical fusion category `C`, a cell decomposition of a closed
oriented surface whose edges are labelled by objects of `C` has a state space: every 2-cell
contributes the space of morphisms from the unit object to the product of the labels of its
sides, and the state space of the labelled surface is the tensor product of these spaces over
the 2-cells. The state space of the cell decomposition, `StringNet.surfaceStateSpace`, is the
sum of these spaces over the labellings by simple objects.

## Main definitions

* `StringNet.labelledStateSpace`: the state space `H(N, l)` of a combinatorial map `N` with
  objects `l e` on its edges.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

/-- The state space `H(N, l)` of a labelled surface in the Turaev–Viro model of a spherical
fusion category `C` over the field `k`. Here `M` is a combinatorial map, the combinatorial form
of a cell decomposition of a closed oriented surface, `o` is an orientation of its edges,
`l e` is an object of `C` on every edge `e` and `base.1 f` is a side of every face `f`, its
first side. The state space is the vector space over `k` that is the tensor product, over the
faces `f` of `M`, of the state spaces `H(f, l)` of the faces. The state space of the face `f`
is the space of morphisms from the unit object to the product `l(e₁) ⊗ ⋯ ⊗ l(eₙ)` of the
labels of the sides `e₁, …, eₙ` of `f`, read counterclockwise from its first side: a side that
is the positive dart of its edge contributes the label of the edge, and a side that is the
other dart contributes the right dual of the label.

See more: kirillov-string-net-turaev-viro p.10
Convention: a labelling with `l(ē) = l(e)*` is given by its objects on the positive darts of `o`; the sides of a face are read from a chosen first side, and another choice gives an isomorphic space; the product over the sides ends with a factor `𝟙_ C`. -/
noncomputable def labelledStateSpace (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (l : E → C) : ModuleCat.{max w v t} k :=
  ModuleCat.of k (⨂[k] f : F, (𝟙_ C ⟶ listObj (leg M o l) (walk M (base.1 f))))

end StringNet

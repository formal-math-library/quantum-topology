/-
Admissible string-net labellings of a triangulated surface.
-/
import Canon.CombinatorialMap.Branching
import Canon.StringNet.Basic
import Canon.TensorCat.Simples

/-!
# Admissible string-net labellings

Let `C` be a fusion category and let `M` be a combinatorial map whose faces are triangles: a
triangulation of a closed oriented surface. The graph dual to the triangulation has a node in
every triangle and an edge across every edge of the triangulation, so that three dual edges meet
at every node. A string-net labelling gives every dual edge a direction and a class of simple
objects of `C`; the same dual edge with the other direction carries the dual class. Such a
labelling is admissible when the three labels around every node, read for the directions that
leave the node, admit a non-zero morphism from the unit object to their product.

## Main definitions

* `StringNet.outwardLabel`: the label of a dual edge read for the direction that leaves a given
  triangle.
* `StringNet.IsAdmissibleLabeling`: the admissible string-net labellings of a triangulation.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The label of the dual edge across the dart `d`, read for the direction in which this dual
edge leaves the face on the left of `d`: the label `l e` of the edge `e` of `d` when `d` is the
positive dart of `e`, so that the chosen direction of the dual edge is this one, and the dual
class of `l e` otherwise. -/
noncomputable def outwardLabel (o : Orientation M) (l : E → SimpleClass C) (d : D) :
    SimpleClass C :=
  if o.1 d = true then l (M.edge d) else SimpleClass.dual k (l (M.edge d))

/-- The **admissible string-net labellings** of a triangulation of a closed oriented surface,
for a fusion category `C` over the field `k`. The triangulation is the combinatorial map `M`.
Its dual graph `M.dual` has a node in every triangle and an edge across every edge of `M`, and
`M` is a triangulation when three dual edges leave every node. A string-net labelling is a
class `l e` of simple objects of `C` for every edge `e` of `M`, together with the orientation
`o` of the dual edges: the dual edge across `e` is directed from the triangle on the left of
the positive dart of `e` to the triangle on the other side. The labelling is admissible when
the following holds at the node of every triangle. Direct the three dual edges at the node away
from it, which replaces by its dual class the label of an edge that was directed towards the
node, and read the three labels `x`, `y`, `z` counterclockwise around the node, starting with
any of the three. Then there is a non-zero morphism from the unit object to `x ⊗ y ⊗ z`, the
product of the chosen objects of the three classes.

See more: standard textbooks
Convention: a triangulation is a map `M` with `M.dual` trivalent (triangles may share several sides); for other maps no labelling is admissible. The condition is imposed for each of the three first edges at a node, so a pivotal structure, for which the three conditions agree, is not used. -/
def IsAdmissibleLabeling (o : Orientation M) (l : E → SimpleClass C) : Prop :=
  M.dual.IsTrivalent ∧
    ∀ d : D, ∃ φ : 𝟙_ C ⟶ (outwardLabel k M o l d).out ⊗
      (outwardLabel k M o l (M.dual.rot d)).out ⊗
        (outwardLabel k M o l (M.dual.rot (M.dual.rot d))).out, φ ≠ 0

end StringNet

import Canon.Lemmas.StringNet.CylinderCells
import Canon.StringNet.StateSpace

/-!
# The state-sum operator of a cylinder

Let `M` be a combinatorial map, the combinatorial form of a cell decomposition `Δ` of a closed
oriented surface `Σ`; the category `C` is spherical and fusion, and its ground field `k` is
algebraically closed with characteristic `0`. The state space of `Δ` is the
direct sum, over the labellings of the edges by simple objects, of the tensor products over the
faces of the spaces of vertex colours. This file defines the operator on the state space that
the Turaev–Viro state sum assigns to the cylinder `Σ × [0, 1]` with the product decomposition
`Δ × [0, 1]`.

## Main definitions

* `StringNet.cylinderStateSum`: the state-sum operator of the cylinder, for a first side of
  every face and a choice of square roots of the dimensions of the simple objects, the same on
  dual classes.
* `StringNet.weightedCylinderSum`: the same sum with arbitrary weights of the classes of simple
  objects in the place of the square roots.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The state sum of the cylinder over the surface of the combinatorial map `M`, with the
product cell decomposition, for arbitrary weights `r` of the classes of simple objects in the
place of the square roots of their dimensions: an operator on the state space of `M`. A vector
with the labelling `l` goes to the sum, over the labellings `l'` of the top edges and the
labellings `κ` of the vertical edges, of its image under the prisms: the vertex colours with a
loop coloured `κ v` around every vertex `v` (`StringNet.loopsTensor`), followed by the sum over
dual bases of the vertical 2-cells (`StringNet.project`), which changes the colour
`(κ s)ᘁ ⊗ l e ⊗ κ t` across an edge `e` from `s` to `t` to `l' e`. The weights are the inverse
of the sum of the squares of the dimensions of the simple objects for every vertex, the
dimension of `κ v` for the vertical edge over `v`, and `r (l e)` and `r (l' e)` for the bottom
and the top edge over `e`. -/
noncomputable def weightedCylinderSum (base : F → D) (r : SimpleClass C → k) :
    labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M o base :=
  open Classical in
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
    DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M o base) fun l =>
      ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
        ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r (l e) * r (l' e)) •
          (labelIncl k C M o base l' ∘ₗ
            project k M o base (loopColour o (fun v => (κ v).out) fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            loopsTensor k M o base (fun v => (κ v).out) fun e => (l e).out)

/-- The operator `A = Z(Σ × [0, 1])` that the Turaev–Viro state sum of a spherical fusion
category `C` assigns to the cylinder over the closed surface `Σ` of the combinatorial map `M`,
on the state space of `M`, for a side `base f` of every face `f`, at which the reading of the
face starts, and a choice `r` of square roots of the dimensions of the simple objects, the same
for a class and its dual class; the ground field is algebraically closed with characteristic
zero. The surface carries nothing besides its cell decomposition. The cylinder has the product
decomposition: a prism over every face, a vertical 2-cell over every edge and a vertical edge
over every vertex. A vector with the labelling `l` goes to the sum, over the labellings `l'` of
the top edges and the labellings `κ` of the vertical edges, of its image under the prisms, the
vertex colours with a loop coloured `κ v` around every vertex `v`, followed by the sum over dual
bases of the vertical 2-cells, which changes the colours to `l'`. The weights are `D⁻²` for
every vertex, `D²` the sum of the squares of the dimensions of the simple objects, which is not
zero (a factor `D⁻¹` for each of the two boundary vertices of the vertical edge), the dimension
of `κ v` for the interior edge over `v`, and the square roots `r (l e)` and `r (l' e)` of the
dimensions of the labels of the boundary edges.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.11
Convention: the state sum is taken for the product cell decomposition of the cylinder, as the source's operator does not depend on the decomposition; no value of the square root at the unit class is asked, and another choice of the square roots gives a conjugate operator. -/
noncomputable def cylinderStateSum [CharZero k] [IsSpherical C]
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M o base →ₗ[k] stateSpace k C M o base :=
  weightedCylinderSum k M o base.1 r.1

end StringNet

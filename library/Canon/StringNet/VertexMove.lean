import Canon.Lemmas.StringNet.VertexMoveCells
import Canon.StringNet.Cylinder

/-!
# The state sums of the erasure and of the addition of a vertex

Let `M` be a combinatorial map, the combinatorial form of a cell decomposition of a closed
oriented surface `Σ`, and `M'` the map `M` with a vertex of valency two erased. This file
defines the operators between the state spaces of `M` and `M'` that the Turaev–Viro state sum
assigns to the cylinder `Σ × [0, 1]` with `M` on one end and `M'` on the other, for a spherical
fusion category over an algebraically closed field of characteristic zero and a choice of square
roots of the dimensions of its simple objects and of the sum of their squares.

## Main definitions

* `StringNet.eraseVertexStateSum`: the state-sum operator of the cylinder from `M` to `M'`.
* `StringNet.addVertexStateSum`: the state-sum operator of the cylinder from `M'` to `M`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The operator that the Turaev–Viro state sum assigns to the cylinder `Σ × [0, 1]` from the
cell decomposition `M` of the closed oriented surface `Σ` to the decomposition `M'` with a
vertex of valency two erased, from the state space of `M` to the state space of `M'`. The
cylinder is cut into three layers, as for `StringNet.addVertexStateSum` upside down: the product
decomposition over `M`, whose state sum is `StringNet.cylinderStateSum`; the cells that the
erasure of the vertex adds on top of it, a 3-cell over each of the two faces at the erased
vertex and, between them, a 2-cell with two sides, the two edges at the vertex and the edge of
`M'` made of them; and the product decomposition over `M'`. By the gluing axiom the state sum
of the three layers glued is the composite of their operators (Balsam and Kirillov,
Theorem 4.4 (1)). The weights are those of Balsam and Kirillov: the labels of the edges of `M`
and of `M'`, edges of the boundary of the cells of the move, have the chosen square roots `r i`
of their dimensions, the same for dual objects, and the erased vertex, a vertex of the boundary
of these cells, has the inverse of the chosen square root `Dg` of the sum of the squares of the
dimensions of the simple objects. A dart of `M'` has the sign that it has in `M`, and the first
side of a face of `M'` is its first side in `M`.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: `f_{∆,∆′}` in the first special case of the proof of Lemma 5.2, M1: `∆′` is `∆` less a vertex of valency 2; `StringNet.IsTransition` composes the moves to `f` of any two. The cylinder, free in the source: products at both ends, move cells between. Orientations and first sides match. -/
noncomputable def eraseVertexStateSum [CharZero k] [IsSpherical C] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    stateSpace k C M o ⟨base, face_base_of_compatible h hbase hbase'⟩ →ₗ[k]
      stateSpace k C M' o' ⟨base', hbase'⟩ :=
  cylinderStateSum k M' o' ⟨base', hbase'⟩ r ∘ₗ
    weightedEraseVertex k h ho hbase hbase' r.1 Dg.1 ∘ₗ
    cylinderStateSum k M o ⟨base, face_base_of_compatible h hbase hbase'⟩ r

/-- The operator that the Turaev–Viro state sum assigns to the cylinder `Σ × [0, 1]` from the
cell decomposition `M'` of the closed oriented surface `Σ` to a decomposition `M` with one more
vertex, of valency two, on an edge of `M'`, from the state space of `M'` to the state space of
`M`. The cylinder is cut into three layers: the product decomposition over `M'`, whose state
sum is `StringNet.cylinderStateSum`; the cells that the addition of the vertex adds on top of
it, those of `StringNet.eraseVertexStateSum` upside down; and the product decomposition over
`M`. The weights are those of Balsam and Kirillov: the labels of the edges of `M'` and of `M`,
edges of the boundary of the cells of the move, have the chosen square roots `r i` of their
dimensions, the same for dual objects, and the new vertex, a vertex of the boundary of these
cells, has the inverse of the chosen square root `Dg` of the sum of the squares of the
dimensions of the simple objects. By the gluing axiom the state sum of the three layers glued
is the composite of their operators (Balsam and Kirillov, Theorem 4.4 (1)).
A dart of `M'` has the sign that it has in `M`, and the first side of a face of `M'` is its
first side in `M`, as for `StringNet.eraseVertexStateSum`.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: `f_{∆′,∆}` in that special case of the proof of Lemma 5.2, the move reversed: a vertex of valency 2 is added on an edge; `StringNet.IsTransition` composes the moves to `f` of any two. The cylinder, free in the source: products at both ends, move cells between. Orientations and first sides match. -/
noncomputable def addVertexStateSum [CharZero k] [IsSpherical C] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    stateSpace k C M' o' ⟨base', hbase'⟩ →ₗ[k]
      stateSpace k C M o ⟨base, face_base_of_compatible h hbase hbase'⟩ :=
  cylinderStateSum k M o
    ⟨base, face_base_of_compatible h hbase hbase'⟩ r ∘ₗ
    weightedAddVertex k h ho hbase hbase' r.1 Dg.1 ∘ₗ
    cylinderStateSum k M' o' ⟨base', hbase'⟩ r

end StringNet

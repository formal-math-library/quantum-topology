import Canon.Lemmas.StringNet.EdgeAdd
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.StateSpace
import Canon.StringNet.Cylinder

/-!
# The move that erases an edge of a cell decomposition

Two cell decompositions of a closed oriented surface are joined by a chain of two elementary
moves and their inverses. This file treats the move M2, which erases an edge with two different
faces on its two sides: `M'` is the combinatorial map `M` with the edge of the dart `d`
erased. The surface of `M` is the surface of `M'`, with the same vertices, so the string-net
spaces of the two maps are two presentations of one space, and the Turaev–Viro state sum of
the cylinder over the surface, cut into cells that restrict to `M` on one end and to `M'` on
the other, gives operators between the state spaces of the two maps, one in each direction.

Graphs and states are written with an orientation of the edges and a first side of every face.
The definitions ask for orientations and first sides of the two maps that match. These exist for
every erasure and every orientation of `M`. For the orientations and first sides of two such
choices there are isomorphisms between the spaces, and the three maps commute with them.

## Main definitions

* `StringNet.eraseEdgeNet`: the map of string-net spaces that reads a coloured graph dual to
  `M` as a coloured graph dual to `M'`.
* `StringNet.eraseEdgeStateSum`: the state-sum operator of the cylinder from `M` to `M'`, from
  the state space of `M` to the state space of `M'`.
* `StringNet.addEdgeStateSum`: the state-sum operator of the cylinder from `M'` to `M`, from
  the state space of `M'` to the state space of `M`.
* `StringNet.weightedEraseEdge`, `StringNet.weightedAddEdge`: the operators of the 3-cell that
  the two cylinders have on top of the product decomposition, for any weights of the classes of
  simple objects.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

section Net

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The map of string-net spaces for the move that erases an edge of a cell decomposition:
`M'` is the combinatorial map `M` with the edge of the dart `d` erased, an edge with two
different faces on its two sides. The two maps have the same vertices, and the string-net
space of the surface without the vertices of `M` is sent to that of the surface without the
vertices of `M'` by reading a coloured graph dual to `M` as a graph dual to `M'`: the strand
across the erased edge lies inside the new face, so the two vertices at its ends are
contracted along it to the vertex in the new face, and the other strands and vertices are
kept (`StringNet.eraseEdgeGraph`).

The orientations of the edges and the first sides of the faces of the two maps are
compatible: a dart of `M'` has the sign that it has in `M`; the darts `d` and `flip d` are
the first sides of their faces; the first side of the new face of `M'` is the side after `d`,
and every other face of `M'` has the first side that it has in `M`; the first side of every
face of `M'` is a side of that face. These conditions only normalise auxiliary choices: they can
be met for every erasure and every orientation of `M`, and two ways to meet them give maps that
commute with the isomorphisms between the spaces for the two choices.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: the two spaces are the string-net space of one surface without the same points, spanned by graphs in normal form for the two decompositions; a graph goes to the same graph. The edge is regular, as in M2 of Balsam–Kirillov; loops follow by composing moves. Matching orientations, first sides exist. -/
noncomputable def eraseEdgeNet (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    space k C M o base →ₗ[k] space k C M' o' base' :=
  lift
    (fun X ψ => mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).1
      (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).2)
    (fun X _ _ _ f hψ hf => mk_eraseEdgeVertex_add h ho hd hd' hbase hbase' X f hψ hf)
    (fun X _ _ f c hψ hf => mk_eraseEdgeVertex_smul h ho hd hd' hbase hbase' X f c hψ hf)
    (fun _ _ g ψ => mk_eraseEdgeVertex_slide h ho hd hd' hbase hbase' g ψ)

end Net

section Erase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The operator of the 3-cell that is added on top of the cylinder over the surface of the map
`M` when an edge of `M` with two different faces on its two sides is erased, from the state
space of `M` to the state space of the map `M'` without that edge, for a weight `r i` of every
class `i` of simple objects. The 3-cell lies between the two faces at the erased edge, with the
edge between them, and the new face of `M'`. A tensor product of vertex colours with the
labelling `l` goes to the tensor product in which the vertex colours of the two faces at the
erased edge are composed along the label of that edge (`StringNet.eraseEdgeTensor`), in the
summand of the labelling `l` restricted to the edges of `M'`, multiplied by the weight
`r (l e)` of the label of the erased edge `e`. In the state sum `r i` is a square root of the
dimension of `i`, and the erased edge, an edge of the boundary before the cell is added and an
interior edge after, gets its second square root here. -/
noncomputable def weightedEraseEdge (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) :
    labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base' :=
  open Classical in
  DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
    r (l (M.edge d)) •
      (labelIncl k C M' o' base' (fun e => l (h.edgeMap e)) ∘ₗ
        eraseEdgeTensor k h ho hd hd' hbase hbase' fun e => (l e).out)

end Erase

section Add

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The operator of the 3-cell that is added on top of the cylinder over the surface of the map
`M'` when an edge is added across a face of `M'`, from the state space of `M'` to the state
space of the map `M` with that edge, for a weight `r i` of every class `i` of simple objects.
The cell is that of `StringNet.weightedEraseEdge`, upside down. The summand of a labelling `l`
of the edges of `M` receives the summand of the restriction of `l` to the edges of `M'`, by the
sum over dual bases that cuts the vertex colour of the face crossed by the new edge into the
vertex colours of the two faces at the new edge (`StringNet.addEdgeTensor`), multiplied by the
weight `r (l e)` of the label of the new edge `e`. In the state sum `r i` is a square root of
the dimension of `i`, the weight of a label of an edge of the boundary. The sum over the
labellings is finite, since a fusion category has finitely many classes of simple objects. -/
noncomputable def weightedAddEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) :
    labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base :=
  ∑ᶠ l : E → SimpleClass C, r (l (M.edge d)) •
    (labelIncl k C M o base l ∘ₗ
      addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out) ∘ₗ
      labelProj k C M' o' base' fun e => l (h.edgeMap e))

end Add

section StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The Turaev–Viro state-sum operator of the cylinder `Σ × [0, 1]` from a cell decomposition of
the closed oriented surface `Σ`, the combinatorial map `M`, to the decomposition `M'` that is `M`
with an edge between two different faces erased: a linear map from the state space of `M` to the
state space of `M'`. Here `r i` is the chosen square root of the dimension of the simple object `i`
in a spherical fusion category, the same for dual objects, so that the weight does not depend on
the orientations of the edges. The cylinder is cut into the product decomposition over `M`, whose
state sum is `StringNet.cylinderStateSum`, and one 3-cell on top of it, between the two faces of
`M` at the erased edge and the new face of `M'`, whose operator is `StringNet.weightedEraseEdge`;
the interior edges of this decomposition are the edges over the vertices of `M` and the erased
edge, and all vertices lie on the boundary. By the gluing axiom the state sum of the two pieces
glued is the composite of their operators (Balsam and Kirillov, Theorem 4.4 (1)), and another cell
decomposition of the cylinder with the same ends has the same state sum (Theorem 4.4 (2)). For two
decompositions joined by a chain of moves the state sum of the cylinder is the composite of such
steps.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: `f_{∆,∆′}` in the second of the two special cases of the proof of Lemma 5.2, M2: `∆′` is `∆` less a regular edge between two cells; `StringNet.IsTransition` composes moves to `f` of any two. The cylinder, free in the source: product over `∆`, one cell. Orientations, first sides: match. -/
noncomputable def eraseEdgeStateSum [CharZero k] [IsSpherical C]
    (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M o ⟨base, EraseCompatible.face_base ⟨h, ho, hd, hd', hbase', hbase⟩⟩ →ₗ[k]
      stateSpace k C M' o' ⟨base', hbase'⟩ :=
  weightedEraseEdge k h ho hd hd' hbase hbase' r.1 ∘ₗ cylinderStateSum k M o
    ⟨base, EraseCompatible.face_base ⟨h, ho, hd, hd', hbase', hbase⟩⟩ r

/-- The Turaev–Viro state-sum operator of the cylinder `Σ × [0, 1]` from a cell decomposition of
the closed oriented surface `Σ`, the combinatorial map `M'`, to the decomposition `M` that is `M'`
with an edge added across a face: a linear map from the state space of `M'` to the state space of
`M`. Here `r i` is the chosen square root of the dimension of the simple object `i` in a spherical
fusion category, the same for dual objects. The cylinder is cut into the product decomposition over
`M'`, whose state sum is `StringNet.cylinderStateSum`, and one 3-cell on top of it, between the
face of `M'` crossed by the new edge and the two faces of `M` at that edge, whose operator is
`StringNet.weightedAddEdge`; the interior edges of this decomposition are the edges over the
vertices of `M'`, and all vertices lie on the boundary. Another cell decomposition of the cylinder
with the same ends has the same state sum (Balsam and Kirillov, Theorem 4.4 (2)). This is the step,
in a chain of moves between two decompositions, that is inverse to the erasure of an edge.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.11
Convention: `f_{∆′,∆}` in that special case of the proof of Lemma 5.2, M2 reversed: a regular edge is added across a cell of `∆′`; `StringNet.IsTransition` composes moves to `f` of any two. The cylinder, free in the source: product over `∆′`, one cell. Orientations, first sides: match. -/
noncomputable def addEdgeStateSum [CharZero k] [IsSpherical C]
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M' o' ⟨base', hbase'⟩ →ₗ[k]
      stateSpace k C M o ⟨base, EraseCompatible.face_base ⟨h, ho, hd, hd', hbase', hbase⟩⟩ :=
  weightedAddEdge k h ho hd hd' hbase hbase' r.1 ∘ₗ cylinderStateSum k M' o' ⟨base', hbase'⟩ r

end StateSum

end StringNet

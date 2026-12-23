import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.CylinderTrivial
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.EdgeMoveFlip
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.EdgeNetLoops
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.PointedSkelAnnulus
import Canon.Lemmas.StringNet.PointedSkelRoots
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.ThetaBigonFlip
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.Lemmas.StringNet.VertexMoveCylinder
import Canon.Lemmas.StringNet.WeightedDualGraphMap
import Canon.StringNet.EdgeMove

/-!
# Tests for the move that erases an edge of a cell decomposition

The general tests give the values of the map of string-net spaces and of the operator of the 3-cell
of the erasure of an edge, for any weights `r i` of the classes of simple objects, and the
properties that make the operator the map of string-net spaces read in the state spaces: the map of
string-net spaces is bijective and carries loops around the vertices to loops around the vertices,
and the operator followed by the map from the state space to the string-net space is that map
followed by the map of string-net spaces. For a fusion category this determines the operator, and
the operator of the addition of the edge is its inverse: the tests give its components, prove that
the two operators are inverse to each other when the numbers `r i` are square roots of the
dimensions, and that the operator of the addition of an edge is determined by the inverse of the
map of string-net spaces.

The other tests use the pointed category `TensorCat.PointedSkel k A` of a group `A`, whose
objects are the elements of `A` and whose morphisms are scalars: a coloured graph dual to a cell
decomposition is a labelling of the edges by elements of `A` with a scalar at every face.

* The image of the class of a labelling has the labels of the edges that are left and the
  product of the scalars, times the scalar of the pivotal structure at the label of the erased
  edge when the strand across it is read against its direction.
* The theta graph on the sphere, two vertices joined by three edges, becomes two vertices
  joined by two edges when an edge is erased. The sphere without the two vertices is an annulus,
  and the classes of the loops around it labelled by the elements of the group are a basis of
  the string-net space for both decompositions. The map of string-net spaces sends the loop
  labelled `g` to the loop labelled `g`, and is bijective. The operator sends the vector of a
  labelling of the three edges to the vector of the labels of the two edges that are left,
  times the number `r` of the label of the erased edge: it is bijective when no `r i` is zero,
  and not injective otherwise.

The tests of the auxiliary choices: for every erasure of an edge, every orientation of the old map
and every choice of sides of the new one there are orientations and first sides as the definitions
ask for them, so no erasure is left out; and the maps for two such choices, and for the two darts
that name the erased edge, correspond under the isomorphisms between the spaces for two choices,
for square roots with the same value on dual classes, which exist.

The tests of the reduction to moves with regular edges: the figure eight and one loop on the sphere,
the two decompositions before and after the erasure of a loop, are joined by the moves, so are any
two decompositions of one surface, and the composites of the state sums of the moves give an
operator for any two decompositions with any orientations and first sides. The erased edge of the
source (Balsam and Kirillov, move M2) is regular, and no case of the reduction is lost: on the
torus with one vertex cut into two triangles the diagonal is a loop, its erasure is not the move,
and this decomposition and the square have the composite operators in both directions.

In the pointed category of `ℤˣ` over `ℚ` with the pivotal structure of the sign character, a
graph whose strand across the erased edge is read against its direction and labelled `-1` has the
image with the coefficient `-1`.

The tests of the state sums `StringNet.eraseEdgeStateSum` and `StringNet.addEdgeStateSum` of the
cylinders between the two decompositions, for a spherical fusion category: a cylinder glued to
a cylinder is a cylinder, the two state sums are inverse bijections between the ranges of the
state sums of the product cylinders, they are determined by the triangles of Lemma 5.2, and
these triangles commute. The opposite square roots of the dimensions give the opposite state
sums. For one class of simple objects the two state sums are bijections; for graded vector
spaces of a nontrivial group and the theta graph on the sphere neither is injective, so
neither is the operator of the 3-cell of the move alone.
-/

namespace StringNet

namespace EdgeMoveSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.PointedSkel CombinatorialMapB
  PivotalCategoryB

universe w v u t

/-! ### The first sides of the faces and the edges of the new map -/

section FirstSides

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base : F → D} {base' : F' → D'}

/-- The hypotheses on the first sides of the faces of the two maps leave no face of the old map
with a first side on another face: the first side of every face of the old map is a side of
that face. -/
theorem face_base (h : M.IsEdgeErasure M' ι d) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (f : F) : M.face (base f) = f := by
  have hd0 : M.face (base (M.face d)) = M.face d := by rw [hd]
  have hd1 : M.face (base (M.face (M.flip d))) = M.face (M.flip d) := by rw [hd']
  obtain ⟨y, rfl⟩ := M.face_surjective f
  by_cases h1 : y = d
  · rw [h1]
    exact hd0
  by_cases h2 : y = M.flip d
  · rw [h2]
    exact hd1
  obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
  rcases (h.face_eq_iff (base' (M'.face x)) x).1 (hbase' (M'.face x)) with h3 | ⟨-, h3 | h3⟩
  · rcases hbase (M'.face x) with h4 | h4
    · have h5 : M.face (ι x) = M.face d := by
        rw [← h3, h4]
        exact ((M.face_eq_iff _ _).2
          (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm
      rw [h5]
      exact hd0
    · rw [← h3, h4]
  · rw [← h3]
    exact hd0
  · rw [← h3]
    exact hd1

/-- The labelling of the edges of the new map by the labels of the old one does not depend on
the ends chosen for the edges: an edge of the new map is, in the old map, the edge of each of
its two ends. -/
theorem edgeMap_edge (h : M.IsEdgeErasure M' ι d) (x : D') :
    h.edgeMap (M'.edge x) = M.edge (ι x) :=
  h.edgeMap_edge x

end FirstSides

/-! ### The auxiliary choices -/

section Choices

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The orientations and first sides that the maps ask for exist for every erasure of an edge,
for any orientation of the old map: no erasure is left out. Outside the new face the first sides
of the new map may be any sides. -/
theorem exists_orientation_firstSides (h : M.IsEdgeErasure M' ι d) (o : Orientation M)
    (base₀ : F' → D') (h₀ : ∀ f, M'.face (base₀ f) = f) :
    ∃ (o' : Orientation M') (base : F → D) (base' : F' → D'),
      (∀ x, o'.1 x = o.1 (ι x)) ∧ base (M.face d) = d ∧ base (M.face (M.flip d)) = M.flip d ∧
      (∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f)) ∧
      (∀ f, M'.face (base' f) = f) ∧ (∀ f, M.face (base f) = f) ∧
      ∀ f, f ≠ h.faceMap (M.face d) → base' f = base₀ f :=
  ⟨restrictOrientation h o, splitFirstSide h base₀, mergedFirstSide h base₀, fun _ => rfl,
    splitFirstSide_face h, splitFirstSide_face_flip h, mergedFirstSide_spec h h₀,
    face_mergedFirstSide h h₀, face_splitFirstSide h h₀, fun _ hf => if_neg hf⟩

/-- Every choice as the maps ask for it is one of those: the first sides of the old map and of
the new one and the orientation of the new map are given back. -/
theorem choices_eq {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
    (H : EraseCompatible M M' ι d o o' base base') :
    restrictOrientation H.1 o = o' ∧ splitFirstSide H.1 base' = base ∧
      mergedFirstSide H.1 base' = base' :=
  ⟨H.restrictOrientation_eq, H.splitFirstSide_eq, H.mergedFirstSide_eq⟩

variable {o p : Orientation M} {o' p' : Orientation M'} {base c : F → D} {base' c' : F' → D'}
  (H : EraseCompatible M M' ι d o o' base base') (H' : EraseCompatible M M' ι d p p' c c')
  (hM : ∀ f, M.face (base f) = M.face (c f)) (hM' : ∀ f, M'.face (base' f) = M'.face (c' f))

/-- The map of string-net spaces does not depend on the orientation and the first sides: for two
choices the maps correspond under the isomorphisms of the spaces for the two choices, which read
a graph as the same graph. -/
theorem eraseEdgeNet_choices (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] :
    (reorientRebase k (C := C) o' p' hM').toLinearMap ∘ₗ
        eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 =
      eraseEdgeNet k C H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 ∘ₗ
        (reorientRebase k o p hM).toLinearMap :=
  reorientRebase_eraseEdgeNet k H H' hM hM'

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [CharZero k] in
/-- Square roots of the dimensions with the same value on dual classes exist, with the value `1`
on the class of the unit object. -/
theorem exists_symmetricRoots :
    ∃ r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}, r.1 (SimpleClass.unit k C) = 1 := by
  obtain ⟨r, h1, h2, h3⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  exact ⟨⟨r, h1, h3⟩, h2⟩

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

/-- The two state sums do not depend on the orientation and the first sides either. Turning an
edge round replaces its label by the dual one, so this needs the same root for dual classes. -/
theorem edgeStateSums_choices :
    (stateReorientRebase k o' p' hM').toLinearMap ∘ₗ
          eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
        eraseEdgeStateSum k H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r ∘ₗ
          (stateReorientRebase k o p hM).toLinearMap ∧
      (stateReorientRebase k o p hM).toLinearMap ∘ₗ
          addEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
        addEdgeStateSum k H'.1 H'.2.1 H'.2.2.1 H'.2.2.2.1 H'.2.2.2.2.2 H'.2.2.2.2.1 r ∘ₗ
          (stateReorientRebase k o' p' hM').toLinearMap :=
  ⟨stateReorientRebase_eraseEdgeStateSum k H H' hM hM' r,
    stateReorientRebase_addEdgeStateSum k H H' hM hM' r⟩

/-- The map and the state sum do not depend on which of the two darts names the erased edge:
for the two darts they differ by the change of the first side of the new face. -/
theorem eraseEdge_flip {base₂ : F' → D'}
    (H₂ : EraseCompatible M M' ι (M.flip d) o o' base base₂)
    (h₂ : ∀ f, M'.face (base' f) = M'.face (base₂ f)) :
    (rebase k (C := C) o' h₂).toLinearMap ∘ₗ
          eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 =
        eraseEdgeNet k C H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2.1 H₂.2.2.2.2.2 H₂.2.2.2.2.1 ∧
      (stateRebase k o' h₂).toLinearMap ∘ₗ
          eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
        eraseEdgeStateSum k H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2.1 H₂.2.2.2.2.2 H₂.2.2.2.2.1 r :=
  ⟨rebase_eraseEdgeNet_flip k H H₂ h₂, stateRebase_eraseEdgeStateSum_flip k r H H₂ h₂⟩

end Choices

/-! ### Any pivotal category -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The map of string-net spaces sends the class of a coloured graph dual to the old map to the
class of the graph dual to the new map in which the strand across the erased edge is
contracted. -/
theorem eraseEdgeNet_mk_graph (G : Graph C M o base) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' (mk k M o base G.1 G.2) =
      mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase G).1
        (eraseEdgeGraph C h ho hd hd' hbase G).2 :=
  eraseEdgeNet_mk k h ho hd hd' hbase hbase' G.1 G.2

/-- The image of the map of string-net spaces is spanned by the classes of the graphs with the
strand across the erased edge contracted. -/
theorem range_eraseEdgeNet :
    LinearMap.range (eraseEdgeNet k C h ho hd hd' hbase hbase') =
      Submodule.span k (Set.range fun G : Graph C M o base =>
        mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase G).1
          (eraseEdgeGraph C h ho hd hd' hbase G).2) := by
  rw [LinearMap.range_eq_map, ← span_range_mk (k := k) (M := M) (o := o) (base := base),
    Submodule.map_span, ← Set.range_comp]
  congr 2
  funext G
  exact eraseEdgeNet_mk k h ho hd hd' hbase hbase' G.1 G.2

/-- The two maps have the same vertices, and the map of string-net spaces carries the loops
coloured `a v` around the vertices `v` of the old map to the loops with the same colours around
the vertices of the new map: both are the same loops on the same surface. -/
theorem eraseEdgeNet_comp_loops (a : V → C) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ loops k M o base a =
      loops k M' o' base' (fun v => a (h.vertEquiv v)) ∘ₗ
        eraseEdgeNet k C h ho hd hd' hbase hbase' :=
  StringNet.eraseEdgeNet_comp_loops k h ho hd hd' hbase hbase' a

/-- The string-net space of the surface without the vertices does not depend on the cell
decomposition: the map of string-net spaces of the erasure of an edge is bijective. -/
theorem bijective_eraseEdgeNet :
    Function.Bijective (eraseEdgeNet k C h ho hd hd' hbase hbase') :=
  StringNet.bijective_eraseEdgeNet k C h ho hd hd' hbase hbase'

/-- The operator sends a tensor product of vertex colours with the labelling `l` to the tensor
product of the vertex colours of the graph with the strand across the erased edge contracted,
in the summand of the labels of the edges that are left, times the number `r (l e)` of the
label of the erased edge `e`. -/
theorem weightedEraseEdge_labelIncl_labelTprod (r : SimpleClass C → k) (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    weightedEraseEdge k h ho hd hd' hbase hbase' r
        (labelIncl k C M o base l (labelTprod k M o base l ψ)) =
      r (l (M.edge d)) • labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
        (labelTprod k M' o' base' (fun e => l (h.edgeMap e))
          (eraseEdgeVertex h ho hd hd' hbase (fun e => (l e).out) ψ)) := by
  have key := weightedEraseEdge_labelIncl k h ho hd hd' hbase hbase' r l
    (PiTensorProduct.tprod k ψ)
  rw [eraseEdgeTensor_tprod] at key
  exact key

/-- The operator is homogeneous of degree one in the numbers `r i`: the only edge whose number
enters is the erased one. -/
theorem weightedEraseEdge_smul (c : k) (r : SimpleClass C → k) :
    weightedEraseEdge k h ho hd hd' hbase hbase' (c • r) =
      c • weightedEraseEdge k h ho hd hd' hbase hbase' r := by
  refine stateSpace_hom_ext fun l ψ => ?_
  rw [LinearMap.smul_apply, weightedEraseEdge_labelIncl_labelTprod,
    weightedEraseEdge_labelIncl_labelTprod, smul_smul]
  rfl

/-- The operator of the erasure of an edge, followed by the map from the state space of the new
map to its string-net space, is the map from the state space of the old map to its string-net
space followed by the map of string-net spaces (Lemma 5.2 for the move, before the vertices
are filled in). -/
theorem weightedDualGraphMap_comp_weightedEraseEdge (r : SimpleClass C → k) :
    weightedDualGraphMap k M' o' base' r ∘ₗ weightedEraseEdge k h ho hd hd' hbase hbase' r =
      eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r :=
  StringNet.weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r

/-- When the map from the state space of the new map to its string-net space is injective, the
operator of the erasure of an edge is the only operator between the state spaces that
corresponds to the map of string-net spaces. -/
theorem eq_weightedEraseEdge_of_comp_eq (r : SimpleClass C → k)
    (hinj : Function.Injective (weightedDualGraphMap k M' o' base' r))
    (T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
    (hT : weightedDualGraphMap k M' o' base' r ∘ₗ T =
      eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r) :
    T = weightedEraseEdge k h ho hd hd' hbase hbase' r := by
  refine LinearMap.ext fun x => hinj ?_
  have h1 := LinearMap.congr_fun hT x
  have h2 := LinearMap.congr_fun
    (weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r) x
  exact h1.trans h2.symm

end General

/-! ### Fusion categories -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- For a fusion category and numbers `r i` that are not zero, the state space is the
string-net space of the surface without the vertices (Lemma 5.3), and the operator of the
erasure of an edge is the only operator between the state spaces that corresponds to the map of
string-net spaces: the weight and the contraction are forced. -/
theorem eq_weightedEraseEdge_of_isFusion (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
    (hT : weightedDualGraphMap k M' o' base' r ∘ₗ T =
      eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r) :
    T = weightedEraseEdge k h ho hd hd' hbase hbase' r :=
  eq_weightedEraseEdge_of_comp_eq k h ho hd hd' hbase hbase' r
    (bijective_weightedDualGraphMap k M' o' base' hbase' r hr).1 T hT

/-- The component of the image of a vector under the operator of the addition of an edge in the
summand of a labelling `l` of the edges of the map with the new edge: the component of the
vector in the summand of the labels of the old edges, with the vertex colour of the face
crossed by the new edge cut along the label of the new edge `e`, times the number `r (l e)`.
In particular a vector with a given labelling of the old edges goes to the labellings that
extend it by a label of the new edge. -/
theorem labelProj_weightedAddEdge (r : SimpleClass C → k) (l : E → SimpleClass C)
    (y : labelSumSpace k C M' o' base') :
    labelProj k C M o base l (weightedAddEdge k h ho hd hd' hbase hbase' r y) =
      r (l (M.edge d)) • addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
        (labelProj k C M' o' base' (fun e => l (h.edgeMap e)) y) := by
  classical
  have hE : Finite E := Finite.of_surjective _ M.edge_surjective
  have hS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (E → SimpleClass C)
  rw [weightedAddEdge, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single l]
  · exact (map_smul (labelProj k C M o base l) (r (l (M.edge d))) _).trans
      (congrArg (fun z => r (l (M.edge d)) • z) (labelProj_labelIncl_self l _))
  · intro l₁ _ hl
    exact (map_smul (labelProj k C M o base l) (r (l₁ (M.edge d))) _).trans
      ((congrArg (fun z => r (l₁ (M.edge d)) • z) (labelProj_labelIncl_of_ne hl _)).trans
        (smul_zero _))
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- The operator of the addition of an edge is homogeneous of degree one in the numbers `r i`:
the only edge whose number enters is the new one. -/
theorem weightedAddEdge_smul (c : k) (r : SimpleClass C → k) :
    weightedAddEdge k h ho hd hd' hbase hbase' (c • r) =
      c • weightedAddEdge k h ho hd hd' hbase hbase' r := by
  refine LinearMap.ext fun y => stateSpace_ext fun l => ?_
  rw [LinearMap.smul_apply, map_smul, labelProj_weightedAddEdge, labelProj_weightedAddEdge]
  exact mul_smul c (r (l (M.edge d))) _

/-- Adding an edge across a face and erasing it again is the identity of the state space, when
`r i` is a square root of the dimension of the simple object `i`: the sum over the labels `i`
of the new edge, with the weights `r i * r i`, of the cut of a vertex colour along `i`
followed by the contraction along `i` is the vertex colour. -/
theorem weightedEraseEdge_comp_weightedAddEdge (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = scalarDim k i.out) :
    weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ
        weightedAddEdge k h ho hd hd' hbase hbase' r = LinearMap.id :=
  StringNet.weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr

/-- The operator of the addition of an edge corresponds to the inverse of the map of string-net
spaces: followed by the map from the state space of the map with the edge to its string-net
space and by the map of string-net spaces, it is the map from the state space of the map
without the edge to its string-net space (Lemma 5.2 for the inverse of the move, before the
vertices are filled in). -/
theorem eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = scalarDim k i.out) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r ∘ₗ
        weightedAddEdge k h ho hd hd' hbase hbase' r = weightedDualGraphMap k M' o' base' r :=
  StringNet.eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge k h ho hd hd' hbase hbase' r
      hr

/-- For numbers `r i` that are not zero, the operator of the erasure of an edge is a bijection
of the state spaces: the two state spaces are the string-net space of the same surface
without the same points. -/
theorem bijective_weightedEraseEdge (hbaseM : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (weightedEraseEdge k h ho hd hd' hbase hbase' r) := by
  have hπ := bijective_weightedDualGraphMap k M o base hbaseM r hr
  have hπ' := bijective_weightedDualGraphMap k M' o' base' hbase' r hr
  have hT := StringNet.bijective_eraseEdgeNet k C h ho hd hd' hbase hbase'
  have key : ∀ x, weightedDualGraphMap k M' o' base' r
      (weightedEraseEdge k h ho hd hd' hbase hbase' r x) =
      eraseEdgeNet k C h ho hd hd' hbase hbase' (weightedDualGraphMap k M o base r x) := fun x =>
    LinearMap.congr_fun
      (StringNet.weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r) x
  constructor
  · intro x y hxy
    exact hπ.1 (hT.1 ((key x).symm.trans ((congrArg _ hxy).trans (key y))))
  · intro y
    obtain ⟨z, hz⟩ := hT.2 (weightedDualGraphMap k M' o' base' r y)
    obtain ⟨x, rfl⟩ := hπ.2 z
    exact ⟨x, hπ'.1 ((key x).trans hz)⟩

/-- Erasing an edge and adding it again is the identity of the state space as well: the two
operators are inverse to each other. -/
theorem weightedAddEdge_comp_weightedEraseEdge (hbaseM : ∀ f, M.face (base f) = f)
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = scalarDim k i.out) :
    weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ
        weightedEraseEdge k h ho hd hd' hbase hbase' r = LinearMap.id := by
  have hr0 : ∀ i, r i ≠ 0 := fun i h0 => by
    have h1 := hr i
    rw [h0, zero_pow two_ne_zero] at h1
    exact scalarDim_ne_zero_of_simple k ‹IsFusion k C› i.out h1.symm
  have hG := bijective_weightedEraseEdge k h ho hd hd' hbase hbase' hbaseM r hr0
  refine LinearMap.ext fun x => hG.1 ?_
  exact LinearMap.congr_fun
    (weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr)
    (weightedEraseEdge k h ho hd hd' hbase hbase' r x)

/-- The operator of the addition of an edge is the only operator between the state spaces that
corresponds to the inverse of the map of string-net spaces. In particular it does not depend on
the dual bases over which the sum in its definition is taken. -/
theorem eq_weightedAddEdge_of_comp_eq (hbaseM : ∀ f, M.face (base f) = f)
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = scalarDim k i.out)
    (T : labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base)
    (hT : eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r ∘ₗ T =
      weightedDualGraphMap k M' o' base' r) :
    T = weightedAddEdge k h ho hd hd' hbase hbase' r := by
  have hr0 : ∀ i, r i ≠ 0 := fun i h0 => by
    have h1 := hr i
    rw [h0, zero_pow two_ne_zero] at h1
    exact scalarDim_ne_zero_of_simple k ‹IsFusion k C› i.out h1.symm
  have hπ := bijective_weightedDualGraphMap k M o base hbaseM r hr0
  have hN := StringNet.bijective_eraseEdgeNet k C h ho hd hd' hbase hbase'
  refine LinearMap.ext fun y => hπ.1 (hN.1 ?_)
  have h1 := LinearMap.congr_fun hT y
  have h2 := LinearMap.congr_fun
    (eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr) y
  exact h1.trans h2.symm

end Fusion

/-! ### The state sums of the cylinders -/

section StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbaseM : ∀ f, M.face (base f) = f) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
    base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})

include hbaseM in
/-- Gluing the cylinder over the old map below the cylinder from the old map to the new one
gives a cylinder from the old map to the new one again, with the same state sum. -/
theorem eraseEdgeStateSum_comp_cylinderStateSum :
    eraseEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ cylinderStateSum k M o ⟨base, hbaseM⟩ r =
      eraseEdgeStateSum k h ho hd hd' hbase hbase' r :=
  StringNet.eraseEdgeStateSum_comp_cylinderStateSum k h ho hbaseM hd hd' hbase hbase' r

include hbaseM in
/-- Gluing the cylinder over the new map on top of the cylinder from the old map to the new
one does not change the state sum: the state sum does not depend on the cell decomposition of
the cylinder (Balsam and Kirillov, Theorem 4.4 (2)), here for the 3-cell of the move below or
above the product decomposition. -/
theorem cylinderStateSum_comp_eraseEdgeStateSum :
    cylinderStateSum k M' o' ⟨base', hbase'⟩ r ∘ₗ eraseEdgeStateSum k h ho hd hd' hbase hbase' r =
      eraseEdgeStateSum k h ho hd hd' hbase hbase' r :=
  StringNet.cylinderStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r

/-- The same for the cylinder from the new map to the old one, with the cylinder over the new
map glued below. -/
theorem addEdgeStateSum_comp_cylinderStateSum :
    addEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ cylinderStateSum k M' o' ⟨base', hbase'⟩ r =
      addEdgeStateSum k h ho hd hd' hbase hbase' r :=
  StringNet.addEdgeStateSum_comp_cylinderStateSum k h ho hd hd' hbase hbase' r

include hbaseM in
/-- The same for the cylinder from the new map to the old one, with the cylinder over the old
map glued on top. -/
theorem cylinderStateSum_comp_addEdgeStateSum :
    cylinderStateSum k M o ⟨base, hbaseM⟩ r ∘ₗ addEdgeStateSum k h ho hd hd' hbase hbase' r =
      addEdgeStateSum k h ho hd hd' hbase hbase' r :=
  StringNet.cylinderStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r

include hbaseM in
/-- The cylinder from the old map to the new one, followed by the cylinder back, is the
cylinder over the old map (Balsam and Kirillov, proof of Theorem 4.4 (4): `F₂ F₁ = A`). -/
theorem addEdgeStateSum_comp_eraseEdgeStateSum :
    addEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ
        eraseEdgeStateSum k h ho hd hd' hbase hbase' r = cylinderStateSum k M o ⟨base, hbaseM⟩ r :=
  StringNet.addEdgeStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r

include hbaseM in
/-- The cylinder from the new map to the old one, followed by the cylinder back, is the
cylinder over the new map (Balsam and Kirillov, proof of Theorem 4.4 (4): `F₁ F₂ = A`). -/
theorem eraseEdgeStateSum_comp_addEdgeStateSum :
    eraseEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ
        addEdgeStateSum k h ho hd hd' hbase hbase' r =
          cylinderStateSum k M' o' ⟨base', hbase'⟩ r :=
  StringNet.eraseEdgeStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r

include hbaseM in
/-- The Turaev–Viro space does not depend on the cell decomposition: the state sum of the
cylinder from the old map to the new one restricts to a bijection from the range of the state
sum of the cylinder over the old map to the range of the state sum of the cylinder over the new
map (Balsam and Kirillov, Theorem 4.4 (4)). -/
theorem bijOn_eraseEdgeStateSum :
    Set.BijOn (eraseEdgeStateSum k h ho hd hd' hbase hbase' r)
      (LinearMap.range (cylinderStateSum k M o ⟨base, hbaseM⟩ r))
      (LinearMap.range (cylinderStateSum k M' o' ⟨base', hbase'⟩ r)) := by
  have hAf : ∀ x, cylinderStateSum k M' o' ⟨base', hbase'⟩ r
      (eraseEdgeStateSum k h ho hd hd' hbase hbase' r x) =
      eraseEdgeStateSum k h ho hd hd' hbase hbase' r x := fun x => LinearMap.congr_fun
    (cylinderStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) x
  have hAf' : ∀ y, cylinderStateSum k M o ⟨base, hbaseM⟩ r
      (addEdgeStateSum k h ho hd hd' hbase hbase' r y) =
      addEdgeStateSum k h ho hd hd' hbase hbase' r y := fun y => LinearMap.congr_fun
    (cylinderStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) y
  have hf'f : ∀ x, addEdgeStateSum k h ho hd hd' hbase hbase' r
      (eraseEdgeStateSum k h ho hd hd' hbase hbase' r x) =
        cylinderStateSum k M o ⟨base, hbaseM⟩ r x :=
    fun x => LinearMap.congr_fun
      (addEdgeStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) x
  have hff' : ∀ y, eraseEdgeStateSum k h ho hd hd' hbase hbase' r
      (addEdgeStateSum k h ho hd hd' hbase hbase' r y) =
        cylinderStateSum k M' o' ⟨base', hbase'⟩ r y :=
    fun y => LinearMap.congr_fun
      (eraseEdgeStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) y
  have hAA : ∀ x,
      cylinderStateSum k M o ⟨base, hbaseM⟩ r (cylinderStateSum k M o ⟨base, hbaseM⟩ r x) =
      cylinderStateSum k M o ⟨base, hbaseM⟩ r x := fun x => LinearMap.congr_fun
    (StringNet.cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩) x
  refine ⟨fun x _ => ⟨_, hAf x⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have h1 := congrArg (addEdgeStateSum k h ho hd hd' hbase hbase' r) hxy
    rwa [hf'f, hf'f, hAA, hAA] at h1
  · rintro _ ⟨y, rfl⟩
    refine ⟨addEdgeStateSum k h ho hd hd' hbase hbase' r y, ⟨_, hAf' y⟩, hff' y⟩

include hbaseM in
/-- The state sum of the cylinder from the old map to the new one is determined by two of its
properties, whatever cell decomposition of the cylinder is used to compute it: it is the only
linear map that the cylinder over the new map glued on top does not change and that has its
composite with the map to the string-net space of the closed surface. -/
theorem eq_eraseEdgeStateSum_of_comp (H : EraseCompatible M M' ι d o o' base base')
    (g : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
    (hg : cylinderStateSum k M' o' ⟨base', H.2.2.2.2.1⟩ r ∘ₗ g = g)
    (hρ : (toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r.1) ∘ₗ g =
      (toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r.1) ∘ₗ
        eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r) :
    g = eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r :=
  StringNet.eq_eraseEdgeStateSum_of_comp k H.1 H.2.1 hbaseM H.2.2.1 H.2.2.2.1 H.2.2.2.2.2
    H.2.2.2.2.1 r g hg hρ

include hbaseM in
/-- The same for the state sum of the cylinder from the new map to the old one. -/
theorem eq_addEdgeStateSum_of_comp (H : EraseCompatible M M' ι d o o' base base')
    (g : labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base)
    (hg : cylinderStateSum k M o ⟨base, hbaseM⟩ r ∘ₗ g = g)
    (hρ : (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ g =
      (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ
        addEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r) :
    g = addEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r :=
  StringNet.eq_addEdgeStateSum_of_comp k H.1 H.2.1 hbaseM H.2.2.1 H.2.2.2.1 H.2.2.2.2.2
    H.2.2.2.2.1 r g hg hρ

include hbaseM in
/-- On string nets the state sum of the cylinder from the old map to the new one is the
product of the plaquette operators of all vertices followed by the map of string-net spaces
(Kirillov, Lemma 5.2 and Lemma 5.4, before the vertices are filled in). -/
theorem weightedDualGraphMap_comp_eraseEdgeStateSum
    (H : EraseCompatible M M' ι d o o' base base') (L : List V) (hL : L.Nodup)
    (hmem : ∀ p, p ∈ L) :
    weightedDualGraphMap k M' o' base' r.1 ∘ₗ
        eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
      eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 ∘ₗ
        (L.map (plaquette k M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1 :=
  StringNet.weightedDualGraphMap_comp_eraseEdgeStateSum k H.1 H.2.1 hbaseM H.2.2.1 H.2.2.2.1
    H.2.2.2.2.2 H.2.2.2.2.1 r L hL hmem

variable (M o base) in
/-- The map `ρ` of Kirillov from the state space of a cell decomposition to the string-net space
of the closed surface, with the weight `Dg⁻¹` for every vertex. -/
noncomputable def rho (r : SimpleClass C → k) (Dg : k) :
    labelSumSpace k C M o base →ₗ[k] closedSpace k C M o base :=
  Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r

include hbaseM in
/-- **Lemma 5.2 of Kirillov for the erasure of an edge and for its inverse.** The two
presentations of the string-net space of the closed surface are identified by the isomorphism
`T` induced by the map of string-net spaces, and the maps `ρ` from the state spaces to the
string-net space of the closed surface form commutative triangles with the state sums of the two
cylinders. -/
theorem exists_linearEquiv_comp_eraseEdgeStateSum
    (H : EraseCompatible M M' ι d o o' base base') (Dg : k) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) = toClosed k C M' o' base'
        (eraseEdgeNet k C H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 x)) ∧
      rho k M' o' base' r.1 Dg ∘ₗ
          eraseEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
        T.toLinearMap ∘ₗ rho k M o base r.1 Dg ∧
      T.toLinearMap ∘ₗ rho k M o base r.1 Dg ∘ₗ
          addEdgeStateSum k H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r =
        rho k M' o' base' r.1 Dg :=
  exists_linearEquiv_eraseEdge k H.1 H.2.1 hbaseM H.2.2.1 H.2.2.2.1 H.2.2.2.2.2 H.2.2.2.2.1 r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg

end StateSum

/-! ### The signs of the square roots, one class of simple objects, graded vector spaces -/

section Weights

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})

/-- The weights of the edges: the opposite square roots of the dimensions give the opposite
state sum. The erased edge, the only interior edge of the 3-cell of the move, carries one
square root, and the product cylinder below the 3-cell has two square roots for every edge. -/
theorem eraseEdgeStateSum_neg_edgeWeights (hr' : r'.1 = -r.1) :
    eraseEdgeStateSum k h ho hd hd' hbase hbase' r' =
      -eraseEdgeStateSum k h ho hd hd' hbase hbase' r := by
  unfold eraseEdgeStateSum cylinderStateSum
  rw [hr', weightedCylinderSum_neg, ← neg_one_smul k r.1, weightedEraseEdge_smul,
    LinearMap.smul_comp, neg_one_smul]

/-- The weights of the edges: the opposite square roots of the dimensions give the opposite
state sum of the cylinder to the decomposition with the edge, in which the new edge carries
one square root. -/
theorem addEdgeStateSum_neg_edgeWeights (hr' : r'.1 = -r.1) :
    addEdgeStateSum k h ho hd hd' hbase hbase' r' =
      -addEdgeStateSum k h ho hd hd' hbase hbase' r := by
  unfold addEdgeStateSum cylinderStateSum
  rw [hr', weightedCylinderSum_neg, ← neg_one_smul k r.1, weightedAddEdge_smul,
    LinearMap.smul_comp, neg_one_smul]

variable [Subsingleton (SimpleClass C)]
  (hbaseM : ∀ f, M.face (base f) = f)

include hbaseM in
/-- For a fusion category with one class of simple objects, such as the category of
finite-dimensional vector spaces, the state sum of every cylinder over a cell decomposition is
the identity, and the state sum of the cylinder to the decomposition without an edge is a
bijection of the state spaces. -/
theorem bijective_eraseEdgeStateSum_of_subsingleton :
    Function.Bijective (eraseEdgeStateSum k h ho hd hd' hbase hbase' r) := by
  have hr : ∀ i, r.1 i ^ 2 = scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  unfold eraseEdgeStateSum cylinderStateSum
  rw [weightedCylinderSum_eq_id_of_subsingleton k M o base hbaseM r.1 hr, LinearMap.comp_id]
  exact bijective_weightedEraseEdge k h ho hd hd' hbase hbase' hbaseM r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)

include hbaseM in
/-- For a fusion category with one class of simple objects the state sum of the cylinder to
the decomposition with an edge added is the inverse bijection. -/
theorem bijective_addEdgeStateSum_of_subsingleton :
    Function.Bijective (addEdgeStateSum k h ho hd hd' hbase hbase' r) := by
  have hr : ∀ i, r.1 i ^ 2 = scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  unfold addEdgeStateSum cylinderStateSum
  rw [weightedCylinderSum_eq_id_of_subsingleton k M' o' base' hbase' r.1 hr, LinearMap.comp_id]
  exact Function.bijective_iff_has_inverse.2
    ⟨weightedEraseEdge k h ho hd hd' hbase hbase' r.1,
      fun y => LinearMap.congr_fun
        (weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r.1 hr) y,
      fun x => LinearMap.congr_fun
        (weightedAddEdge_comp_weightedEraseEdge k h ho hd hd' hbase hbase' hbaseM r.1 hr) x⟩

end Weights

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

/-- The Turaev–Viro space of the sphere is a line, read through the move: for every spherical
fusion category and the sphere with the theta graph or with two vertices joined by two edges, the
range of each of the two state sums is a line. -/
theorem finrank_range_edgeStateSums_sphere :
    Module.finrank k (LinearMap.range (eraseEdgeStateSum k (C := C)
        thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
        thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
        bigonSphere_face_base r)) = 1 ∧
      Module.finrank k (LinearMap.range (addEdgeStateSum k (C := C)
        thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
        thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
        bigonSphere_face_base r)) = 1 := by
  set f := eraseEdgeStateSum k (C := C) thetaSphere_isEdgeErasure_bigonSphere_five
    bigonAlternatingOrientation_apply thetaCutBase_face_five thetaCutBase_face_flip_five
    bigonBase_spec_five bigonSphere_face_base r with hf
  set g := addEdgeStateSum k (C := C) thetaSphere_isEdgeErasure_bigonSphere_five
    bigonAlternatingOrientation_apply thetaCutBase_face_five thetaCutBase_face_flip_five
    bigonBase_spec_five bigonSphere_face_base r with hg
  set A := cylinderStateSum k (C := C) bigonSphere bigonAlternatingOrientation
    ⟨_, bigonSphere_face_base⟩ r with hA
  have hA1 : Module.finrank k (LinearMap.range A) = 1 :=
    finrank_range_cylinderStateSum_bigonSphere k bigonAlternatingOrientation rfl rfl ⟨r.1, r.2.1⟩
  have hAf : A ∘ₗ f = f := cylinderStateSum_comp_eraseEdgeStateSum k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base r
  have hfg : f ∘ₗ g = A := eraseEdgeStateSum_comp_addEdgeStateSum k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base r
  have hgA : g ∘ₗ A = g := addEdgeStateSum_comp_cylinderStateSum k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base r
  have hA0 : A ≠ 0 := fun h => by
    rw [h, LinearMap.range_zero, finrank_bot] at hA1
    exact zero_ne_one hA1
  have hrf : LinearMap.range f = LinearMap.range A :=
    le_antisymm (hAf ▸ LinearMap.range_comp_le_range f A) (hfg ▸ LinearMap.range_comp_le_range g f)
  refine ⟨by rw [hrf, hA1], ?_⟩
  have hg0 : g ≠ 0 := fun h => hA0 (by rw [← hfg, h, LinearMap.comp_zero])
  have hAfin : FiniteDimensional k (LinearMap.range A) := Module.finite_of_finrank_eq_succ hA1
  have hle : Module.finrank k (LinearMap.range g) ≤ 1 := by
    rw [← hgA, LinearMap.range_comp]
    exact (Submodule.finrank_map_le g _).trans_eq hA1
  have hfin : FiniteDimensional k (LinearMap.range g) := by
    rw [← hgA, LinearMap.range_comp]
    infer_instance
  refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h => hg0 ?_)
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)

end Sphere

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (r : {r : SimpleClass (VecG k ω) → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})

/-- The state sum of the cylinder to a decomposition with an edge added is not the operator of
the 3-cell of the move alone, and it is not injective in general. For graded vector spaces of a
nontrivial finite group and the sphere with two vertices and two edges, to which the third
edge of the theta graph is added, the state sum of the product cylinder, through which it
factors, is a projector other than the identity. -/
theorem not_injective_addEdgeStateSum_bigonSphere :
    ¬ Function.Injective (addEdgeStateSum k (C := VecG k ω)
      thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
      thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
      bigonSphere_face_base r) := by
  intro hinj
  refine weightedCylinderSum_bigonSphere_vecG_ne_id ω bigonAlternatingOrientation rfl rfl r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) (LinearMap.ext fun y => hinj ?_)
  exact LinearMap.congr_fun (addEdgeStateSum_comp_cylinderStateSum k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base r) y

/-- The state sum of the cylinder to a decomposition with an edge erased is not the operator
of the 3-cell of the move alone, which is a bijection, and it is not injective in general: for
graded vector spaces of a nontrivial finite group and the theta graph on the sphere with an
edge erased, it is a bijection only between the ranges of the state sums of the product
cylinders over the two decompositions, which are not the whole state spaces. -/
theorem not_injective_eraseEdgeStateSum_thetaSphere :
    ¬ Function.Injective (eraseEdgeStateSum k (C := VecG k ω)
      thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
      thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
      bigonSphere_face_base r) := by
  intro hinj
  have hr : ∀ i, r.1 i ^ 2 = scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hA : cylinderStateSum k thetaSphere thetaAlternatingOrientation
      ⟨thetaCutBase, thetaCutBase_face⟩ r =
      LinearMap.id := LinearMap.ext fun x => hinj (LinearMap.congr_fun
    (eraseEdgeStateSum_comp_cylinderStateSum k thetaSphere_isEdgeErasure_bigonSphere_five
      bigonAlternatingOrientation_apply thetaCutBase_face thetaCutBase_face_five
      thetaCutBase_face_flip_five bigonBase_spec_five bigonSphere_face_base r) x)
  have hAf := cylinderStateSum_comp_eraseEdgeStateSum k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base r
  rw [eraseEdgeStateSum, hA, LinearMap.comp_id] at hAf
  refine weightedCylinderSum_bigonSphere_vecG_ne_id ω bigonAlternatingOrientation rfl rfl r.1 hr
    (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := (bijective_weightedEraseEdge k
    thetaSphere_isEdgeErasure_bigonSphere_five bigonAlternatingOrientation_apply
    thetaCutBase_face_five thetaCutBase_face_flip_five bigonBase_spec_five
    bigonSphere_face_base thetaCutBase_face r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).2 y
  exact LinearMap.congr_fun hAf x

end VecG

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F D' V' E' F' : Type t} [Fintype D] [Fintype D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The coefficients of the image of the class of a labelling with scalars `ψ f` at the faces:
the labelling of the edges that are left, with the product of the scalars, times the scalar of
the pivotal structure at the label of the erased edge when the erased dart is not positive. -/
theorem pointedCoeff_eraseEdgeNet_mk (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M' o' base' hbase'
        (eraseEdgeNet k (PointedSkel k A) h ho hd hd' hbase hbase' (mk k M o base X ψ)) =
      Finsupp.single (fun e => (X (h.edgeMap e)).as)
        ((∏ f, (ψ f).1) *
          if o.1 d = true then 1 else (pivotalIso (X (M.edge d))).hom.1) := by
  rw [eraseEdgeNet_mk, pointedCoeff_mk_eraseEdgeVertex, legPairing_val]

/-- The image of the class of a graph whose scalars are not zero is not zero: erasing an edge
does not kill a graph. -/
theorem eraseEdgeNet_mk_ne_zero (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) (hψ : ∀ f, (ψ f).1 ≠ 0) :
    eraseEdgeNet k (PointedSkel k A) h ho hd hd' hbase hbase' (mk k M o base X ψ) ≠ 0 := by
  intro h0
  have h1 := congrArg (pointedCoeff k M' o' base' hbase') h0
  rw [pointedCoeff_eraseEdgeNet_mk, map_zero, Finsupp.single_eq_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Finset.prod_ne_zero_iff.2 (fun f _ => hψ f) h2
  · split_ifs at h2
    · exact one_ne_zero h2
    · exact PointedSkel.iso_hom_val_ne_zero _ h2

end Pointed

/-! ### The theta graph on the sphere -/

section Theta

variable (k : Type w) [Field k] (A : Type u) [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The map from the string-net space of the theta graph on the sphere to the string-net space
of the two edges between its two vertices that are left when the edge of the dart `2` is
erased. -/
noncomputable def cutTheta :
    space k (PointedSkel k A) thetaSphere thetaSphereOrientation thetaCutBase →ₗ[k]
      space k (PointedSkel k A) bigonSphere bigonSphereOrientation bigonCutBase :=
  eraseEdgeNet k (PointedSkel k A) thetaSphere_isEdgeErasure_bigonSphere
    bigonSphereOrientation_apply thetaCutBase_face_two thetaCutBase_face_flip_two
    bigonCutBase_spec bigonCutBase_face

/-- The operator from the state space of the theta graph on the sphere to the state space of
the two edges that are left when the edge of the dart `2` is erased. -/
noncomputable def cutThetaOperator (r : SimpleClass (PointedSkel k A) → k) :
    labelSumSpace k (PointedSkel k A) thetaSphere thetaSphereOrientation thetaCutBase →ₗ[k]
      labelSumSpace k (PointedSkel k A) bigonSphere bigonSphereOrientation bigonCutBase :=
  weightedEraseEdge k thetaSphere_isEdgeErasure_bigonSphere bigonSphereOrientation_apply
    thetaCutBase_face_two thetaCutBase_face_flip_two bigonCutBase_spec bigonCutBase_face r

variable {k A}

/-- Erasing the edge sends the class of a labelling of the three edges with scalars at the
three faces to the loop labelled by the label of the edge `0`, with the product of the three
scalars. -/
theorem bigonLoopEquiv_cutTheta_mk (X : Fin 3 → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation thetaCutBase X f) :
    bigonLoopEquiv k A
        (cutTheta k A (mk k thetaSphere thetaSphereOrientation thetaCutBase X ψ)) =
      Finsupp.single (X 0).as ((ψ 0).1 * (ψ 1).1 * (ψ 2).1) := by
  rw [cutTheta, eraseEdgeNet_mk]
  exact bigonLoopEquiv_mk_eraseEdgeVertex X ψ

/-- Erasing the edge sends the loop labelled `g` around the annulus cut by three edges to the
loop labelled `g` around the annulus cut by two edges: in the bases of the loops, the map of
string-net spaces is the identity. -/
theorem bigonLoopEquiv_cutTheta
    (x : space k (PointedSkel k A) thetaSphere thetaSphereOrientation thetaCutBase) :
    bigonLoopEquiv k A (cutTheta k A x) = thetaLoopEquiv k A x := by
  have key : (bigonLoopEquiv k A).toLinearMap ∘ₗ cutTheta k A =
      (thetaLoopEquiv k A).toLinearMap := by
    refine hom_ext fun X ψ => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      bigonLoopEquiv_cutTheta_mk, thetaLoopEquiv_mk, Fin.prod_univ_three]
  exact LinearMap.congr_fun key x

/-- The string-net space does not depend on the cell decomposition of the surface without its
vertices: erasing an edge of the theta graph is a bijection. -/
theorem cutTheta_bijective : Function.Bijective (cutTheta k A) := by
  have key : ⇑(cutTheta k A) = (bigonLoopEquiv k A).symm ∘ thetaLoopEquiv k A := by
    funext x
    rw [Function.comp_apply, ← bigonLoopEquiv_cutTheta, LinearEquiv.symm_apply_apply]
  rw [key]
  exact (bigonLoopEquiv k A).symm.bijective.comp (thetaLoopEquiv k A).bijective

/-- The operator sends the tensor product of scalars at the three faces, with the labels
`l 0`, `l 1`, `l 2` of the three edges, to the vector of the state space of the two edges that
goes to the loop labelled by `l 0` with the product of the three scalars, of the number
`r (l 2)` of the erased edge and of the numbers `r' (l 0)`, `r' (l 1)` of the edges that are
left, where `r'` gives the numbers used in the map to the string-net space. -/
theorem bigonLoopEquiv_weightedDualGraphMap_cutThetaOperator (r r' : SimpleClass (PointedSkel k A) →
    k) (l : Fin 3 → SimpleClass (PointedSkel k A))
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation thetaCutBase (fun e => (l e).out) f) :
    bigonLoopEquiv k A (weightedDualGraphMap k bigonSphere bigonSphereOrientation bigonCutBase r'
        (cutThetaOperator k A r
          (labelIncl k (PointedSkel k A) thetaSphere thetaSphereOrientation thetaCutBase l
            (labelTprod k thetaSphere thetaSphereOrientation thetaCutBase l ψ)))) =
      Finsupp.single (classDeg (l 0))
        (r (l 2) * (r' (l 0) * r' (l 1) * ((ψ 0).1 * (ψ 1).1 * (ψ 2).1))) := by
  have key := weightedEraseEdge_labelIncl k thetaSphere_isEdgeErasure_bigonSphere
    bigonSphereOrientation_apply thetaCutBase_face_two thetaCutBase_face_flip_two
    bigonCutBase_spec bigonCutBase_face r l (PiTensorProduct.tprod k ψ)
  refine (congrArg (fun y => bigonLoopEquiv k A
    (weightedDualGraphMap k bigonSphere bigonSphereOrientation bigonCutBase r' y)) key).trans ?_
  simp only [map_smul]
  rw [bigonLoopEquiv_weightedDualGraphMap_eraseEdgeTensor, Finsupp.smul_single, smul_eq_mul]
  rfl

/-- When no number `r i` is zero, the operator of the erasure of the edge of the theta graph is
a bijection of the state spaces. -/
theorem cutThetaOperator_bijective (r : SimpleClass (PointedSkel k A) → k)
    (hr : ∀ i, r i ≠ 0) : Function.Bijective (cutThetaOperator k A r) := by
  have hπ := weightedDualGraphMap_bijective_pointedSkel
    (o := thetaSphereOrientation) thetaCutBase_face r hr
  have hπ' := weightedDualGraphMap_bijective_pointedSkel
    (o := bigonSphereOrientation) bigonCutBase_face r hr
  have hT := cutTheta_bijective (k := k) (A := A)
  have key : ∀ x, weightedDualGraphMap k bigonSphere bigonSphereOrientation bigonCutBase r
      (cutThetaOperator k A r x) =
      cutTheta k A (weightedDualGraphMap k thetaSphere thetaSphereOrientation thetaCutBase r x) :=
    fun x => LinearMap.congr_fun (StringNet.weightedDualGraphMap_comp_weightedEraseEdge k
      thetaSphere_isEdgeErasure_bigonSphere bigonSphereOrientation_apply thetaCutBase_face_two
      thetaCutBase_face_flip_two bigonCutBase_spec bigonCutBase_face r) x
  constructor
  · intro x y hxy
    exact hπ.1 (hT.1 ((key x).symm.trans ((congrArg _ hxy).trans (key y))))
  · intro y
    obtain ⟨z, hz⟩ := hT.2 (weightedDualGraphMap k bigonSphere bigonSphereOrientation bigonCutBase r
        y)
    obtain ⟨x, rfl⟩ := hπ.2 z
    exact ⟨x, hπ'.1 ((key x).trans hz)⟩

/-- The number of the label of the erased edge is a factor of the operator: when it is zero for
the class of the object `g`, the operator kills the vector of the loop labelled `g`, which is
not zero. -/
theorem cutThetaOperator_not_injective (r : SimpleClass (PointedSkel k A) → k) (g : A)
    (hr : r (classOf k g) = 0) : ¬ Function.Injective (cutThetaOperator k A r) := by
  intro hinj
  have hflat : ∀ f, (boundaryWord thetaSphere thetaSphereOrientation thetaCutBase
      (fun _ : Fin 3 => (classOf k g).out) f).as = 1 := by
    intro f
    rw [boundaryWord_thetaCut_as]
    fin_cases f <;> simp
  have hne := labelIncl_labelTprod_ne_zero (k := k) (A := A) (o := thetaSphereOrientation)
    thetaCutBase_face (fun _ => classOf k g)
    (unitVertex thetaSphere thetaSphereOrientation thetaCutBase _)
    (fun f => by rw [unitVertex_val (hflat f)]; exact one_ne_zero)
  refine hne (hinj ?_)
  rw [map_zero, cutThetaOperator, weightedEraseEdge_labelIncl_labelTprod, hr, zero_smul]

/-- For numbers that are not zero every label of the erased edge contributes: the operator of
the 3-cell of the erasure of the edge of the theta graph is a bijection. -/
theorem bijective_weightedEraseEdge_theta (r : SimpleClass (PointedSkel k A) → k)
    (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (weightedEraseEdge k thetaSphere_isEdgeErasure_bigonSphere
      bigonSphereOrientation_apply thetaCutBase_face_two thetaCutBase_face_flip_two
      bigonCutBase_spec bigonCutBase_face r) :=
  cutThetaOperator_bijective r hr

/-- For numbers that are not zero the move is invertible in both models: erasing the edge of the
theta graph is a bijection of the string-net spaces and of the state spaces. -/
theorem bijective_eraseEdgeNet_and_weightedEraseEdge_theta (r : SimpleClass (PointedSkel k A) → k)
    (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (eraseEdgeNet k (PointedSkel k A) thetaSphere_isEdgeErasure_bigonSphere
        bigonSphereOrientation_apply thetaCutBase_face_two thetaCutBase_face_flip_two
        bigonCutBase_spec bigonCutBase_face) ∧
      Function.Bijective (weightedEraseEdge k thetaSphere_isEdgeErasure_bigonSphere
        bigonSphereOrientation_apply thetaCutBase_face_two thetaCutBase_face_flip_two
        bigonCutBase_spec bigonCutBase_face r) :=
  ⟨cutTheta_bijective, bijective_weightedEraseEdge_theta r hr⟩

end Theta

/-! ### Decompositions joined by moves with regular edges -/

section Regular

/-- The figure eight on the sphere and one loop on the sphere are the decompositions before and
after the erasure of a loop. Moves whose erased edges are regular join them. -/
theorem joined_figureEightSphere_loopSphere :
    figureEightSphere.Joined loopSphere := by
  refine joined_of_hasGenus (g := 0) ⟨⟨0⟩, connected_of_parent figureEightSphere 0 ![0, 0, 1, 2]
    ![0, 1, 2, 3] (by decide), by simp [Nat.card_eq_fintype_card]⟩
    ⟨⟨0⟩, fun d d' => ?_, by simp [Nat.card_eq_fintype_card]⟩
  by_cases h : d = d'
  · exact ⟨1, Subgroup.one_mem _, h⟩
  · refine ⟨loopSphere.flip, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), ?_⟩
    revert d d'
    decide

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- Two decompositions of one surface are joined by moves M1, M2 with regular edges. -/
theorem joined_of_surface (d : D) (h : M.HaveHomeomorphicSurfaces M') : M.Joined M' :=
  joined_of_haveHomeomorphicSurfaces d h

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- With `f` the composite of the state sums of the moves, any two decompositions of one surface
get a cylinder operator, whatever orientations and first sides they carry. -/
theorem exists_composite_stateSum (d : D) (h : M.HaveHomeomorphicSurfaces M') (o : Orientation M)
    (o' : Orientation M') (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  exists_isTransition_of_haveHomeomorphicSurfaces k r Dg d h o o' base base'

end Regular

/-! ### A loop between two different cells of the torus -/

section Diagonal

/-- The torus with one vertex, cut into two triangles by the diagonal of the square: the darts
`0, 1`, the darts `2, 3` and the darts `4, 5` are the ends of the three edges, and the six darts
leave the vertex in the cyclic order `0, 4, 2, 1, 5, 3`. -/
def diagonalTorus : CombinatorialMapB (Fin 6) (Fin 1) (Fin 3) (Fin 2) :=
  ofTables ⟨![4, 5, 1, 0, 2, 3], ![3, 2, 4, 5, 0, 1], by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    ![0, 0, 0, 0, 0, 0] ![0, 0, 1, 1, 2, 2] ![0, 1, 0, 1, 1, 0] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The diagonal is a loop with two different triangles on its two sides. The other darts, with
the cyclic order that skips those of the diagonal, form the torus with one square, but this is
not the erasure of a regular edge. -/
theorem diagonalTorus_loop_erasure :
    diagonalTorus.vert 4 = diagonalTorus.vert (diagonalTorus.flip 4) ∧
      diagonalTorus.face 4 ≠ diagonalTorus.face (diagonalTorus.flip 4) ∧
      (∀ x : Fin 4, ![0, 2, 1, 3] (oneSquareTorus.flip x) =
        diagonalTorus.flip (![0, 2, 1, 3] x)) ∧
      (∀ x : Fin 4, ![0, 2, 1, 3] (oneSquareTorus.rot x) = diagonalTorus.rot (![0, 2, 1, 3] x) ∨
        ![0, 2, 1, 3] (oneSquareTorus.rot x) =
          diagonalTorus.rot (diagonalTorus.rot (![0, 2, 1, 3] x))) ∧
      ¬ diagonalTorus.IsEdgeErasure oneSquareTorus ![0, 2, 1, 3] 4 :=
  ⟨by decide, by decide, by decide, by decide, fun h => h.vert_ne (by decide)⟩

/-- The two triangles and the square are joined by moves with regular edges. -/
theorem joined_diagonalTorus_oneSquareTorus : diagonalTorus.Joined oneSquareTorus :=
  joined_of_hasGenus (g := 1) ⟨⟨0⟩, connected_of_parent diagonalTorus 0 ![0, 0, 4, 2, 0, 4]
      ![0, 1, 2, 3, 1, 2] (by decide), by simp [Nat.card_eq_fintype_card]⟩
    ⟨⟨0⟩, connected_of_parent oneSquareTorus 0 ![0, 0, 0, 1]
      ![0, 1, 1, 2] (by decide), by simp [Nat.card_eq_fintype_card]⟩

/-- The erasure of the loop has its cylinder operators in both directions, as composites of those
of the moves with regular edges, whatever orientations and first sides the two decompositions
carry: leaving loops out loses no case of Lemma 5.2. -/
theorem exists_stateSum_diagonalTorus (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    (o : Orientation diagonalTorus) (o' : Orientation oneSquareTorus)
    (base : {b : Fin 2 → Fin 6 // ∀ f, diagonalTorus.face (b f) = f})
    (base' : {b : Fin 1 → Fin 4 // ∀ f, oneSquareTorus.face (b f) = f}) :
    (∃ f R, IsTransition k (C := C) r Dg diagonalTorus o base oneSquareTorus o' base' f R) ∧
      ∃ f R, IsTransition k (C := C) r Dg oneSquareTorus o' base' diagonalTorus o base f R :=
  have h := joined_diagonalTorus_oneSquareTorus.haveHomeomorphicSurfaces
  ⟨exists_composite_stateSum k r Dg 0 h o o' base base',
    exists_composite_stateSum k r Dg 0
      joined_diagonalTorus_oneSquareTorus.symm.haveHomeomorphicSurfaces o' o base' base⟩

end Diagonal

/-! ### A nontrivial pivotal character -/

section SignChar

/-- The sign character of the units of the integers, with rational values. -/
def sgn : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ : ℤ →* ℚ)

/-- The pivotal structure of the sign character on the pointed category of `{1, -1}`. -/
@[reducible] def sgnPivotal : PivotalCategoryB (PointedSkel ℚ ℤˣ) :=
  PointedSkel.charPivotal sgn

attribute [local instance] sgnPivotal

/-- For the sign character a strand labelled `-1` that is read against its direction when it is
contracted gives the factor `-1`: the new graph has the two labels that are left and the scalar
`-1`, when all scalars of the old graph are `1`. -/
theorem pointedCoeff_eraseEdgeNet_sign
    (X : Fin 3 → PointedSkel ℚ ℤˣ) (hX : (X 2).as = -1)
    (ψ : ∀ f, 𝟙_ (PointedSkel ℚ ℤˣ) ⟶
      boundaryWord thetaSphere thetaAlternatingOrientation thetaCutBase X f)
    (hψ : ∀ f, (ψ f).1 = 1) :
    pointedCoeff ℚ bigonSphere bigonAlternatingOrientation ![0, 1] bigonSphere_face_base
        (eraseEdgeNet ℚ (PointedSkel ℚ ℤˣ) thetaSphere_isEdgeErasure_bigonSphere_five
          bigonAlternatingOrientation_apply thetaCutBase_face_five thetaCutBase_face_flip_five
          bigonBase_spec_five bigonSphere_face_base
          (mk ℚ thetaSphere thetaAlternatingOrientation thetaCutBase X ψ)) =
      Finsupp.single (fun e => (X (thetaSphere_isEdgeErasure_bigonSphere_five.edgeMap e)).as)
        (-1) := by
  classical
  rw [pointedCoeff_eraseEdgeNet_mk, if_neg (by decide)]
  have e : thetaSphere.edge 5 = 2 := by decide
  rw [e, Finset.prod_eq_one (fun f _ => hψ f), one_mul]
  congr 1
  rw [charPivotal_hom_val, hX]
  simp [sgn]

end SignChar

end EdgeMoveSanity

end StringNet

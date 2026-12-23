import Canon.StringNet.TuraevViroSpace
import Canon.StringNet.CylinderProjector
import Canon.StringNet.DualGraphMap
import Canon.StringNet.EdgeMove
import Canon.StringNet.Loop
import Canon.StringNet.Plaquette
import Canon.StringNet.VertexMove.Sanity
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.SourceRoots

/-!
# Tests for the Turaev–Viro space of a cell decomposition

Tests of `StringNet.turaevViroSpace`, the image `Z_TV(N)` of the state-sum operator `A_N` of the
cylinder over a cell decomposition of a closed oriented surface `N` in the state space `H(N)`.

* The operator `A_N` is a projector: the space consists of the vectors that `A_N` fixes. The
  map to the string-net space carries it onto the vectors fixed by the plaquette operators of
  all vertices, the ground states of the Levin–Wen model, and the map to the string-net space
  of the closed surface restricts to a bijection from it. So it is zero only if the string-net
  space of the closed surface is.
* The space is an invariant of the surface (Balsam and Kirillov, Theorem 4.4 (4)): the state
  sums of the cylinders of the moves M1 and M2, which erase a vertex of valency two or an edge
  between two faces, restrict to bijections between the spaces of the two decompositions.
* Square roots of the dimensions as the source fixes them, `1` for the unit object and the same
  for dual objects, exist. Another such choice moves the space by signs on the summands of the
  state space, and the spaces for two orientations of the edges and two choices of first sides
  of the faces are isomorphic.
* Values. For a category with one class of simple objects the space is the whole state space.
  For the sphere with one vertex and a loop it is the whole state space, a line. For the sphere
  with two vertices joined by two edges it is a line as well, and for the graded vector spaces
  of a nontrivial finite group, where the state space has the order of the group as its
  dimension, it is not the whole state space.
* The operator `A_N` is the cylinder operator `StringNet.cylinderProjector` of the same
  decomposition, orientation, first sides and square roots.
-/

namespace StringNet

namespace TuraevViroSpaceSanity

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open VertexMoveSanity (GlobalDimRoot)

universe w v u t

/-! ### The projector and the string-net spaces -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- The state-sum operator of the cylinder takes its values in the Turaev–Viro space. -/
theorem cylinderStateSum_apply_mem_turaevViroSpace (x : stateSpace k C M o base) :
    cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩ x ∈ turaevViroSpace k M o base r :=
  LinearMap.mem_range_self _ x

/-- The Turaev–Viro space consists of the vectors that the state-sum operator of the cylinder,
a projector, fixes. -/
theorem mem_turaevViroSpace_iff (x : stateSpace k C M o base) :
    x ∈ turaevViroSpace k M o base r ↔ cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩ x = x :=
  mem_range_cylinderStateSum_iff k M o base.1 base.2 ⟨r.1, r.2.1⟩ x

/-- The map from the state space to the string-net space of the surface without the vertices
carries the Turaev–Viro space onto the space of the vectors fixed by the plaquette operators of
all vertices, the ground states of the Levin–Wen model. -/
theorem map_dualGraphMap_turaevViroSpace :
    (turaevViroSpace k M o base r).map (puncturedDualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩) =
      ⨅ p, LinearMap.ker (plaquette k (C := C) M o base.1 p - 1) :=
  map_range_weightedCylinderSum k M o base.1 base.2 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The Turaev–Viro space of a cell decomposition is the string-net space of the closed
surface: the map from the state space to that space restricts to a bijection from the
Turaev–Viro space. -/
theorem bijOn_toClosed_comp_dualGraphMap_turaevViroSpace :
    Set.BijOn (dualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩)
      (turaevViroSpace k M o base r) Set.univ :=
  bijOn_toClosed_comp_weightedDualGraphMap k M o base.1 base.2 ⟨r.1, r.2.1⟩

/-- The Turaev–Viro space is not zero exactly when the string-net space of the closed surface
is not zero. -/
theorem turaevViroSpace_ne_bot_iff :
    turaevViroSpace k M o base r ≠ ⊥ ↔ Nontrivial (closedSpace k C M o base.1) :=
  (not_congr LinearMap.range_eq_bot).trans
    (weightedCylinderSum_ne_zero_iff k M o base.1 base.2 r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i))

/-- The choice of the square roots is harmless: for two choices `r` and `r'` of square roots of
the dimensions, an automorphism of the state space that multiplies the summand of every
labelling by a sign carries the Turaev–Viro space for `r'` to that for `r`. -/
theorem exists_map_turaevViroSpace_eq
    (r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ T : stateSpace k C M o base ≃ₗ[k] stateSpace k C M o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C M o base.1 l),
        T (labelIncl k C M o base.1 l x) = labelIncl k C M o base.1 l x ∨
          T (labelIncl k C M o base.1 l x) = -labelIncl k C M o base.1 l x) ∧
      (turaevViroSpace k M o base r').map T.toLinearMap = turaevViroSpace k M o base r :=
  exists_linearEquiv_map_range_cylinderStateSum_eq k M o base.1 base.2 ⟨r.1, r.2.1⟩
    ⟨r'.1, r'.2.1⟩

/-- The orientation of the edges and the first sides of the faces, with which the state space
is written, and the square roots are harmless: the Turaev–Viro spaces for two choices are
isomorphic. -/
theorem nonempty_linearEquiv_turaevViroSpace (o' : Orientation M)
    (base' : {b : F → D // ∀ f, M.face (b f) = f})
    (r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    Nonempty (turaevViroSpace k M o base r ≃ₗ[k] turaevViroSpace k M o' base' r') :=
  nonempty_linearEquiv_range_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩ o' base'.1
    base'.2 ⟨r'.1, r'.2.1⟩

/-- For a fusion category with one class of simple objects the Turaev–Viro space is the whole
state space. -/
theorem turaevViroSpace_eq_top_of_subsingleton [Subsingleton (SimpleClass C)] :
    turaevViroSpace k M o base r = ⊤ := by
  have hid : cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩ = LinearMap.id :=
    weightedCylinderSum_eq_id_of_subsingleton k M o base.1 base.2 r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  exact (congrArg LinearMap.range hid).trans LinearMap.range_id

end Fusion

/-! ### The space does not depend on the cell decomposition -/

section Moves

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- The move M1: the state sum of the cylinder from a cell decomposition to the decomposition
with a vertex of valency two erased restricts to a bijection from the Turaev–Viro space of the
first to the Turaev–Viro space of the second. -/
theorem bijOn_eraseVertexStateSum_turaevViroSpace (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (Dg : GlobalDimRoot k C) :
    Set.BijOn (eraseVertexStateSum k h ho hbase base'.2 ⟨r.1, r.2.1, r.2.2.2⟩ Dg)
      (turaevViroSpace k M o base r) (turaevViroSpace k M' o' base' r) :=
  bijOn_eraseVertexStateSum k ⟨r.1, r.2.1, r.2.2.2⟩ h ho base.2 hbase base'.2 Dg

/-- The move M2: the state sum of the cylinder from a cell decomposition to the decomposition
with an edge between two different faces erased restricts to a bijection from the Turaev–Viro
space of the first to the Turaev–Viro space of the second. -/
theorem bijOn_eraseEdgeStateSum_turaevViroSpace (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    Set.BijOn (eraseEdgeStateSum k h ho hd hd' hbase base'.2 ⟨r.1, r.2.1, r.2.2.2⟩)
      (turaevViroSpace k M o base r) (turaevViroSpace k M' o' base' r) :=
  bijOn_eraseEdgeStateSum_range k ⟨r.1, r.2.1, r.2.2.2⟩ h ho base.2 hd hd' hbase base'.2

end Moves

/-! ### Values -/

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- For the sphere with one vertex, one edge and two faces the Turaev–Viro space is the whole
state space: the state-sum operator of the cylinder is the identity. -/
theorem turaevViroSpace_loopSphere :
    turaevViroSpace k (C := C) loopSphere loopSphereOrientation ⟨id, by decide⟩ r = ⊤ := by
  have hid : cylinderStateSum k (C := C) loopSphere loopSphereOrientation ⟨id, by decide⟩
      ⟨r.1, r.2.1, r.2.2.2⟩ =
      LinearMap.id :=
    weightedCylinderSum_loopSphere k r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  exact (congrArg LinearMap.range hid).trans LinearMap.range_id

omit r in
/-- Square roots of the dimensions as the source fixes them, with the root `1` for the unit
object and the same root for dual objects, exist for every spherical fusion category over an
algebraically closed field of characteristic zero; for them the Turaev–Viro space of the sphere
with one vertex, one edge and two faces is the whole state space. -/
theorem exists_turaevViroSpace_loopSphere_eq_top :
    ∃ r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i},
      turaevViroSpace k (C := C) loopSphere loopSphereOrientation ⟨id, by decide⟩ r = ⊤ :=
  let ⟨r, hr⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  ⟨⟨r, hr⟩, turaevViroSpace_loopSphere k ⟨r, hr⟩⟩

/-- The Turaev–Viro space of the sphere, for the decomposition with one vertex, one edge and
two faces, is a line. -/
theorem finrank_turaevViroSpace_loopSphere :
    Module.finrank k
      (turaevViroSpace k (C := C) loopSphere loopSphereOrientation ⟨id, by decide⟩ r) = 1 := by
  rw [turaevViroSpace_loopSphere, finrank_top]
  exact finrank_stateSpace_loopSphere k

/-- The Turaev–Viro space of the sphere, for the decomposition with two vertices joined by two
edges, is a line as well. -/
theorem finrank_turaevViroSpace_bigonSphere (o : Orientation bigonSphere) (ho0 : o.1 0 = true)
    (ho3 : o.1 3 = true) :
    Module.finrank k (turaevViroSpace k (C := C) bigonSphere o ⟨![0, 1], by decide⟩ r) = 1 :=
  finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 ⟨r.1, r.2.1⟩

end Values

/-! ### Graded vector spaces -/

section VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The Turaev–Viro space is a proper subspace of the state space in general: for the graded
vector spaces of a nontrivial finite group and the sphere with two vertices joined by two
edges, where the state space has the order of the group as its dimension, it is not the whole
state space, for every choice of square roots of the dimensions. -/
theorem turaevViroSpace_bigonSphere_vecG_ne_top (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out) ∧
        r (SimpleClass.unit k (VecG k ω)) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    turaevViroSpace k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r ≠ ⊤ :=
  range_cylinderStateSum_bigonSphere_vecG_ne_top ω o ho0 ho3 ⟨r.1, r.2.1⟩

/-- A vector of the state space that is not in the Turaev–Viro space: for the graded vector
spaces of a nontrivial finite group and the sphere with two vertices joined by two edges. -/
theorem exists_notMem_turaevViroSpace_bigonSphere_vecG (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out) ∧
        r (SimpleClass.unit k (VecG k ω)) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ x : labelSumSpace k (VecG k ω) bigonSphere o ![0, 1],
      x ∉ turaevViroSpace k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r := by
  by_contra hall
  exact turaevViroSpace_bigonSphere_vecG_ne_top ω o ho0 ho3 r
    (Submodule.eq_top_iff'.2 fun x => not_not.1 fun hx => hall ⟨x, hx⟩)

end VecG

/-! ### The cylinder operator -/

section CylinderProjector

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- The Turaev–Viro space is the image of the cylinder operator `A_N` of
`StringNet.cylinderProjector`, taken with the same orientation of the edges, first sides of the
faces and square roots of the dimensions. -/
theorem turaevViroSpace_eq_range_cylinderProjector :
    turaevViroSpace k M o base r = LinearMap.range (cylinderProjector k M o base r) :=
  rfl

end CylinderProjector

end TuraevViroSpaceSanity

end StringNet

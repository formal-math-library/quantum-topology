import Canon.StringNet.CylinderProjector
import Canon.StringNet.DualGraphMap
import Canon.StringNet.EdgeMove
import Canon.StringNet.VertexMove
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.CylinderTrivial
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.LoopSphereCylinder
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.SpaceIndependent
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.StringNet.Weights

/-!
# Tests for the cylinder projector

* The fixed square roots of the dimensions exist for every spherical fusion category over an
  algebraically closed field.
* The operator is the state sum of the cylinder with the product decomposition, and it is a
  projector.
* The choice of the decomposition of the cylinder. The map from the state space to the
  string-net space carries the operator to the product of the plaquette operators of all
  vertices, and this determines the operator; the cylinder cut in two layers along the
  decomposition without an edge, or without a vertex of valency two, has the same state sum.
* The orientation of the edges and the first sides of the faces only write the operator down:
  the projectors for two choices correspond under an isomorphism of the state spaces.
* The image of the projector corresponds bijectively to the string-net space of the closed
  surface, so it does not depend, up to isomorphism, on the orientation of the edges, the first
  sides of the faces and the square roots; the projector is zero only if that space is.
* Values. For a category with one class of simple objects the operator is the identity. On
  the sphere with one vertex, one edge and two faces it is the identity. On the boundary of
  the tetrahedron, where the product decomposition of the cylinder has four prisms, it is a
  projector. On the sphere with two vertices joined by two edges it is not the identity for
  the graded vector spaces of a nontrivial finite group: the cylinder acts as the identity on
  its image only.
-/

namespace StringNet

namespace CylinderProjectorSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB

universe w v u t

/-! ### The projector and the choice of the decomposition -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- The cylinder projector is the state-sum operator of the cylinder with the product
decomposition, for the fixed square roots of the dimensions. -/
theorem cylinderProjector_eq_cylinderStateSum :
    cylinderProjector k M o base r = cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩ :=
  rfl

/-- The cylinder operator is a projector: two cylinders glued along an end are a cylinder. -/
theorem cylinderProjector_comp_self :
    cylinderProjector k M o base r ∘ₗ cylinderProjector k M o base r =
      cylinderProjector k M o base r :=
  cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩

/-- The cylinder projector is defined for every spherical fusion category in characteristic
zero, on every combinatorial surface: fixed square roots of the dimensions exist, and the
operator taken with them is a projector. -/
theorem exists_cylinderProjector_comp_self :
    ∃ r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
        r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i},
      cylinderProjector k M o base r ∘ₗ cylinderProjector k M o base r =
        cylinderProjector k M o base r :=
  let ⟨r, hr⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  ⟨⟨r, hr⟩, cylinderProjector_comp_self k M o base ⟨r, hr⟩⟩

/-- The map from the state space to the string-net space of the surface without the vertices
carries the cylinder projector to the product of the plaquette operators of all vertices, taken
along any list of the vertices without repetitions. -/
theorem dualGraphMap_comp_cylinderProjector_eq_prod_plaquette (L : List V)
    (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    puncturedDualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩ ∘ₗ cylinderProjector k M o base r =
      (L.map (plaquette k (C := C) M o base.1)).prod ∘ₗ
          puncturedDualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩ :=
  weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base.1 base.2
    r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) L hL hmem

/-- The decomposition chosen on the cylinder plays no role: an operator on the state space that
the map to the string-net space carries to the product of the plaquette operators of all
vertices is the cylinder projector. -/
theorem eq_cylinderProjector_of_dualGraphMap_comp (L : List V)
    (hL : L.Nodup) (hmem : ∀ p, p ∈ L)
    (T : stateSpace k C M o base →ₗ[k] stateSpace k C M o base)
    (hT : puncturedDualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩ ∘ₗ T =
      (L.map (plaquette k (C := C) M o base.1)).prod ∘ₗ
        puncturedDualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩) :
    T = cylinderProjector k M o base r := by
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base.1 base.2 r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).1 ?_
  exact (LinearMap.congr_fun hT x).trans (LinearMap.congr_fun
    (dualGraphMap_comp_cylinderProjector_eq_prod_plaquette k M o base r L hL hmem) x).symm

/-- The orientation of the edges and the first sides of the faces only write the operator down:
for two choices of them there is an isomorphism of the state spaces that carries the cylinder
projector of the one to the cylinder projector of the other. -/
theorem exists_linearEquiv_comp_cylinderProjector (o' : Orientation M)
    (base' : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ T : stateSpace k C M o base ≃ₗ[k] stateSpace k C M o' base',
      T.toLinearMap ∘ₗ cylinderProjector k M o base r =
        cylinderProjector k M o' base' r ∘ₗ T.toLinearMap := by
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  have hπ := bijective_weightedDualGraphMap k M o base.1 base.2 r.1 hr0
  have hπ' := bijective_weightedDualGraphMap k M o' base'.1 base'.2 r.1 hr0
  have hface : ∀ f, M.face (base.1 f) = M.face (base'.1 f) := fun f =>
    (base.2 f).trans (base'.2 f).symm
  let R := reorientRebase k (C := C) o o' hface
  have hR : ∀ (p : V) (x : space k C M o base.1),
      R (plaquette k M o base.1 p x) = plaquette k M o' base'.1 p (R x) := fun p x =>
    (congrArg (rebase k o' hface) (StringNet.reorient_plaquette o o' base.1 p x)).trans
      (StringNet.rebase_plaquette k o' hface p _)
  have hprod : ∀ (L : List V) (x : space k C M o base.1),
      R ((L.map (plaquette k (C := C) M o base.1)).prod x) =
        (L.map (plaquette k (C := C) M o' base'.1)).prod (R x) := by
    intro L
    induction L with
    | nil => intro x; rfl
    | cons a L ih =>
      intro x
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [hR, ih]
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have := Fintype.ofFinite V
  let T : stateSpace k C M o base ≃ₗ[k] stateSpace k C M o' base' :=
    (LinearEquiv.ofBijective _ hπ).trans (R.trans (LinearEquiv.ofBijective _ hπ').symm)
  have hT : ∀ x, weightedDualGraphMap k M o' base'.1 r.1 (T x) =
      R (weightedDualGraphMap k M o base.1 r.1 x) := fun x =>
    (LinearEquiv.ofBijective _ hπ').apply_symm_apply _
  refine ⟨T, LinearMap.ext fun x => hπ'.1 ?_⟩
  have h1 := LinearMap.congr_fun (dualGraphMap_comp_cylinderProjector_eq_prod_plaquette k M o
    base r Finset.univ.toList (Finset.nodup_toList _) fun p =>
      Finset.mem_toList.2 (Finset.mem_univ p)) x
  have h2 := LinearMap.congr_fun (dualGraphMap_comp_cylinderProjector_eq_prod_plaquette k M o'
    base' r Finset.univ.toList (Finset.nodup_toList _) fun p =>
      Finset.mem_toList.2 (Finset.mem_univ p)) (T x)
  simp only [LinearMap.comp_apply] at h1 h2
  calc weightedDualGraphMap k M o' base'.1 r.1 (T (cylinderProjector k M o base r x))
      = R (weightedDualGraphMap k M o base.1 r.1 (cylinderProjector k M o base r x)) := hT _
    _ = R ((Finset.univ.toList.map (plaquette k (C := C) M o base.1)).prod
          (weightedDualGraphMap k M o base.1 r.1 x)) := congrArg R h1
    _ = (Finset.univ.toList.map (plaquette k (C := C) M o' base'.1)).prod
          (R (weightedDualGraphMap k M o base.1 r.1 x)) := hprod _ _
    _ = (Finset.univ.toList.map (plaquette k (C := C) M o' base'.1)).prod
          (weightedDualGraphMap k M o' base'.1 r.1 (T x)) := by rw [hT]
    _ = weightedDualGraphMap k M o' base'.1 r.1 (cylinderProjector k M o' base' r (T x)) :=
        h2.symm

/-- The image of the cylinder projector is the string-net space of the closed surface: the map
from the state space to that space restricts to a bijection from the range of the projector. -/
theorem bijOn_toClosed_comp_dualGraphMap_range_cylinderProjector :
    Set.BijOn (dualGraphMap k M o base ⟨r.1, r.2.1, r.2.2.2⟩)
      (LinearMap.range (cylinderProjector k M o base r)) Set.univ :=
  bijOn_toClosed_comp_weightedDualGraphMap k M o base.1 base.2 ⟨r.1, r.2.1⟩

/-- The orientation of the edges, the first sides of the faces and the square roots only write
the operator down: the images of the cylinder projectors for two choices of them are isomorphic,
both being the string-net space of the closed surface. -/
theorem nonempty_linearEquiv_range_cylinderProjector (o' : Orientation M)
    (base' : {b : F → D // ∀ f, M.face (b f) = f})
    (r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    Nonempty (LinearMap.range (cylinderProjector k M o base r) ≃ₗ[k]
      LinearMap.range (cylinderProjector k M o' base' r')) :=
  nonempty_linearEquiv_range_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩ o' base'.1 base'.2
    ⟨r'.1, r'.2.1⟩

/-- The cylinder projector is not zero exactly when the string-net space of the closed surface
is not zero. -/
theorem cylinderProjector_ne_zero_iff :
    cylinderProjector k M o base r ≠ 0 ↔ Nontrivial (closedSpace k C M o base.1) :=
  weightedCylinderSum_ne_zero_iff k M o base.1 base.2 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- For a fusion category with one class of simple objects the cylinder projector is the
identity. -/
theorem cylinderProjector_eq_id_of_subsingleton [Subsingleton (SimpleClass C)] :
    cylinderProjector k M o base r = LinearMap.id :=
  weightedCylinderSum_eq_id_of_subsingleton k M o base.1 base.2 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

end Fusion

/-! ### Other decompositions of the cylinder -/

section Move

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- The cylinder cut in two layers along the decomposition without an edge between two faces
has the state sum of the product decomposition: the state sum of the layer that erases the
edge, followed by the state sum of the layer that adds it again, is the cylinder projector. -/
theorem addEdgeStateSum_comp_eraseEdgeStateSum_eq_cylinderProjector
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbaseM : ∀ f, M.face (base f) = f) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    addEdgeStateSum k h ho hd hd' hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩ ∘ₗ
        eraseEdgeStateSum k h ho hd hd' hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩ =
      cylinderProjector k M o ⟨base, hbaseM⟩ r :=
  addEdgeStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩

/-- The cylinder cut in two layers along the decomposition without a vertex of valency two has
the state sum of the product decomposition: the state sum of the layer that erases the vertex,
followed by the state sum of the layer that adds it again, is the cylinder projector. -/
theorem addVertexStateSum_comp_eraseVertexStateSum_eq_cylinderProjector
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) = ∑ᶠ i : SimpleClass C, dim i.out ≫ dim i.out}) :
    addVertexStateSum k h ho hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩ Dg ∘ₗ
        eraseVertexStateSum k h ho hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩ Dg =
      cylinderProjector k M o ⟨base, hbaseM⟩ r :=
  addVertexStateSum_comp_eraseVertexStateSum k h ho hbaseM hbase hbase' ⟨r.1, r.2.1, r.2.2.2⟩ Dg

end Move

/-! ### Values -/

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
    r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i})

/-- On the sphere with one vertex, one edge and two faces the cylinder projector is the
identity: the image of the projector is the whole state space. -/
theorem cylinderProjector_loopSphere :
    cylinderProjector k loopSphere loopSphereOrientation ⟨id, by decide⟩ r = LinearMap.id :=
  weightedCylinderSum_loopSphere k r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The boundary of the tetrahedron, with the sides `0`, `1`, `2`, `4` as the first sides of
its four triangles and any orientation of its six edges: the cylinder over it has the product
decomposition into four prisms, and the cylinder operator is a projector. -/
theorem cylinderProjector_tetrahedron_comp_self (o : Orientation tetrahedron) :
    cylinderProjector k tetrahedron o ⟨![0, 1, 2, 4], by decide⟩ r ∘ₗ
        cylinderProjector k tetrahedron o ⟨![0, 1, 2, 4], by decide⟩ r =
      cylinderProjector k tetrahedron o ⟨![0, 1, 2, 4], by decide⟩ r :=
  cylinderProjector_comp_self k tetrahedron o ⟨![0, 1, 2, 4], by decide⟩ r

end Values

/-! ### Graded vector spaces -/

section VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The cylinder projector is not the identity in general: for the graded vector spaces of a
nontrivial finite group, the operator of the cylinder over the sphere with two vertices joined
by two edges is not the identity, for every choice of the square roots of the dimensions. -/
theorem cylinderProjector_bigonSphere_vecG_ne_id (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧
      r (SimpleClass.unit k (VecG k ω)) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderProjector k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r ≠ LinearMap.id :=
  weightedCylinderSum_bigonSphere_vecG_ne_id ω o ho0 ho3 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

end VecG

end CylinderProjectorSanity

end StringNet

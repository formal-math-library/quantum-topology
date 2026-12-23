import Canon.StringNet.Cylinder
import Canon.Lemmas.Supplements.CylinderBigonMatrix
import Canon.Lemmas.StringNet.CylinderBigonEntries
import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.CylinderTrivial
import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.StateRebase
import Canon.Lemmas.StringNet.StateReorient
import Canon.Lemmas.StringNet.StateSumLoops
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.WeightedDualGraphMap
import Canon.Lemmas.StringNet.Weights

/-!
# Tests for the state-sum operator of a cylinder

* The cells of the cylinder. The prisms over the faces add a loop around every vertex: on a
  tensor product of vertex colours, `StringNet.loopsTensor` gives the vertex colours of
  `StringNet.graphWithLoops`. The vertical 2-cells change the colours: `StringNet.project` does not
  depend on the chosen dual families, between different labellings by simple objects it is
  zero, from a labelling to itself it is the inverse of the product of the dimensions, and the
  changes to all labellings, weighted by the dimensions, add up to the identity in the
  string-net space.
* Lemma 5.4 of the source, for a spherical fusion category over an algebraically closed field
  of characteristic zero: the map from the state space to the string-net space carries the
  state-sum operator of the cylinder to the product of the plaquette operators of all vertices,
  and this determines the operator. So the operator is a projector, its range corresponds to
  the vectors fixed by all plaquette operators, it does not change the class in the closed
  surface, and it is zero only if the string-net space of the closed surface is. Another choice
  of the square roots conjugates the operator by signs on the summands of the state space, and
  the opposite square roots give the same operator. Another orientation of the edges gives the
  operator carried over by the isomorphism of the state spaces, when the square roots agree on
  dual classes, and other first sides of the faces give the operator carried over by the
  isomorphism of the state spaces that turns the vertex colours.
* Values. On a surface without cells the operator is the identity, and so it is for a category
  with one class of simple objects. On the sphere with one vertex, one edge and two faces it is
  the identity for every spherical fusion category in characteristic zero: the loop around
  the vertex bounds a disc. On the sphere with two vertices joined by two
  edges it is not the identity for the graded vector spaces of a nontrivial finite group: it
  has rank `1` on a space of dimension the order of the group, and every entry of the operator,
  from the line of a labelling `(g, g⁻¹)` to the line of a labelling `(h, h⁻¹)`, is not zero.
* The weights. The sum with arbitrary weights, `StringNet.weightedCylinderSum`, is homogeneous of
  degree twice the number of edges in the weights; with the doubled square roots, which are not
  square roots of the dimensions, it is four times the identity on the sphere with one vertex
  and not a projector.
-/

namespace StringNet

namespace CylinderSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB Autonomous
  TensorNetwork StateSum
open scoped TensorProduct

universe w v u t

/-! ### The cells of the cylinder -/

section Cells

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsFusion k C] in
/-- On a strand that leaves a face with its colour, a pair of morphisms acts by the first. -/
theorem signedMap_true {X Y : C} (β : X ⟶ Y) (γ : Y ⟶ X) : signedMap true β γ = β :=
  rfl

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsFusion k C] in
/-- On a strand that leaves a face with the dual colour, a pair of morphisms acts by the dual
of the second. -/
theorem signedMap_false {X Y : C} (β : X ⟶ Y) (γ : Y ⟶ X) : signedMap false β γ = γᘁ :=
  rfl

omit [IsAlgClosed k] [IsFusion k C] in
/-- The prisms over the faces add a loop around every vertex: on a tensor product of vertex
colours they give the vertex colours of the graph with the loops added. -/
theorem loopsTensor_tprod (a : V → C) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    loopsTensor k M o base a X (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k (graphWithLoops C o base a ⟨X, ψ⟩).2 :=
  PiTensorProduct.map_tprod _ _

/-- The chosen families of morphisms `X ⟶ Y` and `Y ⟶ X` are dual for the trace pairing. -/
theorem isDualPair_traceBasis_traceDualBasis (X Y : C) :
    IsDualPair (tracePairing (scalarTraceForm k) X Y) (traceBasis k X Y)
      (traceDualBasis k X Y) :=
  isDualPair_traceBasis k X Y

/-- The choice of the dual families is harmless: the change of colours is the same sum for any
dual pairs of families for the trace pairings. -/
theorem project_eq_sum_of_isDualPair (hbase : ∀ f, M.face (base f) = f) [Fintype E]
    [DecidableEq E] (X Y : E → C) {ι : E → Type*} [∀ e, Fintype (ι e)]
    (b : ∀ e, ι e → (X e ⟶ Y e)) (b' : ∀ e, ι e → (Y e ⟶ X e))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm k) (X e) (Y e)) (b e) (b' e)) :
    project k M o base X Y = ∑ s : ∀ e, ι e,
      PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
        (listMap (fun d => signedMap (o.1 d) (b (M.edge d) (s (M.edge d)))
            (b' (M.edge d) (s (M.edge d))))
          (walk M (base f))) :=
  project_eq_sum k M o base hbase X Y b b' hb

/-- The change of colours between two different labellings by classes of simple objects is
zero. -/
theorem project_out_eq_zero {l l' : E → SimpleClass C} (h : l ≠ l') :
    project k M o base (fun e => (l e).out) (fun e => (l' e).out) = 0 :=
  project_out_of_ne k M o base h

/-- The change of colours from a labelling by classes of simple objects to itself is the
inverse of the product of the dimensions of the labels. -/
theorem project_out_eq_smul_id (hbase : ∀ f, M.face (base f) = f) [Fintype E] [DecidableEq E]
    (l : E → SimpleClass C) :
    project k M o base (fun e => (l e).out) (fun e => (l e).out) =
      (∏ e, scalarDim k (l e).out)⁻¹ • LinearMap.id :=
  project_out_self k M o base hbase l

/-- Completeness: in the string-net space the class of a coloured graph is the sum, over the
labellings of the edges by classes of simple objects, of the classes of its changes of colours
to the labelling, weighted by the product of the dimensions of the labels. -/
theorem sum_prod_scalarDim_smul_graphClass_project (hbase : ∀ f, M.face (base f) = f)
    [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)] (X : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) :
    ∑ l : E → SimpleClass C, (∏ e, scalarDim k (l e).out) •
        graphClass k M o base (fun e => (l e).out)
          (toMixedSpace k M o base (fun e => (l e).out)
            (project k M o base X (fun e => (l e).out) x)) =
      graphClass k M o base X (toMixedSpace k M o base X x) :=
  sum_prod_smul_graphClass_project k M o base hbase X x

end Cells

/-! ### Lemma 5.4 of the source -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

omit [CharZero k] in
/-- The choices that the operator takes exist for every combinatorial map and every spherical
fusion category: a side of every face, and square roots of the dimensions that agree on a class
and its dual class. -/
theorem exists_firstSides_and_roots :
    Nonempty {b : F → D // ∀ f, M.face (b f) = f} ∧
      Nonempty {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
        ∀ i, r (SimpleClass.dual k i) = r i} := by
  choose b hb using M.face_surjective
  obtain ⟨r, hr, _, hd⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  exact ⟨⟨⟨b, hb⟩⟩, ⟨⟨r, hr, hd⟩⟩⟩

/-- The map from the state space to the string-net space carries the state-sum operator of the
cylinder to the sum, over the colourings `κ` of the vertices by classes of simple objects, of
the operators that add a loop coloured `κ v` around every vertex `v`, weighted by the product
of the dimensions of the `κ v` and divided by the sum of the squares of the dimensions for every
vertex. -/
theorem dualGraphMap_comp_cylinderStateSum_eq_finsum_loops (hbase : ∀ f, M.face (base f) =
    f) (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    weightedDualGraphMap k M o base r.1 ∘ₗ cylinderStateSum k M o ⟨base, hbase⟩ r =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, scalarDim k (κ v).out) •
          (loops k M o base (fun v => (κ v).out) ∘ₗ weightedDualGraphMap k M o base r.1) :=
  weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- Lemma 5.4 of the source: the map from the state space to the string-net space of the
surface without the vertices carries the state-sum operator of the cylinder to the product of
the plaquette operators of all vertices, taken along any list of the vertices without
repetitions. -/
theorem dualGraphMap_comp_cylinderStateSum_eq_prod_plaquette
    (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) (L : List V)
    (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    weightedDualGraphMap k M o base r.1 ∘ₗ cylinderStateSum k M o ⟨base, hbase⟩ r =
      (L.map (plaquette k (C := C) M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1 :=
  weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base hbase r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) L hL hmem

/-- Lemma 5.4 determines the operator: an operator on the state space that the map to the
string-net space carries to the product of the plaquette operators of all vertices is the
state-sum operator of the cylinder. -/
theorem eq_cylinderStateSum_of_dualGraphMap_comp (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) (L : List V)
    (hL : L.Nodup) (hmem : ∀ p, p ∈ L)
    (T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M o base)
    (hT : weightedDualGraphMap k M o base r.1 ∘ₗ T =
      (L.map (plaquette k (C := C) M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1) :
    T = cylinderStateSum k M o ⟨base, hbase⟩ r := by
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).1 ?_
  exact (LinearMap.congr_fun hT x).trans (LinearMap.congr_fun
    (dualGraphMap_comp_cylinderStateSum_eq_prod_plaquette k M o base hbase r L hL hmem)
        x).symm

/-- The state-sum operator of the cylinder is a projector. -/
theorem cylinderStateSum_comp_self (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base, hbase⟩ r ∘ₗ cylinderStateSum k M o ⟨base, hbase⟩ r =
      cylinderStateSum k M o ⟨base, hbase⟩ r :=
  weightedCylinderSum_comp_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The image of the range of the state-sum operator of the cylinder in the string-net space
is the space of the vectors fixed by every plaquette operator, the ground states. -/
theorem map_range_cylinderStateSum_eq_iInf_ker (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    (LinearMap.range (cylinderStateSum k M o ⟨base, hbase⟩ r)).map
        (weightedDualGraphMap k M o base r.1) =
      ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) :=
  map_range_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The state-sum operator of the cylinder does not change the class of a vector in the
string-net space of the closed surface. -/
theorem toClosed_comp_dualGraphMap_comp_cylinderStateSum_eq
    (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1 ∘ₗ
        cylinderStateSum k M o ⟨base, hbase⟩ r =
      toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1 :=
  toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The state-sum operator of the cylinder is not zero exactly when the string-net space of
the closed surface is not zero. -/
theorem cylinderStateSum_ne_zero_iff (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base, hbase⟩ r ≠ 0 ↔ Nontrivial (closedSpace k C M o base) :=
  weightedCylinderSum_ne_zero_iff k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The choice of the square roots is harmless: for two choices `r` and `r'` of square roots of
the dimensions, the state-sum operators of the cylinder are conjugate by an automorphism of
the state space that multiplies the summand of every labelling by a sign. -/
theorem exists_comp_cylinderStateSum_eq_cylinderStateSum_comp
    (hbase : ∀ f, M.face (base f) = f)
    (r r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ T : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        T (labelIncl k C M o base l x) = labelIncl k C M o base l x ∨
          T (labelIncl k C M o base l x) = -labelIncl k C M o base l x) ∧
      T.toLinearMap ∘ₗ cylinderStateSum k M o ⟨base, hbase⟩ r' =
        cylinderStateSum k M o ⟨base, hbase⟩ r ∘ₗ T.toLinearMap := by
  have hr : ∀ i, r.1 i ^ 2 = scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hr' : ∀ i, r'.1 i ^ 2 = scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r'.2.1 i)
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨T, hT, hπ⟩ := exists_weightedDualGraphMap_eq_comp_of_sq_eq (M := M) (o := o)
    (base := base) r.1 r'.1 hr0 fun i => (hr' i).trans (hr i).symm
  refine ⟨T, hT, LinearMap.ext fun x =>
    (bijective_weightedDualGraphMap k M o base hbase r.1 hr0).1 ?_⟩
  have h := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r.1
      hr)
  have h' := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase
      r'.1 hr')
  have hπ' : ∀ y, weightedDualGraphMap k M o base r.1 (T y) =
      weightedDualGraphMap k M o base r'.1 y := fun y => (LinearMap.congr_fun hπ y).symm
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have := Fintype.ofFinite (V → SimpleClass C)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, finsum_eq_sum_of_fintype,
    LinearMap.smul_apply, LinearMap.sum_apply] at h h' ⊢
  exact (hπ' _).trans ((h' x).trans ((h (T x)).trans (by simp only [hπ'])).symm)

/-- The choice of the orientation of the edges is harmless, as the square roots
agree on a class and its dual class: the isomorphism of the state spaces for two
orientations, which takes the summand of a labelling to the summand of the labelling with the
dual classes on the edges whose orientation changes, carries the state-sum operator of the
cylinder for the one orientation to the operator for the other. -/
theorem cylinderStateSum_comp_stateReorient (hbase : ∀ f, M.face (base f) = f)
    (o' : Orientation M)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o' ⟨base, hbase⟩ r ∘ₗ (stateReorient k M o o' base).toLinearMap =
      (stateReorient k M o o' base).toLinearMap ∘ₗ cylinderStateSum k M o ⟨base, hbase⟩ r :=
  weightedCylinderSum_comp_stateReorient k M o o' base hbase r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) r.2.2

/-- The choice of the first sides of the faces is harmless: the isomorphism of the state spaces
for two choices of a first side of every face, which turns the colour of the vertex in every
face around the vertex, carries the state-sum operator of the cylinder for the one choice to the
operator for the other. -/
theorem cylinderStateSum_comp_stateRebase (hbase : ∀ f, M.face (base f) = f) {base' : F → D}
    (hbase' : ∀ f, M.face (base' f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base', hbase'⟩ r ∘ₗ
        (stateRebase k o fun f => (hbase f).trans (hbase' f).symm).toLinearMap =
      (stateRebase k o fun f => (hbase f).trans (hbase' f).symm).toLinearMap ∘ₗ
        cylinderStateSum k M o ⟨base, hbase⟩ r := by
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  obtain ⟨L, hL, hmem⟩ := Finite.exists_univ_list V
  set h : ∀ f, M.face (base f) = M.face (base' f) := fun f => (hbase f).trans (hbase' f).symm
  have hr2 : ∀ i, r.1 i ^ 2 = scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hr0 : ∀ i, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  have h54 := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o
    base hbase r.1 hr2 L hL hmem
  have h54' := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o
    base' hbase' r.1 hr2 L hL hmem
  have hS := weightedDualGraphMap_comp_stateRebase k (C := C) o h r.1
  have hP : ∀ (L : List V) (x : space k C M o base),
      rebase k o h ((L.map (plaquette k (C := C) M o base)).prod x) =
        (L.map (plaquette k (C := C) M o base')).prod (rebase k o h x) := by
    intro L
    induction L with
    | nil => intro x; rfl
    | cons p L ih =>
      intro x
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
        Module.End.mul_apply, rebase_plaquette, ih]
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base' hbase' r.1 hr0).1 ?_
  have e1 := LinearMap.congr_fun h54' (stateRebase k o h x)
  have e2 := LinearMap.congr_fun hS x
  have e3 := LinearMap.congr_fun hS (weightedCylinderSum k M o base r.1 x)
  have e4 := LinearMap.congr_fun h54 x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2 e3 e4 ⊢
  change weightedDualGraphMap k M o base' r.1
      (weightedCylinderSum k M o base' r.1 (stateRebase k o h x)) =
    weightedDualGraphMap k M o base' r.1
      (stateRebase k o h (weightedCylinderSum k M o base r.1 x))
  rw [e1, e2, e3, e4, hP]

/-- For a fusion category with one class of simple objects the state-sum operator of the
cylinder is the identity. -/
theorem cylinderStateSum_eq_id_of_subsingleton (hbase : ∀ f, M.face (base f) = f)
    [Subsingleton (SimpleClass C)]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base, hbase⟩ r = LinearMap.id :=
  weightedCylinderSum_eq_id_of_subsingleton k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

end Fusion

/-! ### Values -/

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The state sum on the summand of a labelling `l`: the sum, over the labellings `l'` of the
top edges and the colourings `κ` of the vertical edges, of the vertex colours with the loops
coloured by `κ` added and the colours changed to `l'`, in the summand of `l'`, with the product
of the weights of the cells. -/
theorem weightedCylinderSum_labelIncl [Fintype (E → SimpleClass C)] [Fintype (V → SimpleClass C)]
    (r : SimpleClass C → k) (l : E → SimpleClass C) (x : labelSpace k C M o base l) :
    weightedCylinderSum k M o base r (labelIncl k C M o base l x) =
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ l' : E → SimpleClass C, ∑ κ : V → SimpleClass C,
          ((∏ᶠ v, scalarDim k (κ v).out) * ∏ᶠ e, r (l e) * r (l' e)) •
            labelIncl k C M o base l'
              (project k M o base (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out)
                (loopsTensor k M o base (fun v => (κ v).out) (fun e => (l e).out) x)) := by
  classical
  revert x
  intro (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
  refine (congrArg (fun y : labelSumSpace k C M o base =>
      (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • y)
    (toModule_apply_labelIncl k M o base _ l x)).trans ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The weights enter the state sum once for every edge of the bottom and once for every edge
of the top of the cylinder: the sum with arbitrary weights is homogeneous in the weights of
degree twice the number of edges. -/
theorem weightedCylinderSum_mul (r : SimpleClass C → k) (c : k) :
    weightedCylinderSum k M o base (fun i => c * r i) =
      c ^ (2 * Nat.card E) • weightedCylinderSum k M o base r := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have := Fintype.ofFinite (E → SimpleClass C)
  have := Fintype.ofFinite (V → SimpleClass C)
  have hw : ∀ l l' : E → SimpleClass C, ∏ᶠ e, c * r (l e) * (c * r (l' e)) =
      c ^ (2 * Nat.card E) * ∏ᶠ e, r (l e) * r (l' e) := fun l l' => by
    rw [pow_mul, ← finprod_const_mul_eq_pow_card_mul]
    exact finprod_congr fun e => by ring
  have key : ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
      weightedCylinderSum k M o base (fun i => c * r i) (labelIncl k C M o base l x) =
        c ^ (2 * Nat.card E) • weightedCylinderSum k M o base r (labelIncl k C M o base l x) := by
    intro l x
    rw [weightedCylinderSum_labelIncl, weightedCylinderSum_labelIncl]
    simp only [hw, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    ring
  exact stateSpace_hom_ext fun l ψ => key l (PiTensorProduct.tprod k ψ)

variable [CharZero k] [IsSpherical C]

/-- The opposite square roots of the dimensions give the same state-sum operator of the
cylinder. -/
theorem cylinderStateSum_neg (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base, hbase⟩
        ⟨fun i => -r.1 i, fun i => by rw [neg_sq]; exact r.2.1 i,
          fun i => congrArg Neg.neg (r.2.2 i)⟩ =
      cylinderStateSum k M o ⟨base, hbase⟩ r := by
  have h := weightedCylinderSum_mul k M o base r.1 (-1)
  rw [pow_mul, neg_one_sq, one_pow, one_smul] at h
  refine Eq.trans ?_ h
  exact congrArg (weightedCylinderSum k M o base) (funext fun i => (neg_one_mul _).symm)

/-- On a surface without cells the state-sum operator of the cylinder is the identity. -/
theorem cylinderStateSum_of_isEmpty [IsEmpty V] (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k M o ⟨base, hbase⟩ r = LinearMap.id := by
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)).1 ?_
  have h := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) x
  rw [Nat.card_of_isEmpty, pow_zero, one_smul, finsum_unique, finprod_of_isEmpty, one_smul,
    loops_eq_id_of_isEmpty] at h
  exact h

/-- On the sphere with one vertex, one edge and two faces the state-sum operator of the
cylinder is the identity: the loop around the vertex bounds a disc, so it is worth its dimension,
and the weights `D⁻²` and `d_κ` of the vertical edge add up to `1`. -/
theorem cylinderStateSum_loopSphere
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k loopSphere loopSphereOrientation ⟨id, by decide⟩ r = LinearMap.id := by
  classical
  have hr : ∀ i, r.1 i ^ 2 = scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  have key : ∀ (l : Fin 1 → SimpleClass C)
      (x : ⨂[k] f : Fin 2, (𝟙_ C ⟶
        boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f)),
      weightedCylinderSum k loopSphere loopSphereOrientation id r.1
          (labelIncl k C loopSphere loopSphereOrientation id l x) =
        labelIncl k C loopSphere loopSphereOrientation id l x := by
    intro l x
    refine (congrArg (fun y : labelSumSpace k C loopSphere loopSphereOrientation id =>
        (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card (Fin 1) • y)
      (toModule_apply_labelIncl_loopSphere k r.1 r.1 r.1 (fun i => by rw [← hr, sq]) hr0
        (fun i => scalarDim k i.out) _ (fun l l' κ => ?_) l x)).trans ?_
    · rw [finprod_unique, finprod_unique]
      rfl
    · rw [smul_smul, Nat.card_unique, pow_one, div_self (hr0 _), mul_one]
      simp only [← sq]
      have hD : (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2) ≠ 0 :=
        categoryDim_out_ne_zero k (C := C)
      rw [inv_mul_cancel₀ hD, one_smul]
  exact stateSpace_hom_ext fun l ψ => key l (PiTensorProduct.tprod k ψ)

/-- Weights that are not square roots of the dimensions: with the weights `c * r i` in place of
the square roots `r i`, the sum on the sphere with one vertex is `c ^ 2` times the identity. -/
theorem weightedCylinderSum_loopSphere_mul
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) (c : k) :
    weightedCylinderSum k loopSphere loopSphereOrientation id (fun i => c * r.1 i) =
      c ^ 2 • LinearMap.id := by
  rw [weightedCylinderSum_mul, Nat.card_unique, mul_one]
  exact congrArg (fun T : labelSumSpace k C loopSphere loopSphereOrientation id →ₗ[k]
    labelSumSpace k C loopSphere loopSphereOrientation id => c ^ 2 • T)
    (cylinderStateSum_loopSphere k r)

/-- With the doubled square roots as weights the sum is not a projector: on the sphere with one
vertex it is four times the identity of a space that is not zero. -/
theorem weightedCylinderSum_loopSphere_two_mul_comp_self_ne
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    weightedCylinderSum k loopSphere loopSphereOrientation id (fun i => 2 * r.1 i) ∘ₗ
        weightedCylinderSum k loopSphere loopSphereOrientation id (fun i => 2 * r.1 i) ≠
      weightedCylinderSum k loopSphere loopSphereOrientation id (fun i => 2 * r.1 i) := by
  rw [weightedCylinderSum_loopSphere_mul k r]
  obtain ⟨x, hx⟩ := exists_labelIncl_ne_zero k loopSphere loopSphereOrientation id
    (fun _ => SimpleClass.unit k C) fun _ => SimpleClass.nonempty_unit_out_iso k
  intro h
  have h1 := LinearMap.congr_fun h
    (labelIncl k C loopSphere loopSphereOrientation id (fun _ => SimpleClass.unit k C) x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h1
  have h2 : ((2 : k) ^ 2 * 2 ^ 2 - 2 ^ 2) •
      labelIncl k C loopSphere loopSphereOrientation id (fun _ => SimpleClass.unit k C) x = 0 := by
    rw [sub_smul, h1, sub_self]
  exact hx ((smul_eq_zero.1 h2).resolve_left (by norm_num))

end Values

/-! ### Graded vector spaces -/

section VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The state-sum operator of the cylinder is not the identity in general: for the graded
vector spaces of a nontrivial finite group, the operator of the cylinder over the sphere with
two vertices joined by two edges is not the identity, for every choice of square roots of the
dimensions. The state space has the order of the group as its dimension, the string-net space
of the sphere is a line. -/
theorem cylinderStateSum_bigonSphere_vecG_ne_id (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    cylinderStateSum k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r ≠ LinearMap.id :=
  weightedCylinderSum_bigonSphere_vecG_ne_id ω o ho0 ho3 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- The value on the sphere with two vertices joined by two edges: for the graded vector
spaces of a finite group `G` the state space has dimension the order of `G`, one labelling for
every element, and the operator of the cylinder has rank `1`, the loops around the two vertices
carrying every labelling to every other one. Without those loops the rank would be the order
of `G`. -/
theorem finrank_range_cylinderStateSum_bigonSphere_vecG (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    Module.finrank k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]) = Nat.card G ∧
      Module.finrank k (LinearMap.range
        (cylinderStateSum k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r)) = 1 :=
  ⟨finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3,
    finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 ⟨r.1, r.2.1⟩⟩

omit [Nontrivial G] in
/-- The entries on the sphere with two vertices joined by two edges: for the graded vector
spaces of a finite group the operator of the cylinder takes every non-zero vector with a
labelling to a vector with a non-zero component on every labelling `(h, h⁻¹)` of the two edges.
The loop of degree `s` around the first vertex turns the labelling `(g, g⁻¹)` into
`(s⁻¹ * g, g⁻¹ * s)`, and the vertical 2-cells change the labels accordingly. -/
theorem component_cylinderStateSum_bigonSphere_vecG_ne_zero (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧ ∀ i, r (SimpleClass.dual k i) = r i})
    (l l' : Fin 2 → SimpleClass (VecG k ω))
    (hl' : TensorCat.VecG.classDeg k ω (l' 1) = (TensorCat.VecG.classDeg k ω (l' 0))⁻¹)
    (x : ⨂[k] f : Fin 2,
      (𝟙_ (VecG k ω) ⟶ boundaryWord bigonSphere o ![0, 1] (fun e => (l e).out) f))
    (hx : x ≠ 0) :
    DirectSum.component k (Fin 2 → SimpleClass (VecG k ω))
      (fun m => labelSpace k (VecG k ω) bigonSphere o ![0, 1] m) l'
      (cylinderStateSum k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r
        (labelIncl k (VecG k ω) bigonSphere o ![0, 1] l x)) ≠ 0 :=
  component_weightedCylinderSum_bigonSphere_vecG_ne_zero o ho0 ho3 ⟨r.1, r.2.1⟩ l l' hl' x hx

end VecG

end CylinderSanity

end StringNet

namespace Supplements.Cylinder

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB StringNet
open scoped TensorProduct

universe u v t

/-! ### The operator for graded vector spaces, entry by entry -/

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The matrix of the operator on the sphere with two vertices joined by two edges: for the
graded vector spaces of a finite group `G` the state space has a basis with one vector for every
element `g`, in the summand of the labelling `(g, g⁻¹)`, in which every entry of the matrix is
the inverse of the order of `G`. -/
theorem exists_basis_repr_cylinderStateSum_bigonSphere_vecG (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ b : Module.Basis G k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]),
      (∀ g, b g ∈ LinearMap.range (labelIncl k (VecG k ω) bigonSphere o ![0, 1]
        ![VecG.simpleClassEquiv k ω g, VecG.simpleClassEquiv k ω g⁻¹])) ∧
      ∀ g h, b.repr (cylinderStateSum k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩ r
        (b g)) h = (Nat.card G : k)⁻¹ :=
  exists_basis_repr_weightedCylinderSum_bigonSphere_vecG o ho0 ho3 ⟨r.1, r.2.1⟩

/-- The loops cross the strands in opposite directions at the two ends of an edge. So for the
graded vector spaces of a finite group and every surface, the entry of the operator from a
labelling `l` to a labelling `l'` is zero unless there are elements `s v` of the group, one for
every vertex, such that `l'` has the degree `(s v)⁻¹ * g * s w` on an edge from `v` to `w` on
which `l` has the degree `g`. -/
theorem exists_gauge_of_component_cylinderStateSum_vecG_ne_zero {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out) ∧ ∀ i, r (SimpleClass.dual k i) = r i})
    (l l' : E → SimpleClass (VecG k ω)) (x : labelSpace k (VecG k ω) M o base.1 l)
    (h : labelProj k (VecG k ω) M o base.1 l' (cylinderStateSum k (C := VecG k ω) M o base r
      (labelIncl k (VecG k ω) M o base.1 l x)) ≠ 0) :
    ∃ s : V → G, ∀ d, o.1 d = true →
      VecG.classDeg k ω (l' (M.edge d)) = (s (M.vert d))⁻¹ * VecG.classDeg k ω (l (M.edge d)) *
        s (M.vert (M.flip d)) := by
  classical
  have : Finite (SimpleClass (VecG k ω)) := SimpleClass.finite_of_isFiniteAbelian k _
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  have := Fintype.ofFinite (E → SimpleClass (VecG k ω))
  have := Fintype.ofFinite (V → SimpleClass (VecG k ω))
  by_contra hs
  push Not at hs
  refine h ?_
  have hx := CylinderSanity.weightedCylinderSum_labelIncl k M o base.1 r.1 l x
  refine (congrArg (labelProj k (VecG k ω) M o base.1 l') hx).trans ?_
  rw [map_smul, map_sum]
  refine (congrArg _ (Finset.sum_eq_zero fun m _ => ?_)).trans (smul_zero _)
  rw [map_sum]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [map_smul]
  refine (congrArg _ ?_).trans (smul_zero _)
  by_cases hm : m = l'
  · subst hm
    obtain ⟨d, hd, hne⟩ := hs fun v => VecG.classDeg k ω (κ v)
    have hp := project_loopColour_eq_zero o base.1 (fun v => (κ v).out) (fun e => (l e).out)
      (fun v => VecG.classDeg k ω (κ v)) (fun e => VecG.classDeg k ω (l e))
      (fun v => VecG.nonempty_out_iso_single_classDeg (κ v))
      (fun e => VecG.nonempty_out_iso_single_classDeg (l e)) m (e := M.edge d)
      (by rwa [posDart_edge_of_pos M o hd, ← vert_flip_eq_vert_next])
    exact (labelProj_labelIncl_self m _).trans (LinearMap.congr_fun hp _)
  · exact labelProj_labelIncl_of_ne hm _

end Supplements.Cylinder

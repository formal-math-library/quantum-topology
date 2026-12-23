import Canon.StringNet.VertexMove
import Canon.StringNet.StateSpace.Sanity
import Canon.StringNet.VertexNet.Sanity
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.LoopSphereCylinder
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.StringNet.VertexMoveClosed
import Canon.Lemmas.StringNet.VertexMoveCylinder
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.StringNet.Weights

/-!
# Tests for the state sums of the erasure and of the addition of a vertex

Tests of `StringNet.eraseVertexStateSum` and `StringNet.addVertexStateSum`, the state-sum
operators `f = A' ∘ G ∘ A` and `f' = A ∘ H ∘ A'` of the cylinders between a cell decomposition and
the decomposition with a vertex of valency two erased; here `A` and `A'` are the state-sum
operators of the cylinders over the two decompositions and `G`, `H` the operators
`StringNet.weightedEraseVertex`, `StringNet.weightedAddVertex` of the cells of the move.

* `f ∘ A = f = A' ∘ f` and `f' ∘ A' = f' = A ∘ f'`: the state sums of the cylinders absorb the
  cylinders over the decompositions at their ends; `f ∘ f' = A'` and `f' ∘ f = A`: adding a
  vertex and erasing it again, or erasing a vertex and adding it again, is the cylinder over
  the decomposition where one starts, so `f` and `f'` are inverse isomorphisms between the
  ranges of `A` and `A'`.
* Under the maps `π` to the string-net spaces, `f` is `Dg⁻¹` times the map that fills in the
  puncture at the erased vertex after `π ∘ A`, and `f'` followed by that map is `Dg` times
  `π' ∘ A'`. Since `π'` is injective, the first property determines `f`.
* In the string-net spaces of the closed surfaces the move is not seen: the map that fills in
  the erased vertex induces an isomorphism `T` of these spaces, and with `ρ` and `ρ'` the maps
  `Dg⁻¹ ^ |V| • toClosed ∘ π` of the two decompositions, `ρ' ∘ f = T ∘ ρ` and `T ∘ ρ ∘ f' = ρ'`
  (Lemma 5.2 of the source for this move).
* The triangle of Lemma 5.2 vector by vector: in the string-net space of the closed surface the
  string net of `f x` is `Dg⁻¹` times the string net of `x` with the erased vertex filled in.
  The factor cannot be chosen: a triangle that commutes up to a scalar has the scalar `Dg⁻¹`
  wherever that string-net space is not zero, and for graded vector spaces of a nontrivial
  group on the sphere, where `Dg ^ 2` is the order of the group, the triangle without the
  factor does not commute.
* The weights: changing the sign of `Dg` changes the sign of `f` and of `f'`; changing the
  signs of the square roots `r` of the dimensions multiplies them by `-1` for every edge of the
  two decompositions.
* No choice of the cylinder's layers: `f = A' ∘ G` and `f' = A ∘ H`, so one product layer on top
  of the cells of either move is enough.
* `f` is the only operator `g` with `A' ∘ g = g` for which the triangle of Lemma 5.2 commutes.
* For every orientation and every choice of first sides of the decomposition without the vertex
  there are an orientation and first sides of the decomposition with it that agree with them.
* No choice: `f` is the only linear map that is, on string nets, `Dg⁻¹` times the product of
  the operators `B_p` of all vertices followed by the map that fills in the erased vertex, and
  `f'` is the only linear map `g` with `A ∘ g = g` and `f ∘ g = A'`; so neither depends on the
  dual bases chosen in the state sums.
* The square roots `r` and `Dg` that the state sums take exist, with `r` equal to `1` on the
  unit object and the same on dual objects, as the source fixes them.
* For graded vector spaces of a finite group `G` and the sphere with two vertices and two edges,
  whose state space has dimension `|G|`, against the line of the sphere with one vertex and a
  loop: `f'` is injective and `f` is surjective, and for `G` not trivial `f'` is not surjective
  and `f` is not injective.
* The range of `f'` for that sphere is the range of the cylinder, a line: one gauge class of
  flat connections.
* The operators `G` and `H` of the cells: `G ∘ H` is the identity, they are homogeneous of
  degree `-1` in `Dg` and of degree the number of edges of the two decompositions in `r`, and
  they do not vanish, in any pivotal fusion category.
-/

namespace StringNet

namespace VertexMoveSanity

universe w v u t

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

/-- The choices of a square root of the dimension of each simple object, the same for dual
objects, written out in the tests only by this name. -/
abbrev DimRoots (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsMultifusion k C] :
    Type (max w u) :=
  {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}

/-- The square roots of the sum of the squares of the dimensions of the simple objects, written
out in the tests only by this name. -/
abbrev GlobalDimRoot (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] : Type w :=
  {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}

/-! ### The state sums of the cylinders -/

section StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r : DimRoots k C) (Dg : GlobalDimRoot k C)

/-- The state sum of the cylinder from a decomposition to the decomposition with a vertex
erased absorbs the state sum of the cylinder over the decomposition where it starts. -/
theorem eraseVertexStateSum_comp_cylinderStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ cylinderStateSum k M o ⟨base, hbaseM⟩ r =
      eraseVertexStateSum k h ho hbase hbase' r Dg :=
  StringNet.eraseVertexStateSum_comp_cylinderStateSum k h ho hbaseM hbase hbase' r Dg

/-- The state sum of the cylinder from a decomposition to a decomposition with one more vertex
absorbs the state sum of the cylinder over the decomposition where it starts. -/
theorem addVertexStateSum_comp_cylinderStateSum :
    addVertexStateSum k h ho hbase hbase' r Dg ∘ₗ cylinderStateSum k M' o' ⟨base', hbase'⟩ r =
      addVertexStateSum k h ho hbase hbase' r Dg := by
  unfold addVertexStateSum cylinderStateSum
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
    weightedCylinderSum_comp_weightedCylinderSum k M' o' base' hbase' r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)]

/-- The state sum of the cylinder from a decomposition to the decomposition with a vertex
erased is not changed by the state sum of the cylinder over the new decomposition. -/
theorem cylinderStateSum_comp_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    cylinderStateSum k M' o' ⟨base', hbase'⟩ r ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      eraseVertexStateSum k h ho hbase hbase' r Dg :=
  StringNet.cylinderStateSum_comp_eraseVertexStateSum k h ho hbaseM hbase hbase' r Dg

/-- Adding a vertex and erasing it again: the state sum of the cylinder from the decomposition
with the vertex erased to the old decomposition, followed by the state sum of the cylinder
back, is the state sum of the cylinder over the decomposition with the vertex erased. This
fixes the product of the scalars of the two state sums. -/
theorem eraseVertexStateSum_comp_addVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
      cylinderStateSum k M' o' ⟨base', hbase'⟩ r :=
  StringNet.eraseVertexStateSum_comp_addVertexStateSum k h ho hbaseM hbase hbase' r Dg

/-- Erasing a vertex and adding it again: the state sum of the cylinder from a decomposition to
the decomposition with a vertex erased, followed by the state sum of the cylinder back, is the
state sum of the cylinder over the old decomposition. With the test before, the two state sums
are inverse isomorphisms between the ranges of the state sums of the cylinders over the two
decompositions. -/
theorem addVertexStateSum_comp_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    addVertexStateSum k h ho hbase hbase' r Dg ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      cylinderStateSum k M o ⟨base, hbaseM⟩ r :=
  StringNet.addVertexStateSum_comp_eraseVertexStateSum k h ho hbaseM hbase hbase' r Dg

/-- The state sum of the cylinder from a decomposition to a decomposition with one more vertex
is not changed by the state sum of the cylinder over the new decomposition. -/
theorem cylinderStateSum_comp_addVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    cylinderStateSum k M o ⟨base, hbaseM⟩ r ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
      addVertexStateSum k h ho hbase hbase' r Dg :=
  StringNet.cylinderStateSum_comp_addVertexStateSum k h ho hbaseM hbase hbase' r Dg

/-- On string nets, the state sum of the cylinder from a decomposition to the decomposition
with a vertex erased is `Dg⁻¹` times the map that fills in the puncture at the erased vertex,
after the state sum of the cylinder over the old decomposition. As the map `π'` to string nets
is injective, this determines the state sum; the weight `Dg⁻¹` is that of a vertex of the
boundary. -/
theorem weightedDualGraphMap_comp_eraseVertexStateSum :
    weightedDualGraphMap k M' o' base' r.1 ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      Dg.1⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base
          r.1 ∘ₗ
        cylinderStateSum k M o
          ⟨base, face_base_of_compatible h hbase hbase'⟩ r :=
  StringNet.weightedDualGraphMap_comp_eraseVertexStateSum k h ho hbase hbase' r Dg

/-- On string nets, the state sum of the cylinder from a decomposition to a decomposition with
one more vertex, followed by the map that fills in the puncture at the new vertex, is `Dg`
times the state sum of the cylinder over the decomposition where it starts. -/
theorem eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_addVertexStateSum
    (hbaseM : ∀ f, M.face (base f) = f) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r.1 ∘ₗ
        addVertexStateSum k h ho hbase hbase' r Dg =
      Dg.1 • weightedDualGraphMap k M' o' base' r.1 ∘ₗ
        cylinderStateSum k M' o' ⟨base', hbase'⟩ r :=
  StringNet.eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_addVertexStateSum k h ho
      hbaseM hbase
    hbase' r Dg

/-- The state sum of the erasure of a vertex in the string-net spaces of the closed surfaces
(Lemma 5.2 of the source for this move). The map that fills in the erased vertex induces an
isomorphism `T` of the string-net spaces of the closed surfaces, and with
`ρ = Dg⁻¹ ^ |V| • toClosed ∘ π` and `ρ'` the maps from the state spaces of the two
decompositions, the state sum `f` of the erasure satisfies `ρ' ∘ f = T ∘ ρ`. -/
theorem exists_linearEquiv_comp_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x)) ∧
      (Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r.1) ∘ₗ
          eraseVertexStateSum k h ho hbase hbase' r Dg =
        T.toLinearMap ∘ₗ
          (Dg.1⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) := by
  obtain ⟨T, hT, hG, -⟩ := StringNet.exists_linearEquiv_eraseVertex k h ho hbaseM hbase hbase'
    r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
    (sq_eq_finsum_scalarDim_sq k Dg.2)
  refine ⟨T, hT, ?_⟩
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg]
  exact hG

/-- The state sum of the addition of a vertex in the string-net spaces of the closed surfaces:
with the isomorphism `T` that the filling in of the vertex induces and the maps `ρ`, `ρ'` from
the state spaces, the state sum `f'` of the addition satisfies `T ∘ ρ ∘ f' = ρ'`. -/
theorem exists_linearEquiv_comp_addVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x)) ∧
      T.toLinearMap ∘ₗ (Dg.1⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r.1) ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
        Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ
            weightedDualGraphMap k M' o' base' r.1 := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨T, hT, -, hH⟩ := StringNet.exists_linearEquiv_eraseVertex k h ho hbaseM hbase hbase'
    r.1 hr Dg.1 (sq_eq_finsum_scalarDim_sq k Dg.2)
  refine ⟨T, hT, LinearMap.ext fun x => ?_⟩
  have hA := LinearMap.congr_fun
    (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbaseM r.1 hr)
    (weightedAddVertex k h ho hbase hbase' r.1 Dg.1 (cylinderStateSum k M' o' ⟨base', hbase'⟩ r x))
  exact (congrArg (fun z => T (Dg.1⁻¹ ^ Nat.card V • z)) hA).trans (LinearMap.congr_fun hH x)

/-- The triangle of Lemma 5.2 of the source for this move, vector by vector and in the string-net
space of the closed surface: the string net of the image of a vector `x` under the state sum of
the erasure is `Dg⁻¹` times the string net of `x` with the puncture at the erased vertex filled
in. The factor is the weight of the erased vertex. The state sums carry the weight `Dg⁻¹` for
every vertex of the boundary, which makes the state sum of the cylinder over a decomposition
idempotent, and then the two maps to string nets differ by one factor `Dg⁻¹` for the vertex by
which the decompositions differ. -/
theorem toClosed_dualGraphMap_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f)
    (x : labelSumSpace k C M o base) :
    toClosed k C M' o' base'
        (weightedDualGraphMap k M' o' base' r.1 (eraseVertexStateSum k h ho hbase hbase' r Dg x)) =
      Dg.1⁻¹ • toClosed k C M' o' base'
        (eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r.1 x)) :=
            by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨T, hT, -⟩ := exists_linearEquiv_comp_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM
  have h1 := LinearMap.congr_fun
    (weightedDualGraphMap_comp_eraseVertexStateSum k h ho hbase hbase' r Dg) x
  have hA := LinearMap.congr_fun
    (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbaseM r.1 hr) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 hA
  rw [h1, map_smul, ← hT, ← hT]
  unfold cylinderStateSum
  rw [hA]

/-- The factor `Dg⁻¹` of the triangle is forced: if, in the string-net space of the closed
surface, the string net of the image of every vector under the state sum of the erasure is a
fixed scalar `c` times the string net of the vector with the erased vertex filled in, and that
string-net space is not zero, then `c = Dg⁻¹`. -/
theorem eq_inv_of_toClosed_dualGraphMap_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f)
    [Nontrivial (closedSpace k C M' o' base')] (c : k)
    (hc : ∀ x : labelSumSpace k C M o base, toClosed k C M' o' base'
        (weightedDualGraphMap k M' o' base' r.1 (eraseVertexStateSum k h ho hbase hbase' r Dg x)) =
      c • toClosed k C M' o' base'
        (eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r.1 x))) :
    c = Dg.1⁻¹ := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  obtain ⟨T, hT, -⟩ := exists_linearEquiv_comp_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM
  obtain ⟨y, hy⟩ := exists_ne (0 : closedSpace k C M' o' base')
  obtain ⟨z, rfl⟩ := T.surjective y
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x, rfl⟩ := (bijective_weightedDualGraphMap k M o base hbaseM r.1
    (ne_zero_of_sq_eq_scalarDim k r.1 hr)).2 a
  have h2 := (hc x).symm.trans
    (toClosed_dualGraphMap_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM x)
  have h3 : toClosed k C M' o' base'
      (eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r.1 x)) ≠ 0
          := by
    rw [← hT]
    exact hy
  by_contra hne
  have h4 : (c - Dg.1⁻¹) • toClosed k C M' o' base'
      (eraseVertexNetOfCompatible k h ho hbase hbase' (weightedDualGraphMap k M o base r.1 x)) = 0
          := by
    rw [sub_smul, h2, sub_self]
  exact h3 ((smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne))

/-- The state sum of the erasure of a vertex is given without any choice: it is the only linear
map that is, on string nets, `Dg⁻¹` times the product of the operators `B_p` of all vertices
of the old decomposition, taken along any list of the vertices without repetitions, followed by
the map that fills in the puncture at the erased vertex. So it does not depend on the dual
bases chosen in the state sums. -/
theorem dualGraphMap_comp_eq_iff_eq_eraseVertexStateSum (hbaseM : ∀ f, M.face (base f) = f)
    (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L)
    (g : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base') :
    weightedDualGraphMap k M' o' base' r.1 ∘ₗ g =
        Dg.1⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ
          (L.map (plaquette k M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1 ↔
      g = eraseVertexStateSum k h ho hbase hbase' r Dg := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hf : weightedDualGraphMap k M' o' base' r.1 ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      Dg.1⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ
        (L.map (plaquette k M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1 :=
    (weightedDualGraphMap_comp_eraseVertexStateSum k h ho hbase hbase' r Dg).trans
      (congrArg (fun z => Dg.1⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ z)
        (weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base
          hbaseM r.1 hr L hL hmem))
  refine ⟨fun hg => LinearMap.ext fun x => ?_, fun hg => hg ▸ hf⟩
  exact (bijective_weightedDualGraphMap k M' o' base' hbase' r.1
    (ne_zero_of_sq_eq_scalarDim k r.1 hr)).1 (LinearMap.congr_fun (hg.trans hf.symm) x)

/-- Lemma 5.2 of the source determines the state sum of the erasure: it is the only linear map
`g` with `A' ∘ g = g` for which the triangle with the string-net space of the closed surface
commutes, the erased vertex filled in and weighted by `Dg⁻¹`. So the operator does not depend
on the decomposition of the cylinder that is used to compute it: any operator with these two
properties is this one. -/
theorem eq_eraseVertexStateSum_iff_triangle (hbaseM : ∀ f, M.face (base f) = f)
    (g : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base') :
    g = eraseVertexStateSum k h ho hbase hbase' r Dg ↔
      cylinderStateSum k M' o' ⟨base', hbase'⟩ r ∘ₗ g = g ∧
        ∀ x, toClosed k C M' o' base' (weightedDualGraphMap k M' o' base' r.1 (g x)) =
          Dg.1⁻¹ • toClosed k C M' o' base'
            (eraseVertexNetOfCompatible k h ho hbase hbase'
              (weightedDualGraphMap k M o base r.1 x)) := by
  constructor
  · rintro rfl
    exact ⟨cylinderStateSum_comp_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM,
      toClosed_dualGraphMap_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM⟩
  · rintro ⟨h1, h2⟩
    refine LinearMap.ext fun x => (bijOn_toClosed_comp_weightedDualGraphMap k M' o' base' hbase'
      ⟨r.1, r.2.1⟩).injOn ⟨g x, LinearMap.congr_fun h1 x⟩
        ⟨eraseVertexStateSum k h ho hbase hbase' r Dg x,
          LinearMap.congr_fun (StringNet.cylinderStateSum_comp_eraseVertexStateSum k h ho hbaseM
            hbase hbase' r Dg) x⟩ ?_
    exact (h2 x).trans (toClosed_dualGraphMap_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM
      x).symm

/-- The state sum of the addition of a vertex is given without any choice: it is the only
linear map `g` that is not changed by the state sum of the cylinder over the new decomposition
and that, followed by the state sum of the erasure of the vertex, is the state sum of the
cylinder over the decomposition where it starts. -/
theorem eq_addVertexStateSum_iff (hbaseM : ∀ f, M.face (base f) = f)
    (g : labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base) :
    g = addVertexStateSum k h ho hbase hbase' r Dg ↔
      cylinderStateSum k M o ⟨base, hbaseM⟩ r ∘ₗ g = g ∧
        eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ g =
          cylinderStateSum k M' o' ⟨base', hbase'⟩ r := by
  constructor
  · rintro rfl
    exact ⟨cylinderStateSum_comp_addVertexStateSum k h ho hbase hbase' r Dg hbaseM,
      eraseVertexStateSum_comp_addVertexStateSum k h ho hbase hbase' r Dg hbaseM⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, ← addVertexStateSum_comp_eraseVertexStateSum k h ho hbase hbase' r Dg hbaseM,
      LinearMap.comp_assoc, h2, addVertexStateSum_comp_cylinderStateSum]

/-- The square roots that the two state sums take exist in every spherical fusion category over
an algebraically closed field of characteristic zero: square roots `r` of the dimensions of the
simple objects that are `1` on the unit object and the same on dual objects, as the source
fixes them, and a square root `Dg` of the sum of the squares of the dimensions. With them,
adding a vertex and erasing it again is the state sum of the cylinder. -/
theorem exists_eraseVertexStateSum_comp_addVertexStateSum (hbaseM : ∀ f, M.face (base f) = f) :
    ∃ (r : DimRoots k C) (Dg : GlobalDimRoot k C),
      r.1 (SimpleClass.unit k C) = 1 ∧
      eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
        cylinderStateSum k M' o' ⟨base', hbase'⟩ r := by
  obtain ⟨r, hr, hunit, hdual⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  obtain ⟨a, ha⟩ := exists_sq_smul_id_eq_finsum_dim k (C := C)
  exact ⟨⟨r, hr, hdual⟩, ⟨a, ha⟩, hunit,
    eraseVertexStateSum_comp_addVertexStateSum k h ho hbase hbase' ⟨r, hr, hdual⟩ ⟨a, ha⟩ hbaseM⟩

/-- The weight of the erased vertex has odd degree: the other square root of the sum of the
squares of the dimensions gives the opposite state sum. -/
theorem eraseVertexStateSum_neg_vertexWeight
    (Dg' : GlobalDimRoot k C) (hDg : Dg'.1 = -Dg.1) :
    eraseVertexStateSum k h ho hbase hbase' r Dg' =
      -eraseVertexStateSum k h ho hbase hbase' r Dg := by
  unfold eraseVertexStateSum
  rw [hDg, weightedEraseVertex_neg, LinearMap.neg_comp, LinearMap.comp_neg]

/-- The weight of the new vertex has odd degree: the other square root of the sum of the
squares of the dimensions gives the opposite state sum. -/
theorem addVertexStateSum_neg_vertexWeight
    (Dg' : GlobalDimRoot k C) (hDg : Dg'.1 = -Dg.1) :
    addVertexStateSum k h ho hbase hbase' r Dg' =
      -addVertexStateSum k h ho hbase hbase' r Dg := by
  unfold addVertexStateSum
  rw [hDg, weightedAddVertex_neg, LinearMap.neg_comp, LinearMap.comp_neg]

/-- The weights of the edges: the opposite square roots of the dimensions multiply the state
sum by `-1` for every edge of the old decomposition and every edge of the new one, the edges of
the boundary of the cells of the move; the cylinder below them has two square roots for every
edge and does not change. -/
theorem eraseVertexStateSum_neg_edgeWeights
    (r' : DimRoots k C) (hr' : r'.1 = -r.1) :
    eraseVertexStateSum k h ho hbase hbase' r' Dg =
      (-1 : k) ^ (Nat.card E + Nat.card E') • eraseVertexStateSum k h ho hbase hbase' r Dg := by
  unfold eraseVertexStateSum cylinderStateSum
  rw [hr', weightedEraseVertex_neg_weights, weightedCylinderSum_neg, weightedCylinderSum_neg,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- The weights of the edges: the opposite square roots of the dimensions multiply the state
sum by `-1` for every edge of the two decompositions. -/
theorem addVertexStateSum_neg_edgeWeights
    (r' : DimRoots k C) (hr' : r'.1 = -r.1) :
    addVertexStateSum k h ho hbase hbase' r' Dg =
      (-1 : k) ^ (Nat.card E + Nat.card E') • addVertexStateSum k h ho hbase hbase' r Dg := by
  unfold addVertexStateSum cylinderStateSum
  rw [hr', weightedAddVertex_neg_weights, weightedCylinderSum_neg, weightedCylinderSum_neg,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- The state sum of the erasure of a vertex does not depend on where the product layer of the
cylinder is put: the cells of the move with the cylinder over the new decomposition on top
give the same operator as the cells on top of the cylinder over the old decomposition. -/
theorem eraseVertexStateSum_eq_cylinderStateSum_comp (hbaseM : ∀ f, M.face (base f) = f) :
    eraseVertexStateSum k h ho hbase hbase' r Dg =
      cylinderStateSum k M' o' ⟨base', hbase'⟩ r ∘ₗ
        weightedEraseVertex k h ho hbase hbase' r.1 Dg.1 := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg]
  exact weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1

/-- The state sum of the addition of a vertex does not depend on the number of product layers
of the cylinder: the cells of the move with only the cylinder over the new decomposition on top
give the same operator as with a cylinder on each side. This is the decomposition of the
erasure turned upside down. -/
theorem addVertexStateSum_eq_cylinderStateSum_comp (hbaseM : ∀ f, M.face (base f) = f) :
    addVertexStateSum k h ho hbase hbase' r Dg =
      cylinderStateSum k M o ⟨base, hbaseM⟩ r ∘ₗ
        weightedAddVertex k h ho hbase hbase' r.1 Dg.1 := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hD := sq_eq_finsum_scalarDim_sq k Dg.2
  have hGA := fun y => LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r.1 hr Dg.1) y
  have hGH := fun y => LinearMap.congr_fun
    (StringNet.weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r.1 hr Dg.1 hD) y
  have hkey := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_addVertex_comp_eraseVertex_comp_weightedCylinderSum k h ho hbaseM
      hbase hbase' r.1 hr Dg.1 hD) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hGA hGH hkey
  refine LinearMap.ext fun x => ?_
  -- `A' = G ∘ A ∘ H` and `A ∘ H ∘ G ∘ A = A`
  have h1 : weightedEraseVertex k h ho hbase hbase' r.1 Dg.1 (weightedCylinderSum k M o base r.1
      (weightedAddVertex k h ho hbase hbase' r.1 Dg.1 x)) =
      weightedCylinderSum k M' o' base' r.1 x := by
    rw [hGA, hGH]
  simp only [addVertexStateSum, cylinderStateSum, LinearMap.comp_apply]
  rw [← h1, hkey]

end StateSum

/-! ### The data of the addition of a vertex -/

section Data

/-- Every orientation and every choice of first sides of the decomposition without the vertex
extends to the decomposition with the vertex: the two halves of the divided edge point the
way of the edge, and every face keeps its first side. So the state sum of the addition of a
vertex is defined on the state space for any orientation and any first sides. -/
theorem exists_orientation_and_base_of_isVertexErasure {D V E F D' V' E' F' : Type t}
    [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (base' : F' → D')
    (hbase' : ∀ f, M'.face (base' f) = f) :
    ∃ (o : Orientation M) (base : F → D), (∀ x, o'.1 x = o.1 (ι x)) ∧
      (∀ f, base (M.face (ι (base' f))) = ι (base' f)) ∧ ∀ f, M.face (base f) = f := by
  classical
  have hflip : ∀ y, y ∉ Set.range ι → M.flip y ∈ Set.range ι := fun y hy => by
    rcases h.mem_of_notMem_range hy with rfl | rfl
    · exact h.exists_eq_flip
    · exact h.exists_eq_flip_rot
  choose q hq using hflip
  let p : D → Bool := fun y =>
    if hy : y ∈ Set.range ι then o'.1 hy.choose else !o'.1 (q y hy)
  have hp : ∀ x, p (ι x) = o'.1 x := fun x => by
    have hy : ι x ∈ Set.range ι := ⟨x, rfl⟩
    simp only [p, dif_pos hy]
    exact congrArg o'.1 (h.injective hy.choose_spec)
  have hp' : ∀ y (hy : y ∉ Set.range ι), p y = !p (M.flip y) := fun y hy => by
    rw [← hq y hy, hp]
    simp only [p, dif_neg hy]
  have horient : ∀ y, p (M.flip y) = !p y := fun y => by
    by_cases hy : y ∈ Set.range ι
    · by_cases hy2 : M.flip y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        have h1 : ι x ≠ M.flip d := fun he => by
          obtain ⟨x', hx'⟩ := hy2
          rw [he, M.flip_flip] at hx'
          exact h.ne_left x' hx'
        have h2 : ι x ≠ M.flip (M.rot d) := fun he => by
          obtain ⟨x', hx'⟩ := hy2
          rw [he, M.flip_flip] at hx'
          exact h.ne_right x' hx'
        rw [← h.flip_apply x h1 h2, hp, hp, o'.2]
      · rw [hp' _ hy2, M.flip_flip]
    · rw [hp' y hy, Bool.not_not]
  refine ⟨⟨p, horient⟩, fun f => ι (base' ((firstSideFace h hbase').symm f)),
    fun x => (hp x).symm, fun f => ?_, fun f => ?_⟩
  · exact congrArg (fun g => ι (base' g)) ((firstSideFace h hbase').symm_apply_apply f)
  · exact (firstSideFace h hbase').apply_symm_apply f

end Data

/-! ### The operators of the cells of the move -/

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The operator of the erasure of a vertex is, on string nets, `Dg⁻¹` times the map that fills
in the puncture at the erased vertex. -/
theorem weightedDualGraphMap_comp_weightedEraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) :
    weightedDualGraphMap k M' o' base' r ∘ₗ weightedEraseVertex k h ho hbase hbase' r Dg =
      Dg⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r :=
  StringNet.weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg

/-- The operator of the addition of a vertex, followed on string nets by the map that fills in
the puncture at the new vertex, is `Dg` times the map to string nets. -/
theorem eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex [IsSpherical C]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r ∘ₗ
        weightedAddVertex k h ho hbase hbase' r Dg =
      Dg • weightedDualGraphMap k M' o' base' r :=
  StringNet.eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex k h ho
      hbase hbase' r hr
    Dg hD
/-- Adding a vertex on an edge and erasing it again is the identity of the state space: the
operator of the cells of the erasure is a left inverse of the operator of the cells of the
addition. -/
theorem weightedEraseVertex_comp_weightedAddVertex [IsSpherical C] [CharZero k]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg =
      LinearMap.id :=
  StringNet.weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD

/-- The weight of the erased vertex: the operator of the cells of the erasure is homogeneous of
degree `-1` in the weight `Dg` of the vertex. -/
theorem weightedEraseVertex_mul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedEraseVertex k h ho hbase hbase' r (c * Dg) =
      c⁻¹ • weightedEraseVertex k h ho hbase hbase' r Dg :=
  StringNet.weightedEraseVertex_mul k h ho hbase hbase' r c Dg

/-- The weight of the new vertex: the operator of the cells of the addition of a vertex is
homogeneous of degree `-1` in the weight `Dg` of the vertex. -/
theorem weightedAddVertex_mul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedAddVertex k h ho hbase hbase' r (c * Dg) =
      c⁻¹ • weightedAddVertex k h ho hbase hbase' r Dg :=
  StringNet.weightedAddVertex_mul k h ho hbase hbase' r c Dg

/-- The weights of the edges: the operator of the cells of the erasure of a vertex is
homogeneous in the weights `r` of the labels, of degree the number of edges of the old
decomposition plus the number of edges of the new one. -/
theorem weightedEraseVertex_smul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedEraseVertex k h ho hbase hbase' (c • r) Dg =
      c ^ (Nat.card E + Nat.card E') • weightedEraseVertex k h ho hbase hbase' r Dg :=
  StringNet.weightedEraseVertex_smul k h ho hbase hbase' r c Dg

/-- The weights of the edges: the operator of the cells of the addition of a vertex is
homogeneous in the weights `r` of the labels, of degree the number of edges of the old
decomposition plus the number of edges of the new one. -/
theorem weightedAddVertex_smul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedAddVertex k h ho hbase hbase' (c • r) Dg =
      c ^ (Nat.card E + Nat.card E') • weightedAddVertex k h ho hbase hbase' r Dg :=
  StringNet.weightedAddVertex_smul k h ho hbase hbase' r c Dg

/-- The operator of the cells of the erasure of a vertex is not zero, in any pivotal fusion
category, when the weights are not zero. -/
theorem weightedEraseVertex_ne_zero (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (Dg : k) (hD : Dg ≠ 0) : weightedEraseVertex k h ho hbase hbase' r Dg ≠ 0 :=
  StringNet.weightedEraseVertex_ne_zero k h ho hbase hbase' r hr Dg hD

/-- The operator of the cells of the addition of a vertex is not zero, in any pivotal fusion
category, when the weights are not zero. -/
theorem weightedAddVertex_ne_zero (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (Dg : k) (hD : Dg ≠ 0) : weightedAddVertex k h ho hbase hbase' r Dg ≠ 0 :=
  StringNet.weightedAddVertex_ne_zero k h ho hbase hbase' r hr Dg hD

end General

/-! ### Graded vector spaces and the sphere with two vertices and two edges -/

section Bigon

open CombinatorialMapB TensorCat.VecG VertexNetSanity

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For graded vector spaces of a finite group `G`, the state space of the sphere with two
vertices joined by two edges has dimension `|G|`: the flat labellings are the pairs
`(g, g⁻¹)`. -/
theorem finrank_stateSpace_bigonSphere_vecG :
    Module.finrank k (labelSumSpace k (VecG k ω) bigonSphere bigonOrientation ![0, 1]) =
      Nat.card G := by
  rw [StateSpaceSanity.finrank_stateSpace_vecG ω bigonSphere bigonOrientation ![0, 1] (by decide)]
  have h : ∀ c : Fin 2 → G, (∀ f : Fin 2,
      ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) f)).map fun d =>
        if bigonOrientation.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = 1) ↔ c 1 = (c 0)⁻¹ := by
    intro c
    have h0 : ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) 0)).map fun d =>
        if bigonOrientation.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = c 0 * (c 1 * 1) := by
      rw [walk_bigonSphere]
      rfl
    have h1 : ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) 1)).map fun d =>
        if bigonOrientation.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = (c 1)⁻¹ * ((c 0)⁻¹ * 1) := by
      rw [walk_bigonSphere]
      rfl
    rw [Fin.forall_fin_two, h0, h1, mul_one, mul_one]
    constructor
    · exact fun h => (eq_inv_of_mul_eq_one_right h.1)
    · rintro h
      rw [h]
      simp
  simp only [h]
  exact Nat.card_congr ⟨fun c => c.1 0, fun g => ⟨![g, g⁻¹], rfl⟩,
    fun c => Subtype.ext (funext fun i => by
      fin_cases i
      · rfl
      · exact c.2.symm), fun g => rfl⟩

/-- For graded vector spaces of a finite group, the state space of the sphere with one vertex
and a loop is a line: only the trivial label is flat. -/
theorem finrank_stateSpace_loopSphere_vecG :
    Module.finrank k (labelSumSpace k (VecG k ω) loopSphere loopOrientation ![0, 1]) = 1 := by
  rw [StateSpaceSanity.finrank_stateSpace_vecG ω loopSphere loopOrientation ![0, 1] (by decide)]
  have h : ∀ c : Fin 1 → G, (∀ f : Fin 2,
      ((walk loopSphere ((![0, 1] : Fin 2 → Fin 2) f)).map fun d =>
        if loopOrientation.1 d = true then c (loopSphere.edge d)
        else (c (loopSphere.edge d))⁻¹).prod = 1) ↔ c 0 = 1 := by
    intro c
    have h0 : ((walk loopSphere ((![0, 1] : Fin 2 → Fin 2) 0)).map fun d =>
        if loopOrientation.1 d = true then c (loopSphere.edge d)
        else (c (loopSphere.edge d))⁻¹).prod = c 0 * 1 := by
      rw [_root_.StringNet.walk_loopSphere]
      rfl
    have h1 : ((walk loopSphere ((![0, 1] : Fin 2 → Fin 2) 1)).map fun d =>
        if loopOrientation.1 d = true then c (loopSphere.edge d)
        else (c (loopSphere.edge d))⁻¹).prod = (c 0)⁻¹ * 1 := by
      rw [_root_.StringNet.walk_loopSphere]
      rfl
    rw [Fin.forall_fin_two, h0, h1, mul_one, mul_one, inv_eq_one, and_self]
  simp only [h]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (funext fun i => ?_)⟩, ⟨⟨fun _ => 1, rfl⟩⟩⟩
  rw [Subsingleton.elim i 0, a.2, b.2]

variable [IsAlgClosed k] [CharZero k]

omit [Finite G] in
/-- On the sphere with one vertex and a loop the state sum of the cylinder is the identity, for
the orientation and the first sides used in these tests. -/
theorem weightedCylinderSum_loopSphere {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k (C := C) loopSphere loopOrientation ![0, 1] r = LinearMap.id := by
  have ho : loopOrientation = loopSphereOrientation :=
    Subtype.ext (funext (by decide))
  have hb : (![0, 1] : Fin 2 → Fin 2) = id := funext (by decide)
  rw [ho, hb]
  exact StringNet.weightedCylinderSum_loopSphere k r hr

/-- The state sum of the cylinder from the sphere with one vertex and a loop to the sphere
with two vertices and two edges is injective: followed by the state sum of the cylinder back
it is the state sum of the cylinder over the loop, which is the identity. -/
theorem addVertexStateSum_loopSphere_injective
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    Function.Injective (addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
      (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
      (by decide) (by decide) (by decide) r Dg) := by
  have h1 := eraseVertexStateSum_comp_addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
    (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
    (by decide) (by decide) (by decide) r Dg (by decide)
  have h2 : cylinderStateSum k (C := VecG k ω) loopSphere loopOrientation
        ⟨![0, 1], by decide⟩ r =
      LinearMap.id :=
    weightedCylinderSum_loopSphere r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  rw [h2] at h1
  exact Function.LeftInverse.injective (g := eraseVertexStateSum k
    bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation) (o' := loopOrientation)
    (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide) (by decide) r Dg)
    fun x => LinearMap.congr_fun h1 x

/-- The state sum of the cylinder from the sphere with two vertices and two edges to the sphere
with one vertex and a loop is surjective: after the state sum of the cylinder the other way it
is the state sum of the cylinder over the loop, which is the identity. -/
theorem eraseVertexStateSum_bigonSphere_surjective
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    Function.Surjective (eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere
      (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
      (by decide) (by decide) (by decide) r Dg) := by
  have h1 := eraseVertexStateSum_comp_addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
    (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
    (by decide) (by decide) (by decide) r Dg (by decide)
  have h2 : cylinderStateSum k (C := VecG k ω) loopSphere loopOrientation
        ⟨![0, 1], by decide⟩ r =
      LinearMap.id :=
    weightedCylinderSum_loopSphere r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  rw [h2] at h1
  exact Function.RightInverse.surjective (g := addVertexStateSum k
    bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation) (o' := loopOrientation)
    (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide) (by decide) r Dg)
    fun x => LinearMap.congr_fun h1 x

/-- The state sum of the cylinder to a decomposition with one more vertex is not surjective in
general: for graded vector spaces of a nontrivial finite group it maps a line to the state
space of the sphere with two vertices and two edges, of dimension `|G|`. Its image is the
range of the state sum of the cylinder over that sphere. -/
theorem not_surjective_addVertexStateSum_loopSphere [Nontrivial G]
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    ¬ Function.Surjective (addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
      (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
      (by decide) (by decide) (by decide) r Dg) := by
  intro hsurj
  have hfin : Module.Finite k (labelSumSpace k (VecG k ω) loopSphere loopOrientation ![0, 1]) :=
    Module.finite_of_finrank_pos (by rw [finrank_stateSpace_loopSphere_vecG]; exact one_pos)
  have h1 := LinearMap.finrank_range_le (addVertexStateSum k
    bigonSphere_isVertexErasure_loopSphere (C := VecG k ω)
    (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
    (by decide) (by decide) (by decide) r Dg)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_stateSpace_bigonSphere_vecG,
    finrank_stateSpace_loopSphere_vecG] at h1
  exact absurd h1 (not_le.2 Finite.one_lt_card)

/-- The state sum of the cylinder to the decomposition with a vertex erased is not injective in
general: for graded vector spaces of a nontrivial finite group it maps the state space of the
sphere with two vertices and two edges, of dimension `|G|`, to a line. It is an isomorphism
only between the ranges of the state sums of the cylinders over the two decompositions. -/
theorem not_injective_eraseVertexStateSum_bigonSphere [Nontrivial G]
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    ¬ Function.Injective (eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere
      (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
      (by decide) (by decide) (by decide) r Dg) := by
  intro hinj
  have hfin : Module.Finite k (labelSumSpace k (VecG k ω) loopSphere loopOrientation ![0, 1]) :=
    Module.finite_of_finrank_pos (by rw [finrank_stateSpace_loopSphere_vecG]; exact one_pos)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_stateSpace_bigonSphere_vecG, finrank_stateSpace_loopSphere_vecG] at h1
  exact absurd h1 (not_le.2 Finite.one_lt_card)

/-- Flat connections on the sphere up to gauge (Example 4.5 of Balsam and Kirillov): for graded
vector spaces of a finite group `G` the sphere with two vertices and two edges has `|G|` flat
labellings and one gauge class. The state sum of the addition of a vertex maps the line of the
sphere with one vertex and a loop onto the range of the cylinder over the larger decomposition,
which is a line. -/
theorem range_addVertexStateSum_loopSphere
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    LinearMap.range (addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
        (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
        (by decide) (by decide) (by decide) r Dg) =
      LinearMap.range (cylinderStateSum k (C := VecG k ω) bigonSphere bigonOrientation
        ⟨![0, 1], by decide⟩ r) ∧
    Module.finrank k (LinearMap.range (cylinderStateSum k (C := VecG k ω) bigonSphere
        bigonOrientation
        ⟨![0, 1], by decide⟩ r)) = 1 := by
  have h1 := addVertexStateSum_comp_eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere
    (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
    (by decide) (by decide) (by decide) r Dg (by decide)
  have h2 := cylinderStateSum_comp_addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
    (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
    (by decide) (by decide) (by decide) r Dg (by decide)
  have hr : LinearMap.range (addVertexStateSum k bigonSphere_isVertexErasure_loopSphere
        (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
        (by decide) (by decide) (by decide) r Dg) =
      LinearMap.range (cylinderStateSum k (C := VecG k ω) bigonSphere bigonOrientation
        ⟨![0, 1], by decide⟩ r) := by
    refine le_antisymm ?_ ?_
    · rw [← h2]
      exact LinearMap.range_comp_le_range _ _
    · rw [← h1]
      exact LinearMap.range_comp_le_range _ _
  refine ⟨hr, ?_⟩
  rw [← hr, LinearMap.finrank_range_of_inj (addVertexStateSum_loopSphere_injective ω r Dg),
    finrank_stateSpace_loopSphere_vecG]

omit [IsAlgClosed k] [CharZero k] in
/-- For graded vector spaces of a finite group, the square of a root `Dg` of the sum of the
squares of the dimensions of the simple objects is the order of the group. -/
theorem sq_globalDimRoot_vecG (Dg : GlobalDimRoot k (VecG k ω)) :
    Dg.1 ^ 2 = (Nat.card G : k) := by
  have := Fintype.ofFinite G
  have : Fintype (SimpleClass (VecG k ω)) := Fintype.ofEquiv G (simpleClassEquiv k ω)
  rw [sq_eq_finsum_scalarDim_sq k Dg.2, finsum_eq_sum_of_fintype]
  simp only [scalarDim_simpleClass_out, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [Fintype.card_congr (simpleClassEquiv k ω).symm, Nat.card_eq_fintype_card]

/-- The triangle of Lemma 5.2 without the factor `Dg⁻¹` does not commute: for graded vector
spaces of a nontrivial finite group and the erasure of a vertex of the sphere with two vertices
and two edges, the string net of the image of a vector under the state sum is not, for every
vector, the string net of the vector with the erased vertex filled in. Here `Dg ^ 2` is the
order of the group and the string-net space of the sphere is not zero. -/
theorem not_forall_toClosed_dualGraphMap_eraseVertexStateSum_bigonSphere [Nontrivial G]
    (r : DimRoots k (VecG k ω)) (Dg : GlobalDimRoot k (VecG k ω)) :
    ¬ ∀ x, toClosed k (VecG k ω) loopSphere loopOrientation ![0, 1]
        (weightedDualGraphMap k loopSphere loopOrientation ![0, 1] r.1
          (eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere
            (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
            (by decide) (by decide) (by decide) r Dg x)) =
      toClosed k (VecG k ω) loopSphere loopOrientation ![0, 1]
        (eraseVertexNetOfCompatible k bigonSphere_isVertexErasure_loopSphere
          (o := bigonOrientation) (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1])
          (by decide) (by decide) (by decide)
          (weightedDualGraphMap k bigonSphere bigonOrientation ![0, 1] r.1 x)) := by
  intro H
  have hnt : Nontrivial (closedSpace k (VecG k ω) loopSphere loopOrientation ![0, 1]) :=
    nontrivial_closedSpace_loopSphere k loopOrientation (by decide) _ (by decide)
  have h1 := eq_inv_of_toClosed_dualGraphMap_eraseVertexStateSum k
    bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation) (o' := loopOrientation)
    (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide) (by decide) r Dg (by decide) 1
    fun x => (H x).trans (one_smul k _).symm
  have h2 : Dg.1 ^ 2 = 1 := by
    rw [← inv_inv Dg.1, ← h1, inv_one, one_pow]
  rw [sq_globalDimRoot_vecG] at h2
  have h3 : Nat.card G = 1 := Nat.cast_injective (R := k) (h2.trans Nat.cast_one.symm)
  exact absurd h3 (ne_of_gt Finite.one_lt_card)

end Bigon

end VertexMoveSanity

end StringNet

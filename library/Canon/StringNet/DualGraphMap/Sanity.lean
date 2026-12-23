import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.PointedSkelRoots
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.StateRebase
import Canon.Lemmas.StringNet.StateReorient
import Canon.Lemmas.StringNet.Transition
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.VecGFlat
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.StringNet.WeightedDualGraphMap
import Canon.Lemmas.StringNet.Weights
import Canon.StringNet.Loop
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the map from the state space to string nets

Tests of `StringNet.puncturedDualGraphMap`, the first map of the factorisation (5.2) from the
state space of a cell decomposition to the string-net space of the surface without the
vertices, and of `StringNet.dualGraphMap`, the map (5.1) to the string-net space of the closed
surface, for a spherical fusion category and a choice `r` of square roots of the dimensions of
the simple objects that agree on dual objects.

* The formula on the tensor products of vertex colours, for the chosen representatives of the
  simple objects and for any isomorphic objects.
* Every edge contributes its square root once: when all square roots change their signs, the
  maps are multiplied by `-1` for every edge.
* Square roots as in the source, `1` for the unit object and the same for dual objects, exist
  and are not zero; another choice changes the map by signs on the summands of the state space.
* The directions of the edges and the first sides of the faces are harmless: the map commutes
  with the changes of the orientation and of the first sides.
* The first map is bijective (Lemma 5.3) and carries the state sum of the cylinder to the
  product of the operators of the vertices (Lemma 5.4). The map (5.1) reads the same graph in
  the closed surface, is onto, is a bijection from the range of that state sum (Theorem 5.1),
  and for two cell decompositions forms commutative triangles with the state sums of the
  cylinders between them (Lemma 5.2), here for one decomposition, for the erasure of an edge
  and for any sequence of moves.
* Values: on the torus glued from a square, the example of the source, the image of the first
  map for the graded vector spaces of a finite group has the dimension of the commuting pairs,
  `4` for two elements over the complex numbers; for the graded vector spaces of a nontrivial
  finite group and the sphere with two vertices joined by two edges the map (5.1) is not
  injective. In the skeletal pointed category
  of a group, where every morphism is a scalar, the weight of the image under the map with any
  weights of the labels is computed on the theta graph on the sphere.
-/

namespace StringNet

namespace DualGraphMapSanity

universe w v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous
open scoped TensorProduct DirectSum

section Spherical

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

/-- The tensor product of the vertex colours `ψ f`, in the summand of the labelling `l`, goes to
the class of the dual graph coloured by the representatives of `l` and by `ψ`, times the
product of the square roots `r (l e)` over the edges. -/
theorem puncturedDualGraphMap_labelIncl_labelTprod (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l e).out) f) :
    puncturedDualGraphMap k M o base r (labelIncl k C M o base.1 l (labelTprod k M o base.1 l ψ)) =
      (∏ᶠ e, r.1 (l e)) • mk k M o base.1 (fun e => (l e).out) ψ :=
  weightedDualGraphMap_labelIncl_labelTprod r.1 l ψ

/-- The choice of the representatives of the classes of simple objects is harmless: the class
of the dual graph with any objects `X e` isomorphic to the representatives of the labels `l e`
on its strands, times the product of the square roots `r (l e)`, is the image of the tensor
product of its vertex colours, carried to the representatives by the isomorphisms. -/
theorem puncturedDualGraphMap_labelIncl_labelTprod_of_iso
    (l : E → SimpleClass C) (X : E → C) (g : ∀ e, X e ≅ (l e).out)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    puncturedDualGraphMap k M o base r
        (labelIncl k C M o base.1 l (labelTprod k M o base.1 l fun f =>
        ψ f ≫ listMap (fun d => signedHom (o.1 d) (g (M.edge d))) (walk M (base.1 f)))) =
      (∏ᶠ e, r.1 (l e)) • mk k M o base.1 X ψ :=
  weightedDualGraphMap_labelIncl_labelTprod_of_iso r.1 l X g ψ

/-- Every edge contributes its square root once: the negatives of the square roots are square
roots again, equal on dual classes, and with them the map is multiplied by `-1` for every edge
of the decomposition. -/
theorem puncturedDualGraphMap_neg :
    puncturedDualGraphMap k M o base
        ⟨fun i => -r.1 i, fun i => by rw [neg_sq]; exact r.2.1 i,
          fun i => congrArg Neg.neg (r.2.2 i)⟩ =
      (-1 : k) ^ Nat.card E • puncturedDualGraphMap k M o base r := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  refine stateSpace_hom_ext fun l ψ => ?_
  rw [LinearMap.smul_apply, puncturedDualGraphMap_labelIncl_labelTprod,
    puncturedDualGraphMap_labelIncl_labelTprod, smul_smul]
  congr 1
  have h := finprod_const_mul_eq_pow_card_mul (-1 : k) fun e => r.1 (l e)
  simp only [neg_one_mul] at h
  exact h

/-- The factor on the summand of a labelling `l` is a square root of the product of the
dimensions of the labels, the number `d_l` of the source. -/
theorem puncturedDualGraphMap_labelIncl_labelTprod_sq (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l e).out) f) :
    ∃ c : k, c ^ 2 = ∏ᶠ e, PivotalCategoryB.scalarDim k (l e).out ∧
      puncturedDualGraphMap k M o base r
          (labelIncl k C M o base.1 l (labelTprod k M o base.1 l ψ)) =
        c • mk k M o base.1 (fun e => (l e).out) ψ := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  refine ⟨∏ᶠ e, r.1 (l e), ?_, puncturedDualGraphMap_labelIncl_labelTprod r l ψ⟩
  rw [finprod_pow (Set.toFinite _)]
  exact finprod_congr fun e => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 (l e))

omit [CharZero k] in
/-- A spherical fusion category over an algebraically closed field has the square roots that
the source fixes: `1` for the unit object and the same for a simple object and its dual. They
are square roots of the kind that the map takes. -/
theorem exists_roots_unit_eq_one :
    ∃ r : {r : SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        ∀ i, r (SimpleClass.dual k i) = r i}, r.1 (SimpleClass.unit k C) = 1 := by
  obtain ⟨r, hr, h1, hdual⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  exact ⟨⟨r, hr, hdual⟩, h1⟩

omit [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- A square root of the dimension of a simple object of a fusion category is not zero: the
weights `0`, with which the map to the string-net space would vanish, are no choice of square
roots. -/
theorem sqrt_dim_ne_zero (i : SimpleClass C) : r.1 i ≠ 0 :=
  ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)

/-- The choice of the square roots is harmless: for two choices `r` and `r'`, the maps differ
by an automorphism of the state space that multiplies the summand of every labelling by a
sign. -/
theorem exists_puncturedDualGraphMap_eq_comp
    (r' : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ T : stateSpace k C M o base ≃ₗ[k] stateSpace k C M o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C M o base.1 l),
        T (labelIncl k C M o base.1 l x) = labelIncl k C M o base.1 l x ∨
          T (labelIncl k C M o base.1 l x) = -labelIncl k C M o base.1 l x) ∧
      puncturedDualGraphMap k M o base r' = puncturedDualGraphMap k M o base r ∘ₗ T :=
  exists_weightedDualGraphMap_eq_comp_of_sq_eq r.1 r'.1 (sqrt_dim_ne_zero r) fun a =>
    (sq_eq_scalarDim_of_smul_id_eq_dim k (r'.2.1 a)).trans
      (sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 a)).symm

/-- The directions of the edges are harmless, as the source says of the number `√d_l`: for two
orientations, which label an edge on which they differ by dual classes, the maps agree under
the identifications of the state spaces and of the string-net spaces. -/
theorem puncturedDualGraphMap_comp_stateReorient (o' : Orientation M) :
    puncturedDualGraphMap k M o' base r ∘ₗ (stateReorient k M o o' base.1).toLinearMap =
      (reorient k M o o' base.1).toLinearMap ∘ₗ puncturedDualGraphMap k M o base r :=
  weightedDualGraphMap_comp_stateReorient k M o o' base.1 r.1 r.2.2

/-- The first sides of the faces are harmless: for two choices the maps agree under the
identifications of the state spaces and of the string-net spaces that turn the colours of the
vertices. -/
theorem puncturedDualGraphMap_comp_stateRebase
    (base' : {b : F → D // ∀ f, M.face (b f) = f}) :
    puncturedDualGraphMap k M o base' r ∘ₗ
        (stateRebase k o fun f => (base.2 f).trans (base'.2 f).symm).toLinearMap =
      (rebase k o fun f => (base.2 f).trans (base'.2 f).symm).toLinearMap ∘ₗ
        puncturedDualGraphMap k M o base r :=
  weightedDualGraphMap_comp_stateRebase k o (fun f => (base.2 f).trans (base'.2 f).symm) r.1

/-- Lemma 5.3: the map from the state space to the string-net space of the surface without
the vertices is bijective. -/
theorem puncturedDualGraphMap_bijective :
    Function.Bijective (puncturedDualGraphMap k M o base r) :=
  bijective_weightedDualGraphMap k M o base.1 base.2 r.1 (sqrt_dim_ne_zero r)

/-- Lemma 5.4: the map carries the state sum `A` of the cylinder over the cell decomposition
to the product of the operators `B_p` of all vertices, taken along any list of the vertices
without repetitions. -/
theorem puncturedDualGraphMap_comp_cylinderStateSum
    (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    puncturedDualGraphMap k M o base r ∘ₗ cylinderStateSum k M o base r =
      (L.map (plaquette k (C := C) M o base.1)).prod ∘ₗ puncturedDualGraphMap k M o base r :=
  weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base.1 base.2 r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) L hL hmem

/-- Formula (5.1): the tensor product of the vertex colours `ψ f`, in the summand of the
labelling `l`, goes to the class in the closed surface of the coloured dual graph, times the
product of the square roots `r (l e)`. -/
theorem dualGraphMap_labelIncl_labelTprod (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l e).out) f) :
    dualGraphMap k M o base r (labelIncl k C M o base.1 l (labelTprod k M o base.1 l ψ)) =
      (∏ᶠ e, r.1 (l e)) • toClosed k C M o base.1 (mk k M o base.1 (fun e => (l e).out) ψ) :=
  (congrArg (toClosed k C M o base.1) (weightedDualGraphMap_labelIncl_labelTprod r.1 l ψ)).trans
    (map_smul _ _ _)

/-- In the closed surface too every edge contributes its square root once: with the negatives
of the square roots the map (5.1) is multiplied by `-1` for every edge. -/
theorem dualGraphMap_neg :
    dualGraphMap k M o base
        ⟨fun i => -r.1 i, fun i => by rw [neg_sq]; exact r.2.1 i,
          fun i => congrArg Neg.neg (r.2.2 i)⟩ =
      (-1 : k) ^ Nat.card E • dualGraphMap k M o base r := by
  rw [dualGraphMap, puncturedDualGraphMap_neg, LinearMap.comp_smul]
  rfl

/-- The map (5.1) is onto the string-net space of the closed surface: the first arrow of (5.2)
is onto by Lemma 5.3, the second by Lemma 3.7. -/
theorem dualGraphMap_surjective :
    Function.Surjective (dualGraphMap k M o base r) :=
  (Submodule.mkQ_surjective _).comp (puncturedDualGraphMap_bijective (base := base) r).2

/-- Theorem 5.1: the map (5.1) restricts to a bijection from the Turaev–Viro space of the cell
decomposition, the range of the state sum of the cylinder, to the string-net space of the
closed surface. -/
theorem bijOn_dualGraphMap :
    Set.BijOn (dualGraphMap k M o base r)
      (LinearMap.range (cylinderStateSum k M o base r)) Set.univ :=
  bijOn_toClosed_comp_weightedDualGraphMap k M o base.1 base.2 ⟨r.1, r.2.1⟩

/-- Lemma 5.2 for the cylinder over one cell decomposition: the map (5.1) does not change
when the state sum of the cylinder is applied first. -/
theorem dualGraphMap_comp_cylinderStateSum :
    dualGraphMap k M o base r ∘ₗ
        cylinderStateSum k M o base r =
      dualGraphMap k M o base r :=
  toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base.1 base.2 r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

/-- Lemma 5.2 for the move that erases an edge between two different faces, and for its
inverse: the string-net spaces of the closed surface for the two cell decompositions are
identified by the isomorphism `T` that reads a graph dual to the old decomposition as a graph
dual to the new one, and with this identification the maps (5.1) of the two decompositions
form commutative triangles with the state sums of the cylinders between them. (For the move
that erases a vertex the two maps carry the weight of the vertices.) -/
theorem exists_linearEquiv_dualGraphMap_comp_eraseEdgeStateSum
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : F' → D'} {ι : D' → D} {d : D}
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base.1 x) =
        toClosed k C M' o' base' (eraseEdgeNet k C h ho hd hd' hbase hbase' x)) ∧
      (dualGraphMap k M' o' ⟨base', hbase'⟩ r) ∘ₗ
          eraseEdgeStateSum k h ho hd hd' hbase hbase' r =
        T.toLinearMap ∘ₗ (dualGraphMap k M o base r) ∧
      T.toLinearMap ∘ₗ (dualGraphMap k M o base r) ∘ₗ
          addEdgeStateSum k h ho hd hd' hbase hbase' r =
        dualGraphMap k M' o' ⟨base', hbase'⟩ r := by
  obtain ⟨T, hT, h1, h2⟩ := exists_linearEquiv_eraseEdge k h ho base.2 hd hd' hbase hbase' r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) 1
  simp only [inv_one, one_pow, one_smul] at h1 h2
  exact ⟨T, hT, h1, h2⟩

/-- Lemma 5.2 for any sequence of moves between two cell decompositions: with `Dg` a square
root of the sum of the squares of the dimensions, the maps (5.1), divided by `Dg` once for every
vertex, form a commutative triangle with the state sum `f` of the cylinder between the
decompositions, under the identification `T` of the string-net spaces of the closed surface
that the moves give. -/
theorem exists_linearEquiv_dualGraphMap_comp_of_isTransition
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1,
      (∀ a b, R a b → T (toClosed k C M o base.1 a) = toClosed k C M' o' base'.1 b) ∧
      (Dg.1⁻¹ ^ Nat.card V' • dualGraphMap k M' o' base' r) ∘ₗ f =
        T.toLinearMap ∘ₗ (Dg.1⁻¹ ^ Nat.card V • dualGraphMap k M o base r) :=
  h.exists_linearEquiv k r Dg M o base

end Spherical

section Graded

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The map (5.1) to the string-net space of the closed surface is not injective: for the
graded vector spaces of a nontrivial finite group and the sphere with two vertices joined by
two edges, the map to the surface without the vertices is bijective and the map (5.1) is not
injective, as the state sum of the cylinder, which it absorbs, is not the identity. The state
space is the string-net space of the surface without the vertices, not that of the closed
surface. -/
theorem not_injective_dualGraphMap_bigonSphere
    (o : Orientation bigonSphere) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (hbase : ∀ f, bigonSphere.face (![0, 1] f) = f)
    (r : {r : SimpleClass (VecG k ω) → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out) ∧
        ∀ i, r (SimpleClass.dual k i) = r i}) :
    ¬ Function.Injective (dualGraphMap k bigonSphere o ⟨![0, 1], hbase⟩ r) := fun h =>
  weightedCylinderSum_bigonSphere_vecG_ne_id ω o ho0 ho3 r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i))
    (LinearMap.ext fun x => h (LinearMap.congr_fun
      (dualGraphMap_comp_cylinderStateSum (base := ⟨![0, 1], hbase⟩) r) x))

/-- The example of a cell decomposition in the source, the torus glued from a square, with the
square roots `1` of the dimensions: the image of the map to the surface without the vertex has
a basis indexed by the commuting pairs of elements of `G`, one for each edge, and the map (5.1)
is onto. -/
theorem finrank_range_puncturedDualGraphMap_oneSquareTorus :
    Module.finrank k (LinearMap.range (puncturedDualGraphMap k oneSquareTorus
        oneSquareTorusOrientation ⟨fun _ => 0, by decide⟩
        ⟨fun _ : SimpleClass (VecG k ω) => 1, sq_smul_id_eq_dim_out ω (one_pow 2),
          fun _ => rfl⟩)) =
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ∧
    Function.Surjective (dualGraphMap k oneSquareTorus oneSquareTorusOrientation
      ⟨fun _ => 0, by decide⟩
      ⟨fun _ : SimpleClass (VecG k ω) => 1, sq_smul_id_eq_dim_out ω (one_pow 2),
        fun _ => rfl⟩) := by
  refine ⟨?_, dualGraphMap_surjective _⟩
  rw [LinearMap.finrank_range_of_inj (puncturedDualGraphMap_bijective _).1]
  refine (StringNet.finrank_stateSpace_vecG ω oneSquareTorus oneSquareTorusOrientation
    fun _ => 0).trans ?_
  have h : ∀ c : Fin 2 → G, ((walk oneSquareTorus 0).map fun d =>
      if oneSquareTorusOrientation.1 d = true then c (oneSquareTorus.edge d)
      else (c (oneSquareTorus.edge d))⁻¹).prod =
        c 0 * (c 1 * ((c 0)⁻¹ * ((c 1)⁻¹ * 1))) := by
    intro c
    rw [walk_oneSquareTorus]
    rfl
  refine Nat.card_congr (Equiv.subtypeEquiv (finTwoArrowEquiv G) fun c => ?_)
  simp only [h, forall_const]
  rw [mul_one, ← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  exact Iff.rfl

/-- The torus glued from a square over the complex numbers for the group with two elements: the
map to the surface without the vertex has an image of dimension `4`, and the map (5.1) is
onto. -/
theorem finrank_range_puncturedDualGraphMap_oneSquareTorus_complex
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    Module.finrank ℂ (LinearMap.range (puncturedDualGraphMap ℂ oneSquareTorus
        oneSquareTorusOrientation ⟨fun _ => 0, by decide⟩
        ⟨fun _ : SimpleClass (VecG ℂ ω) => 1, sq_smul_id_eq_dim_out ω (one_pow 2),
          fun _ => rfl⟩)) = 4 ∧
    Function.Surjective (dualGraphMap ℂ oneSquareTorus oneSquareTorusOrientation
      ⟨fun _ => 0, by decide⟩
      ⟨fun _ : SimpleClass (VecG ℂ ω) => 1, sq_smul_id_eq_dim_out ω (one_pow 2),
        fun _ => rfl⟩) := by
  refine (finrank_range_puncturedDualGraphMap_oneSquareTorus ω).imp_left fun h => h.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end Graded

section Pointed

open TensorCat.PointedSkel

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The theta graph on the sphere has three edges and three faces: in the skeletal pointed
category of a group the weight of the image of a tensor product of vertex colours under the map
with the weights `r` is the product of the three numbers `r (l e)`, each edge counted once, and
of the three scalars. -/
theorem pointedWeight_weightedDualGraphMap_thetaSphere
    (r : SimpleClass (PointedSkel k A) → k) (l : Fin 3 → SimpleClass (PointedSkel k A))
    (ψ : ∀ f : Fin 3, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord thetaSphere thetaSphereOrientation ![0, 1, 2] (fun e => (l e).out) f) :
    pointedWeight (M := thetaSphere) (base := ![0, 1, 2]) (by decide)
        (weightedDualGraphMap k thetaSphere thetaSphereOrientation ![0, 1, 2] r
          (labelIncl k (PointedSkel k A) thetaSphere thetaSphereOrientation ![0, 1, 2] l
            (labelTprod k thetaSphere thetaSphereOrientation ![0, 1, 2] l ψ))) =
      r (l 0) * r (l 1) * r (l 2) * ((ψ 0).1 * (ψ 1).1 * (ψ 2).1) := by
  rw [pointedWeight_weightedDualGraphMap, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, Fin.prod_univ_three, Fin.prod_univ_three]

end Pointed

end DualGraphMapSanity

end StringNet

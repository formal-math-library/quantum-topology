/-
The map from the presented group of a simplicial complex to the fundamental group.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Links3.SimplicialComplex.StarConvex
import Canon.Published2.SimplicialPath
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The loops along the edges of a simplicial complex

An edge of a simplicial complex in a real vector space is a path in its polyhedron.  With paths from
the base point to the vertices it becomes a loop, and this makes the group that the edges and
triangles of the complex present map to the fundamental group.

## Main definition

* `Published3.SimplicialComplex.toFundamentalGroup`: the homomorphism.
-/

noncomputable section

namespace Published3.SimplicialComplex

open FundamentalGroup Geometry Path Published2.SimplicialPath Set
open scoped Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s : Finset E}
  {u v w : E}

/-- The vertices of a simplex are vertices of the complex. -/
theorem mem_vertices_of_mem (hs : s ∈ K.faces) (hv : v ∈ s) : v ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- The segment between two vertices of a simplex lies in the polyhedron. -/
theorem segment_subset_of_mem (h : ∃ s ∈ K.faces, v ∈ s ∧ w ∈ s) : [v -[ℝ] w] ⊆ K.space :=
  let ⟨_, hs, hv, hw⟩ := h
  ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hv)
    (subset_convexHull ℝ _ hw)).trans (K.convexHull_subset_space hs)

/-- The vertex from which an edge starts. -/
def edgeSource (e : OrientedEdge K.toPreAbstractSimplicialComplex) : K.vertices :=
  ⟨e.source, e.exists_mem.elim fun _ h => mem_vertices_of_mem h.1 h.2.1⟩

/-- The vertex at which an edge ends. -/
def edgeTarget (e : OrientedEdge K.toPreAbstractSimplicialComplex) : K.vertices :=
  ⟨e.target, e.exists_mem.elim fun _ h => mem_vertices_of_mem h.1 h.2.2⟩

section Loops

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The straight path between two points of a set that contains the segment between them. -/
def linePath {X : Set E} {x y : X} (h : [x.1 -[ℝ] y.1] ⊆ X) : Path x y where
  toFun t := ⟨Path.segment x.1 y.1 t, h (Path.range_segment x.1 y.1 ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment x.1 y.1).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.1 y.1).source
  target' := Subtype.ext (Path.segment x.1 y.1).target

variable {x₀ : K.space}

/-- The class of the loop that runs from the base point to the start of the edge along the path
chosen for that vertex, then straight on to the end of the edge, and back along the path chosen for
the end. -/
def edgeLoop (c : ∀ v : K.vertices, Path x₀ (inclusion K.vertices_subset_space v))
    (e : OrientedEdge K.toPreAbstractSimplicialComplex) : Concat K.space x₀ :=
  .mk ((c (edgeSource e)).trans ((linePath (segment_subset_of_mem e.exists_mem)).trans
    (c (edgeTarget e)).symm))

/-- In the polyhedron two sides of a triangle are homotopic to the third. -/
theorem linePath_trans_linePath (hs : s ∈ K.faces) {x y z : K.space}
    (hx : x.1 ∈ convexHull ℝ (s : Set E)) (hy : y.1 ∈ convexHull ℝ (s : Set E))
    (hz : z.1 ∈ convexHull ℝ (s : Set E)) (hxy hyz hxz) :
    ((linePath (x := x) (y := y) hxy).trans (linePath (y := z) hyz)).Homotopic (linePath hxz) := by
  have hmem {x y : K.space} (hx : x.1 ∈ convexHull ℝ (s : Set E))
      (hy : y.1 ∈ convexHull ℝ (s : Set E)) (h) (t) :
      (linePath (x := x) (y := y) h t).1 ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).segment_subset hx hy
      (Path.range_segment x.1 y.1 ▸ mem_range_self t)
  refine ((convex_convexHull ℝ _).starConvex hx).homotopic_of_mem
    (K.convexHull_subset_space hs) (fun t => ?_) (hmem hx hz _)
  rw [Path.trans_apply]
  split_ifs
  exacts [hmem hx hy _ _, hmem hy hz _ _]

/-- The loops along two sides of a triangle multiply to the one along the third. -/
theorem edgeLoop_mul_edgeLoop
    (c : ∀ v : K.vertices, Path x₀ (inclusion K.vertices_subset_space v)) (hs : s ∈ K.faces)
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    edgeLoop c ⟨u, v, s, hs, hu, hv⟩ * edgeLoop c ⟨v, w, s, hs, hv, hw⟩ =
      edgeLoop c ⟨u, w, s, hs, hu, hw⟩ := by
  let x : K.vertices := ⟨u, mem_vertices_of_mem hs hu⟩
  let y : K.vertices := ⟨v, mem_vertices_of_mem hs hv⟩
  let z : K.vertices := ⟨w, mem_vertices_of_mem hs hw⟩
  have hxy := segment_subset_of_mem ⟨s, hs, hu, hv⟩
  have hyz := segment_subset_of_mem ⟨s, hs, hv, hw⟩
  have hxz := segment_subset_of_mem ⟨s, hs, hu, hw⟩
  have h := Homotopic.Quotient.eq.2 (linePath_trans_linePath hs
    (x := inclusion K.vertices_subset_space x) (y := inclusion K.vertices_subset_space y)
    (z := inclusion K.vertices_subset_space z) (subset_convexHull ℝ _ hu)
    (subset_convexHull ℝ _ hv) (subset_convexHull ℝ _ hw) hxy hyz hxz)
  change Concat.mk ((c x).trans ((linePath hxy).trans (c y).symm)) *
    .mk ((c y).trans ((linePath hyz).trans (c z).symm)) =
      .mk ((c x).trans ((linePath hxz).trans (c z).symm))
  rw [Concat.mk_mul_mk]
  refine congrArg MulOpposite.op ?_
  change Homotopic.Quotient.mk _ = Homotopic.Quotient.mk _
  rw [Homotopic.Quotient.mk_trans] at h
  simp only [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
    Homotopic.Quotient.trans_assoc]
  rw [← Homotopic.Quotient.trans_assoc _ (.mk (c _)), Homotopic.Quotient.symm_trans,
    Homotopic.Quotient.refl_trans, ← Homotopic.Quotient.trans_assoc (.mk (linePath _)), h]

section Tree

variable {T : SimpleGraph E} (hT : ∀ v w : K.vertices, T.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s)

/-- The path that runs straight along the edges of a walk in the graph `T`. -/
def walkPath : ∀ {v w : K.vertices}, (T.induce K.vertices).Walk v w →
    Path (inclusion K.vertices_subset_space v) (inclusion K.vertices_subset_space w)
  | _, _, .nil => .refl _
  | _, _, .cons h p => (linePath (segment_subset_of_mem (hT _ _ h))).trans (walkPath p)

variable (hT' : (T.induce K.vertices).IsTree) (v₀ : K.vertices)

/-- The path from the vertex `v₀` to the vertex `v` in the maximal tree `T`. -/
def treePath (v : K.vertices) :
    Path (inclusion K.vertices_subset_space v₀) (inclusion K.vertices_subset_space v) :=
  walkPath hT (hT'.existsUnique_path v₀ v).choose

/-- The class of a path that runs along a walk and one further edge. -/
theorem mk_walkPath_concat {u v w : K.vertices} (p : (T.induce K.vertices).Walk u v)
    (h : (T.induce K.vertices).Adj v w) :
    Homotopic.Quotient.mk (walkPath hT (p.concat h)) = .trans (.mk (walkPath hT p))
      (.mk (linePath (segment_subset_of_mem (hT v w h)))) := by
  induction p with
  | nil =>
    change Homotopic.Quotient.mk ((linePath _).trans (.refl _)) = .trans (.mk (.refl _)) _
    rw [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_refl, Homotopic.Quotient.mk_refl,
      Homotopic.Quotient.trans_refl, Homotopic.Quotient.refl_trans]
  | cons h' p ih =>
    change Homotopic.Quotient.mk ((linePath _).trans (walkPath hT (p.concat h))) =
      .trans (.mk ((linePath _).trans (walkPath hT p))) _
    rw [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_trans, ih,
      Homotopic.Quotient.trans_assoc]

/-- The loop of an edge of the tree is trivial. -/
theorem edgeLoop_treePath (e : OrientedEdge K.toPreAbstractSimplicialComplex)
    (he : T.Adj e.source e.target) : edgeLoop (treePath hT hT' v₀) e = 1 := by
  classical
  have key {v w : K.vertices} (h : (T.induce K.vertices).Adj v w)
      (hw : w ∉ (hT'.existsUnique_path v₀ v).choose.support) :
      edgeLoop (treePath hT hT' v₀) ⟨v, w, hT v w h⟩ = 1 := by
    have h1 := (hT'.existsUnique_path v₀ w).choose_spec.2 _
      ((hT'.existsUnique_path v₀ v).choose_spec.1.concat hw h)
    have h2 : Homotopic.Quotient.mk (treePath hT hT' v₀ w) = .trans (.mk (treePath hT hT' v₀ v))
        (.mk (linePath (segment_subset_of_mem (hT v w h)))) :=
      (congrArg (fun p => Homotopic.Quotient.mk (walkPath hT p)) h1.symm).trans
        (mk_walkPath_concat hT _ h)
    refine congrArg MulOpposite.op ?_
    change Homotopic.Quotient.mk ((treePath hT hT' v₀ v).trans ((linePath _).trans
      (treePath hT hT' v₀ w).symm)) = .refl _
    rw [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
      ← Homotopic.Quotient.trans_assoc, h2]
    exact Homotopic.Quotient.trans_symm _
  obtain ⟨v, w, s, hs, hv, hw⟩ := e
  let x : K.vertices := ⟨v, mem_vertices_of_mem hs hv⟩
  let y : K.vertices := ⟨w, mem_vertices_of_mem hs hw⟩
  by_cases h : y ∈ (hT'.existsUnique_path v₀ x).choose.support
  · have h1 := (hT'.existsUnique_path v₀ x).choose_spec.1
    have h2 := SimpleGraph.Walk.endpoint_notMem_support_takeUntil h1 h
      fun h => he.ne (congrArg Subtype.val h)
    rw [(hT'.existsUnique_path v₀ y).choose_spec.2 _ (h1.takeUntil h)] at h2
    have h3 := key (v := y) (w := x) he.symm h2
    have h4 := edgeLoop_mul_edgeLoop (treePath hT hT' v₀) hs hw hv hw
    rw [mul_eq_left.1 (edgeLoop_mul_edgeLoop (treePath hT hT' v₀) hs hw hw hw)] at h4
    exact (one_mul _).symm.trans ((congrArg (· * _) h3.symm).trans h4)
  · exact key (v := x) (w := y) he h

end Tree

end Loops

/-- The **homomorphism from the edge-path group to the fundamental group** of the polyhedron of a
connected geometric simplicial complex `K`, at the vertex `v₀`. The edge-path group is presented by
the edges and triangles of `K` and a maximal tree `T`, that is, a tree whose vertices are those of
`K` and whose edges are edges of `K`. An edge goes to the class of the loop that runs from `v₀` to
its start in the tree, straight on to its end, and back to `v₀` in the tree.

Convention: loops are multiplied in the order in which they are run through; the polyhedron has the topology of the ambient space, the usual one if the complex is finite and the space Hausdorff.

See more: Lackenby, Topology and Groups, Definition/Theorem III.26, Theorem III.27 and its proof; Klee,
The fundamental group of balanced simplicial complexes and posets, Theorem 5.1 -/
def toFundamentalGroup [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {T : SimpleGraph E} (hT : ∀ v w : K.vertices, T.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s)
    (hT' : (T.induce K.vertices).IsTree) (v₀ : K.vertices) :
    PresentedGroup (relators K.toPreAbstractSimplicialComplex T) →*
      Concat K.space (inclusion K.vertices_subset_space v₀) :=
  PresentedGroup.toGroup (f := edgeLoop (treePath hT hT' v₀)) <| by
    rintro _ (⟨e, h, rfl⟩ | ⟨s, hs, u, v, w, hu, hv, hw, rfl⟩)
    · rw [FreeGroup.lift_apply_of]
      exact edgeLoop_treePath hT hT' v₀ e h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [edgeLoop_mul_edgeLoop _ hs hu hv hw, mul_inv_cancel]

end Published3.SimplicialComplex

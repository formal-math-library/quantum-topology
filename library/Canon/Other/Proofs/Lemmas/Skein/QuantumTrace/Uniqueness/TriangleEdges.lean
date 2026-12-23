import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceTensor
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Boundary edges of a triangulated surface

A boundary point of a triangulated punctured surface lies on an edge, and two lie on one edge
exactly when they lie on one boundary edge of the punctured surface. So the two ends of an arc
between different boundary edges of an ideal triangle lie on consecutive sides, and a
diffeomorphism of ideal triangles carries edges onto edges.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A boundary point lies on a boundary edge. -/
lemma exists_boundaryEdge_of_isBoundaryPoint {x : S.punctured}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ i, (x : S.carrier) ∈ (T.edge i).inner ∧ (T.edge i).IsBoundary := by
  obtain ⟨i, hi⟩ := T.exists_edge_of_isBoundaryPoint hx
  refine ⟨i, hi, (T.edge i).isInterior_or_isBoundary.resolve_left fun h => ?_⟩
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hi)
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)

/-- An open edge is closed in the punctured surface. -/
lemma isClosed_preimage_inner (i : Fin T.numEdges) :
    IsClosed ((Subtype.val : S.punctured → S.carrier) ⁻¹' (T.edge i).inner) := by
  set a := T.edge i
  have h : (Subtype.val : S.punctured → S.carrier) ⁻¹' a.inner = Subtype.val ⁻¹' a.image := by
    ext x
    refine ⟨fun ⟨t, ht, e⟩ => ⟨t, Ioo_subset_Icc_self ht, e⟩, fun ⟨t, ht, e⟩ => ⟨t, ?_, e⟩⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (e ▸ a.zero_mem) x.2
    · exact absurd (e ▸ a.one_mem) x.2
    · exact h
  rw [h]
  exact (isCompact_Icc.image_of_continuousOn a.continuousOn).isClosed.preimage
    continuous_subtype_val

/-- A point on one boundary edge with a point of an edge lies on that edge. -/
lemma mem_edge_of_sameBoundaryEdge {x y : S.punctured} (h : SameBoundaryEdge x y)
    {i : Fin T.numEdges} (hi : (x : S.carrier) ∈ (T.edge i).inner) :
    (y : S.carrier) ∈ (T.edge i).inner := by
  classical
  by_contra hy
  set A := connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x
  let U : Set S.punctured := ⋃ j ∈ ({i}ᶜ : Set _), Subtype.val ⁻¹' (T.edge j).inner
  have hU : IsClosed U := (toFinite _).isClosed_biUnion fun j _ => T.isClosed_preimage_inner j
  have hcov : A ⊆ Subtype.val ⁻¹' (T.edge i).inner ∪ U := fun z hz => by
    obtain ⟨j, hj, -⟩ := T.exists_boundaryEdge_of_isBoundaryPoint
      (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) x hz :)
    by_cases e : j = i
    · exact .inl (e ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, e, hj⟩)
  have hxA : x ∈ A := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (T.isClosed_preimage_inner i) hU hcov ⟨x, hxA, hi⟩ ⟨y, h, (hcov h).resolve_left hy⟩
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz'
  exact Set.disjoint_left.1 (T.edge_disjoint hj) hzj hz

/-- Two boundary points on one edge lie on one boundary edge of the punctured surface. -/
lemma sameBoundaryEdge_of_mem_edge {x y : S.punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    {i : Fin T.numEdges} (hi : (x : S.carrier) ∈ (T.edge i).inner)
    (hj : (y : S.carrier) ∈ (T.edge i).inner) : SameBoundaryEdge x y := by
  obtain ⟨i', hi', hb⟩ := T.exists_boundaryEdge_of_isBoundaryPoint hx
  obtain rfl : i' = i := by
    by_contra e
    exact Set.disjoint_left.1 (T.edge_disjoint e) hi' hi
  set a := T.edge i'
  let g : Ioo (0 : ℝ) 1 → S.punctured := fun t => ⟨a t, a.notMem_marked t t.2⟩
  have hg : Continuous g := (a.continuousOn.mono Ioo_subset_Icc_self).domRestrict.subtype_mk _
  obtain ⟨s, hs, hsx⟩ := hi
  obtain ⟨t, ht, hty⟩ := hj
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (isPreconnected_range hg).subset_connectedComponentIn (F := (𝓡∂ 2).boundary S.punctured)
    ⟨⟨s, hs⟩, Subtype.ext hsx⟩
    (range_subset_iff.2 fun u => ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      (hb (mem_image_of_mem _ u.2)))
    ⟨⟨t, ht⟩, Subtype.ext hty⟩

/-- In an ideal triangle two boundary points on different boundary edges lie, in one of the two
orders, on a side and on the side before it. -/
lemma exists_lead_of_not_sameBoundaryEdge (hP : S.IsIdealTriangle) {α : Tangle S.punctured}
    (i : Fin α.numArcs)
    (hne : ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1) :
    ∃ b : Bool, ∃ t n, T.EndOnEdge α (i, b) (T.gluing.side t (n + 1)) ∧
      T.EndOnEdge α (i, !b) (T.gluing.side t n) := by
  obtain ⟨hF, -⟩ := hP.numFaces_eq_one_and_side_injective T
  have hside : ∀ b, ∃ n, T.EndOnEdge α (i, b) (T.gluing.side ⟨0, by omega⟩ n) := fun b => by
    obtain ⟨e, he, -⟩ := T.exists_boundaryEdge_of_isBoundaryPoint (α.isTangleBand.end_boundary i b)
    obtain ⟨⟨f, n⟩, rfl⟩ := T.gluing.exists_side_eq e
    exact ⟨n, by rwa [show (⟨0, by omega⟩ : Fin T.numFaces) = f from Fin.ext (by omega)]⟩
  obtain ⟨m, hm⟩ := hside false
  obtain ⟨n, hn⟩ := hside true
  have hmn : m ≠ n := fun e => hne (T.sameBoundaryEdge_of_mem_edge
    (α.isTangleBand.end_boundary i false) hm (e ▸ hn))
  rcases (show n + 1 = m ∨ m + 1 = n by omega) with rfl | rfl
  · exact ⟨false, _, n, hm, hn⟩
  · exact ⟨true, _, m, hn, hm⟩

/-- The edges of an ideal triangle are boundary edges. -/
lemma isBoundary_of_isIdealTriangle (hP : S.IsIdealTriangle) (i : Fin T.numEdges) :
    (T.edge i).IsBoundary := by
  obtain ⟨hF, hside⟩ := hP.numFaces_eq_one_and_side_injective T
  refine (T.edge i).isInterior_or_isBoundary.resolve_left fun h => ?_
  have hsub : {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}.Subsingleton := by
    rintro ⟨f, n⟩ hn ⟨g, m⟩ hm
    obtain rfl : f = g := Fin.ext (by omega)
    exact Prod.ext rfl (hside f (hn.trans hm.symm))
  have h₂ := T.ncard_interior i h
  have h₁ := (Set.ncard_le_one_iff_subsingleton).2 hsub
  omega

/-- A diffeomorphism of punctured surfaces all of whose edges are boundary edges carries the
edges of one triangulation onto the edges of any other. -/
lemma exists_edgeMap {S' : MarkedSurface} (T' : IdealTriangulation S')
    (hT : ∀ i, (T.edge i).IsBoundary) (hT' : ∀ i, (T'.edge i).IsBoundary)
    (ψ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.punctured) :
    ∃ σ : Fin T.numEdges → Fin T'.numEdges, Function.Surjective σ ∧ ∀ e,
      (fun x => (ψ x : S'.carrier)) '' {x | (x : S.carrier) ∈ (T.edge e).inner} =
        (T'.edge (σ e)).inner := by
  have hbd : ∀ {M : MarkedSurface} (U : IdealTriangulation M) (i : Fin U.numEdges),
      (U.edge i).IsBoundary → ∀ x : M.punctured, (x : M.carrier) ∈ (U.edge i).inner →
        (𝓡∂ 2).IsBoundaryPoint x := fun U i h x hx =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 (h hx)
  have hpt : ∀ {M : MarkedSurface} (U : IdealTriangulation M) (i : Fin U.numEdges),
      ∃ x : M.punctured, (x : M.carrier) ∈ (U.edge i).inner := fun U i => by
    obtain ⟨x, hx⟩ := (U.edge i).inner_nonempty
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨⟨_, (U.edge i).notMem_marked t ht⟩, mem_image_of_mem _ ht⟩
  choose x hx using fun e => hpt T e
  choose σ hσ using fun e => (T'.exists_boundaryEdge_of_isBoundaryPoint
    ((isBoundaryPoint_diffeomorph ψ (x e)).2 (hbd T e (hT e) _ (hx e))))
  have key : ∀ e (z : S.punctured), (z : S.carrier) ∈ (T.edge e).inner ↔
      (ψ z : S'.carrier) ∈ (T'.edge (σ e)).inner := fun e z => by
    refine ⟨fun hz => T'.mem_edge_of_sameBoundaryEdge
      ((T.sameBoundaryEdge_of_mem_edge (hbd T e (hT e) _ (hx e)) (hx e) hz).map ψ) (hσ e).1,
      fun hz => T.mem_edge_of_sameBoundaryEdge ?_ (hx e)⟩
    have h := (T'.sameBoundaryEdge_of_mem_edge
      (hbd T' (σ e) (hT' _) _ (hσ e).1) (hσ e).1 hz).map ψ.symm
    rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at h
  refine ⟨σ, fun j => ?_, fun e => Set.ext fun w => ⟨?_, fun hw => ?_⟩⟩
  · obtain ⟨y, hy⟩ := hpt T' j
    obtain ⟨e, he, -⟩ := T.exists_boundaryEdge_of_isBoundaryPoint
      ((isBoundaryPoint_diffeomorph ψ.symm y).2 (hbd T' j (hT' j) _ hy))
    refine ⟨e, by_contra fun hne => ?_⟩
    have h := (key e _).1 he
    rw [ψ.apply_symm_apply] at h
    exact Set.disjoint_left.1 (T'.edge_disjoint hne) h hy
  · rintro ⟨z, hz, rfl⟩
    exact (key e z).1 hz
  · obtain ⟨t, ht, rfl⟩ := hw
    let y : S'.punctured := ⟨_, (T'.edge (σ e)).notMem_marked t ht⟩
    refine ⟨ψ.symm y, (key e _).2 ?_, congrArg Subtype.val (ψ.apply_symm_apply y)⟩
    rw [ψ.apply_symm_apply]
    exact mem_image_of_mem _ ht

end Canon.IdealTriangulation

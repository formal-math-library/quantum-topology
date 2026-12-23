/-
The decomposition of a neighbourhood of a full subcomplex of dimension two into dual cells.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.CellCharts
import Canon.Lemmas.HandleCalculus.Shadow.Defs

/-!
# The decomposition into dual cells

For a set of vertices of a combinatorial four-manifold with boundary which spans no tetrahedra,
the cells dual to the faces spanned by it form a block decomposition of their union, which is
the union of the four-cells at the vertices.

## Main results

* `HandleCalculus.exists_blockDecomposition_dualCell`: the decomposition.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology
open HandleCalculus.Shadow (BlockDecomposition)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [DecidableEq E] in
/-- A piecewise-affine bijection of a compact polyhedron onto a cube has a chart as inverse. -/
theorem exists_chart_of_bijOn {n : ℕ} {X : Set E} (hX : IsCompactPolyhedron X)
    {ψ : E → Fin n → ℝ} (hψ : IsPiecewiseAffineBijOn ψ X (Metric.closedBall 0 1)) :
    ∃ φ : (Fin n → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) φ ∧ φ '' Icc (-1) 1 = X ∧
      ∀ y ∈ X, φ (ψ y) = y := by
  have hC := GluingSpines.isCompactPolyhedron_image hX hψ.isPiecewiseAffineOn
  rw [hψ.bijOn.image_eq, ← Icc_eq_closedBall] at hC
  obtain ⟨T, hT, rfl⟩ := hX
  rw [← Icc_eq_closedBall] at hψ
  obtain ⟨φ, hφ, hinv⟩ := exists_symm_space hT hψ
  exact ⟨φ, GluingSpines.isPLEmbeddingOn_of_injOn hC hφ.isPiecewiseAffineOn hφ.bijOn.injOn,
    hφ.bijOn.image_eq, fun y hy ↦ hinv.1 hy⟩

/-- The dual cells of the faces spanned by a set of vertices without tetrahedra form a block
decomposition. -/
theorem exists_blockDecomposition_dualCell {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {c : Finset E → E} (hc : IsCentreMap W c)
    {V : Set E} (hV : ∀ r ∈ W.faces, ↑r ⊆ V → r.card ≤ 3) (hne : ∃ v ∈ V, {v} ∈ W.faces) :
    ∃ B : BlockDecomposition W.space (⋃ v ∈ {v : E | v ∈ V ∧ {v} ∈ W.faces}, dualCell W c {v}),
      ∀ s, s ∈ B.simplices ↔ s ∈ W.faces ∧ ↑s ⊆ V := by
  obtain rfl : ‹DecidableEq E› = Classical.decEq E := Subsingleton.elim _ _
  classical
  set S := hW.1.toFinset.filter fun s : Finset E ↦ ↑s ⊆ V with hS
  have hmem : ∀ {s : Finset E}, s ∈ S ↔ s ∈ W.faces ∧ ↑s ⊆ V := fun {s} ↦ by
    simp only [hS, Finset.mem_filter, hW.1.mem_toFinset]
  have hcard : ∀ s ∈ S, s.card ≤ 3 := fun s hs ↦ hV s (hmem.1 hs).1 (hmem.1 hs).2
  refine ⟨{
    simplices := S
    cell := dualCell W c
    nonempty_of_mem := fun s hs ↦ W.nonempty_of_mem_faces (hmem.1 hs).1
    card_le := hcard
    down_closed := fun s hs t hts ht ↦ hmem.2
      ⟨W.down_closed (hmem.1 hs).1 hts ht, (Finset.coe_subset.2 hts).trans (hmem.1 hs).2⟩
    simplices_nonempty := let ⟨v, hv, hvW⟩ := hne
      ⟨{v}, hmem.2 ⟨hvW, by simpa using hv⟩⟩
    iUnion_cell := ?_
    subset := iUnion₂_subset fun v _ ↦ dualCell_subset_space hc
    cell_inter := fun s hs t _ _ ↦ ((dualCell_inter_subset hc
      (W.nonempty_of_mem_faces (hmem.1 hs).1)).trans fun y hy ↦ hy.2).antisymm
      (subset_inter (dualCell_anti Finset.subset_union_left)
        (dualCell_anti Finset.subset_union_right))
    disjoint_cell := fun s hs t ht hst ↦ disjoint_left.2 fun y hys hyt ↦ hst (hmem.2
      ⟨(dualCell_inter_subset hc (W.nonempty_of_mem_faces (hmem.1 hs).1) ⟨hys, hyt⟩).1, by
        rw [Finset.coe_union]
        exact union_subset (hmem.1 hs).2 (hmem.1 ht).2⟩)
    exists_chart := ?_
    exists_vertexChart := ?_ }, fun _ => hmem⟩
  · refine Subset.antisymm (iUnion₂_subset fun s hs ↦ ?_) (iUnion₂_subset fun v hv ↦ ?_)
    · obtain ⟨v, hv⟩ := W.nonempty_of_mem_faces (hmem.1 hs).1
      exact (dualCell_anti (Finset.singleton_subset_iff.2 hv)).trans
        (subset_biUnion_of_mem (u := fun v : E ↦ dualCell W c {v})
          (show v ∈ {v : E | v ∈ V ∧ {v} ∈ W.faces} from ⟨(hmem.1 hs).2 hv,
            W.down_closed (hmem.1 hs).1 (Finset.singleton_subset_iff.2 hv)
              (Finset.singleton_nonempty v)⟩))
    · exact subset_biUnion_of_mem (u := fun s : Finset E ↦ dualCell W c s)
        (Finset.mem_coe.2 (hmem.2 ⟨hv.2, by simpa using hv.1⟩))
  · intro s hs n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hcard s hs; omega⟩
    obtain ⟨ψ, hψ, hψG, -⟩ := exists_cellChart (hc := hc) hW (hmem.1 hs).1 (k := k) (by omega)
    obtain ⟨φ, hφ, himg, hinv⟩ :=
      exists_chart_of_bijOn (isCompactPolyhedron_dualCell hW.1) hψ
    refine ⟨φ, hφ, himg, fun t _ hst y hy ↦ ?_, fun p hp hlt ↦ ?_⟩
    · have hyG := dualCell_subset_upperLink (hc := hc) hst hy
      have hyc := space_upperLink_subset hyG
      exact ⟨ψ y, ⟨(Icc_eq_closedBall _).symm ▸ hψ.bijOn.mapsTo hyc,
        exists_abs_eq_one (hψG hyG)⟩, hinv y hyc⟩
    · have hy : φ p ∈ dualCell W c s := himg ▸ mem_image_of_mem φ hp
      refine biUnion_dualCell_mem_nhds hW.1 (hmem.1 hs).1 (hc := hc) hy fun hG ↦ ?_
      obtain ⟨i, hi⟩ := exists_abs_eq_one (hψG hG)
      have : ψ (φ p) = p := hφ.1 ((Icc_eq_closedBall _).symm ▸ hψ.bijOn.mapsTo hy) hp (hinv _ hy)
      rw [this] at hi
      exact (hlt i).ne hi
  · intro v hv
    obtain ⟨hvW, hvV⟩ := hmem.1 hv
    obtain ⟨ψ, hψ, hψG, htop⟩ := exists_vertexCellChart (c := c) (hc := hc) hW hV hvW
      (by simpa using hvV)
    obtain ⟨φ, hφ, himg, hinv⟩ :=
      exists_chart_of_bijOn (isCompactPolyhedron_dualCell hW.1) hψ
    refine ⟨φ, hφ, himg, fun t ht hvt y hy ↦ ?_, fun p hp hlt ↦ ?_⟩
    · have hyc := dualCell_anti hvt.subset hy
      exact ⟨ψ y, ⟨(Icc_eq_closedBall _).symm ▸ hψ.bijOn.mapsTo hyc,
        htop t (hmem.1 ht).1 (hmem.1 ht).2 hvt hy⟩, hinv y hyc⟩
    · have hy : φ p ∈ dualCell W c {v} := himg ▸ mem_image_of_mem φ hp
      have h := biUnion_dualCell_mem_nhds hW.1 hvW (hc := hc) hy fun hG ↦ by
        obtain ⟨i, hi⟩ := exists_abs_eq_one (hψG hG)
        have : ψ (φ p) = p :=
          hφ.1 ((Icc_eq_closedBall _).symm ▸ hψ.bijOn.mapsTo hy) hp (hinv _ hy)
        rw [this] at hi
        exact (hlt i).ne hi
      simpa using h

end HandleCalculus

/-
Tests for the punctures of a marked surface.
-/
import Canon.Lemmas.Skein.AnnulusArcComponents
import Canon.Skein.BoundaryEdgeSurface.Punctures
import Canon.Skein.BoundaryEdgeSurface.Sanity
import Canon.Skein.Stated.Diagram

/-!
# Tests for the punctures of a marked surface

The tests are stated for the four members of the quadruple `punctureSets`: the set of all
punctures, the set of inner punctures, the set of boundary punctures, and the set of boundary
components that meet a boundary edge; for each example the whole quadruple is given as well.

* In general: the punctures are connected, pairwise disjoint, and their union is the boundary
  with the boundary edges removed; a connected part of it that meets a puncture lies in the
  puncture.  An inner puncture is compact, a boundary puncture is not, and no puncture is both.
  A component of the boundary that meets no boundary edge is a puncture, and a component that
  meets one is not; every boundary puncture lies in a component of the boundary that meets a
  boundary edge.  A surface without boundary has no puncture; a marked surface without boundary
  edges has no boundary puncture and no boundary component that meets an edge.
* The closed annulus with two boundary edges on one boundary circle (the punctured bigon): its
  punctures are the other boundary circle and the two open arcs between the edges; the circle is
  its one inner puncture, the two arcs are its boundary punctures, each of them ends on the two
  edges, and the circle that carries the edges is the one boundary component that meets an edge.
* The closed annulus with one boundary edge (the punctured monogon): one inner puncture, and one
  boundary puncture, whose two ends lie on the same boundary edge.
* The closed annulus without boundary edges: both boundary circles are inner punctures.
* The marked surfaces of the stated skein library: a marked surface gives one of them with the
  same boundary edges, and the four sets are the sets `ArcMarkedSurface.punctures`,
  `ArcMarkedSurface.innerPunctures`, `ArcMarkedSurface.boundaryPunctures` and
  `ArcMarkedSurface.markedBoundaryComponents` of the latter.
-/

namespace Skein.BoundaryEdgeSurface.PuncturesSanity

open Set Real Skein.BoundaryEdgeSurface
open scoped Manifold ContDiff

/-! ### General properties -/

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The set whose components are the punctures is the boundary with the union of the boundary
edges removed. -/
theorem edgeComplement_eq (M : BoundaryEdgeSurface S A) :
    punctureSets.edgeComplement M = (𝓡∂ 2).boundary S \ ⋃₀ A := by
  rw [punctureSets.edgeComplement, M.iUnion_range_param]

/-- A puncture is connected; in particular it is not empty. -/
theorem isConnected_of_mem_punctures (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.all M) : IsConnected P := by
  obtain ⟨x, hx, rfl⟩ := hP
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A puncture lies in the boundary and meets no boundary edge. -/
theorem subset_of_mem_punctures (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.all M) : P ⊆ (𝓡∂ 2).boundary S \ ⋃₀ A := by
  obtain ⟨x, hx, rfl⟩ := hP
  rw [← edgeComplement_eq M]
  exact connectedComponentIn_subset _ _

/-- The punctures cover the boundary with the boundary edges removed. -/
theorem sUnion_punctures (M : BoundaryEdgeSurface S A) :
    ⋃₀ punctureSets.all M = (𝓡∂ 2).boundary S \ ⋃₀ A := by
  refine Subset.antisymm (sUnion_subset fun P hP => subset_of_mem_punctures M hP) fun x hx => ?_
  rw [← edgeComplement_eq M] at hx
  exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- Two different punctures are disjoint. -/
theorem pairwiseDisjoint_punctures (M : BoundaryEdgeSurface S A) :
    (punctureSets.all M).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
  rw [Function.onFun, id, id, Set.disjoint_left]
  intro z hzx hzy
  exact hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)

/-- A puncture is a maximal connected subset of the boundary with the boundary edges removed:
a connected part of it that meets a puncture lies in the puncture. -/
theorem subset_of_isPreconnected (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.all M) {T : Set S} (hT : IsPreconnected T)
    (hsub : T ⊆ (𝓡∂ 2).boundary S \ ⋃₀ A) (h : (T ∩ P).Nonempty) : T ⊆ P := by
  obtain ⟨x, -, rfl⟩ := hP
  obtain ⟨z, hzT, hz⟩ := h
  rw [connectedComponentIn_eq hz]
  exact hT.subset_connectedComponentIn hzT (edgeComplement_eq M ▸ hsub)

/-- An inner puncture is a puncture, and so is a boundary puncture. -/
theorem innerPunctures_union_boundaryPunctures_subset (M : BoundaryEdgeSurface S A) :
    punctureSets.inner M ∪ punctureSets.boundary M ⊆ punctureSets.all M := by
  rintro P (hP | hP) <;> exact hP.1

/-- An inner puncture is compact. -/
theorem isCompact_of_mem_innerPunctures (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.inner M) : IsCompact P := by
  obtain ⟨e⟩ := hP.2
  have : CompactSpace P := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- A boundary puncture is not compact. -/
theorem not_isCompact_of_mem_boundaryPunctures (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.boundary M) : ¬ IsCompact P := fun h =>
  Surface.CutExamples.not_nonempty_homeomorph_Ioo_of_isCompact h hP.2

/-- No puncture is both an inner puncture and a boundary puncture. -/
theorem disjoint_innerPunctures_boundaryPunctures (M : BoundaryEdgeSurface S A) :
    Disjoint (punctureSets.inner M) (punctureSets.boundary M) := by
  rw [Set.disjoint_left]
  exact fun P hP hP' =>
    not_isCompact_of_mem_boundaryPunctures M hP' (isCompact_of_mem_innerPunctures M hP)

/-- A component of the boundary that meets no boundary edge is a puncture. -/
theorem mem_punctures_of_disjoint (M : BoundaryEdgeSurface S A) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (h : Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) (⋃₀ A)) :
    connectedComponentIn ((𝓡∂ 2).boundary S) x ∈ punctureSets.all M := by
  have hxC := mem_connectedComponentIn hx
  have hsub :
      connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ punctureSets.edgeComplement M := by
    rw [edgeComplement_eq]
    exact fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun hzA => Set.disjoint_left.1 h hz hzA⟩
  refine ⟨x, hsub hxC, Subset.antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC hsub
  · exact connectedComponentIn_mono x (edgeComplement_eq M ▸ sdiff_subset)

/-- A component of the boundary that meets a boundary edge is not a puncture. -/
theorem notMem_punctures_of_mem_markedBoundaryComponents (M : BoundaryEdgeSurface S A)
    {C : Set S} (hC : C ∈ punctureSets.markedComponents M) : C ∉ punctureSets.all M := by
  obtain ⟨x, -, rfl, a, t, hat⟩ := hC
  intro hP
  refine (subset_of_mem_punctures M hP hat).2 ⟨a, a.2, ?_⟩
  rw [← M.range_param a]
  exact mem_range_self t

/-- The members of the set of boundary components that meet a boundary edge are closed. -/
theorem isClosed_of_mem_markedBoundaryComponents (M : BoundaryEdgeSurface S A) {C : Set S}
    (hC : C ∈ punctureSets.markedComponents M) : IsClosed C := by
  obtain ⟨x, -, rfl, -⟩ := hC
  exact ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isClosed_connectedComponentIn x

/-- A boundary puncture lies in a component of the boundary that meets a boundary edge. -/
theorem exists_subset_of_mem_boundaryPunctures (M : BoundaryEdgeSurface S A) {P : Set S}
    (hP : P ∈ punctureSets.boundary M) : ∃ C ∈ punctureSets.markedComponents M, P ⊆ C := by
  obtain ⟨⟨x, hx, rfl⟩, hh⟩ := hP
  have hxb : x ∈ (𝓡∂ 2).boundary S := (edgeComplement_eq M ▸ hx).1
  have hmono : connectedComponentIn (punctureSets.edgeComplement M) x ⊆
      connectedComponentIn ((𝓡∂ 2).boundary S) x :=
    connectedComponentIn_mono x (edgeComplement_eq M ▸ sdiff_subset)
  refine ⟨_, ⟨x, hxb, rfl, ?_⟩, hmono⟩
  by_contra hno
  have hdis : Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) (⋃₀ A) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨a, ha, hza⟩
    obtain ⟨t, rfl⟩ : z ∈ range (M.param ⟨a, ha⟩) := by
      rw [M.range_param]
      exact hza
    exact hno ⟨⟨a, ha⟩, t, hz⟩
  obtain ⟨y, hy, hyeq⟩ := mem_punctures_of_disjoint M hxb hdis
  have hxy : x ∈ connectedComponentIn (punctureSets.edgeComplement M) y :=
    hyeq ▸ mem_connectedComponentIn hxb
  have heq : connectedComponentIn (punctureSets.edgeComplement M) x =
      connectedComponentIn ((𝓡∂ 2).boundary S) x := by
    rw [hyeq, connectedComponentIn_eq hxy]
  have hclosed : IsClosed (connectedComponentIn (punctureSets.edgeComplement M) x) := by
    rw [heq]
    exact ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isClosed_connectedComponentIn x
  exact Surface.CutExamples.not_nonempty_homeomorph_Ioo_of_isCompact hclosed.isCompact hh

/-- A surface without boundary has no puncture. -/
theorem punctures_eq_empty_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S]
    (M : BoundaryEdgeSurface S A) : punctureSets.all M = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro P ⟨x, hx, -⟩
  rw [edgeComplement_eq, ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.1

/-- On a surface without boundary all four sets are empty. -/
theorem punctureSets_eq_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S]
    (M : BoundaryEdgeSurface S A) : M.punctureSets = (∅, ∅, ∅, ∅) := by
  have h0 := punctures_eq_empty_of_boundaryless M
  have h1 : punctureSets.inner M = ∅ :=
    eq_empty_of_forall_notMem fun P hP => (h0 ▸ hP.1 : P ∈ (∅ : Set (Set S)))
  have h2 : punctureSets.boundary M = ∅ :=
    eq_empty_of_forall_notMem fun P hP => (h0 ▸ hP.1 : P ∈ (∅ : Set (Set S)))
  have h3 : punctureSets.markedComponents M = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro C ⟨x, hx, -⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx
  rw [punctureSets, h0, h1, h2, h3]

/-- A marked surface without boundary edges has no boundary puncture, and none of its boundary
components meets a boundary edge: every puncture is a whole component of the boundary. -/
theorem boundaryPunctures_eq_empty_of_empty (M : BoundaryEdgeSurface S ∅) :
    punctureSets.boundary M = ∅ ∧ punctureSets.markedComponents M = ∅ := by
  constructor
  · refine eq_empty_of_forall_notMem fun P hP => ?_
    obtain ⟨C, ⟨x, -, -, a, -⟩, -⟩ := exists_subset_of_mem_boundaryPunctures M hP
    exact a.2
  · refine eq_empty_of_forall_notMem ?_
    rintro C ⟨x, -, -, a, -⟩
    exact a.2

end General

/-! ### The closed annulus -/

section Annulus

open Surface.CutExamples

/-- The set whose components are the punctures of the annulus with the boundary edges
`annulusEdge 0 1` and `annulusEdge 2 3`. -/
theorem edgeComplement_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.edgeComplement M =
      (𝓡∂ 2).boundary Annulus \ (annulusEdge 0 1 ∪ annulusEdge 2 3) := by
  rw [edgeComplement_eq, sUnion_pair]

/-- The annulus with two boundary edges on the boundary circle `circle × {0}`, the arcs with the
angles in `[0, 1]` and in `[2, 3]`, has three punctures: the boundary circle `circle × {1}`, and
the two open arcs of the circle `circle × {0}` with the angles in `(1, 2)` and in `(3, 2 π)`. -/
theorem punctures_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.all M =
      {range annulusTopPt, annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)} := by
  rw [punctureSets.all, edgeComplement_annulus_pair]
  exact setOf_connectedComponentIn_boundary_diff_pair

/-- The annulus with two boundary edges on the circle `circle × {0}` has one inner puncture: the
circle `circle × {1}`, which carries no boundary edge. -/
theorem innerPunctures_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.inner M = {range annulusTopPt} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [punctures_annulus_pair] at hP
    rcases hP with rfl | rfl | rfl
    · rfl
    · exact (not_nonempty_homeomorph_circle_image_annulusPt_Ioo (by norm_num)
        (by linarith) hc).elim
    · exact (not_nonempty_homeomorph_circle_image_annulusPt_Ioo (by linarith)
        (by linarith) hc).elim
  · rintro rfl
    exact ⟨by rw [punctures_annulus_pair]; exact mem_insert _ _,
      nonempty_homeomorph_range_annulusTopPt⟩

/-- The annulus with two boundary edges on the circle `circle × {0}` has two boundary punctures:
the two open arcs of this circle between the edges. -/
theorem boundaryPunctures_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.boundary M = {annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [punctures_annulus_pair] at hP
    rcases hP with rfl | rfl | rfl
    · exact (not_nonempty_homeomorph_Ioo_range_annulusTopPt hc).elim
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  · rintro (rfl | rfl)
    · exact ⟨by rw [punctures_annulus_pair]; exact mem_insert_of_mem _ (mem_insert _ _),
        nonempty_homeomorph_image_annulusPt_Ioo (by norm_num) (by linarith)⟩
    · exact ⟨by rw [punctures_annulus_pair]; exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl),
        nonempty_homeomorph_image_annulusPt_Ioo (by linarith) (by linarith)⟩

/-- The annulus with two boundary edges on the circle `circle × {0}` has one boundary component
that meets a boundary edge: the circle `circle × {0}`. -/
theorem markedBoundaryComponents_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.markedComponents M = {range annulusPt} := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl, a, t, hat⟩
    rw [boundary_annulus_eq] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact connectedComponentIn_boundary_annulusPt u
    · rw [connectedComponentIn_boundary_annulusTopPt] at hat
      have hmem : M.param a t ∈ (a : Set Annulus) := M.range_param a ▸ mem_range_self t
      have hbot : M.param a t ∈ range annulusPt := by
        rcases a.2 with h | h
        · rw [h] at hmem
          exact image_subset_range _ _ hmem
        · rw [h] at hmem
          exact image_subset_range _ _ hmem
      exact (Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt hbot hat).elim
  · rintro rfl
    refine ⟨annulusPt 0, annulusPt_mem_boundary 0,
      (connectedComponentIn_boundary_annulusPt 0).symm,
      ⟨annulusEdge 0 1, mem_insert _ _⟩, 0, ?_⟩
    have hmem := mem_range_self (f := M.param ⟨annulusEdge 0 1, mem_insert _ _⟩) 0
    rw [M.range_param] at hmem
    exact image_subset_range _ _ hmem

/-- The punctured bigon, all at once: three punctures, of which the circle without boundary
edges is the inner one and the two open arcs between the edges are the boundary ones, and one
boundary component that meets a boundary edge. -/
theorem punctureSets_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    M.punctureSets =
      ({range annulusTopPt, annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)},
        {range annulusTopPt}, {annulusPt '' Ioo 1 2, annulusPt '' Ioo 3 (2 * π)},
        {range annulusPt}) := by
  rw [punctureSets, punctures_annulus_pair, innerPunctures_annulus_pair,
    boundaryPunctures_annulus_pair, markedBoundaryComponents_annulus_pair]

/-- The inner punctures of the punctured bigon are the components of its boundary that meet no
boundary edge. -/
theorem innerPunctures_annulus_pair_eq_setOf_disjoint
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    punctureSets.inner M = {C | ∃ x ∈ (𝓡∂ 2).boundary Annulus,
      C = connectedComponentIn ((𝓡∂ 2).boundary Annulus) x ∧
        Disjoint C (annulusEdge 0 1 ∪ annulusEdge 2 3)} := by
  rw [innerPunctures_annulus_pair]
  ext C
  constructor
  · rintro rfl
    refine ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
      (connectedComponentIn_boundary_annulusTopPt 0).symm, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ (⟨u, -, h⟩ | ⟨u, -, h⟩) <;>
      exact annulusTopPt_ne_annulusPt t u h.symm
  · rintro ⟨x, hx, rfl, hd⟩
    rw [boundary_annulus_eq] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [connectedComponentIn_boundary_annulusPt] at hd
      exact (Set.disjoint_left.1 hd (mem_range_self 0)
        (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)).elim
    · exact connectedComponentIn_boundary_annulusTopPt u

/-- On the punctured bigon, the boundary circle that carries the edges is not a puncture, a
boundary edge is not a puncture, and a proper part of a puncture is not a puncture. -/
theorem notMem_punctures_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    range annulusPt ∉ punctureSets.all M ∧ annulusEdge 0 1 ∉ punctureSets.all M ∧
      annulusPt '' Ioo 1 (3 / 2) ∉ punctureSets.all M := by
  have hpi := Real.pi_gt_three
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · exact notMem_punctures_of_mem_markedBoundaryComponents M
      (by rw [markedBoundaryComponents_annulus_pair]; exact mem_singleton _)
  · exact (subset_of_mem_punctures M h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).2
      ⟨_, mem_insert _ _, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · have hP : annulusPt '' Ioo 1 2 ∈ punctureSets.all M := by
      rw [punctures_annulus_pair]
      exact mem_insert_of_mem _ (mem_insert _ _)
    have hsub := subset_of_isPreconnected M h
      (isPreconnected_Ioo.image _ continuous_annulusPt.continuousOn)
      (subset_of_mem_punctures M hP)
      ⟨annulusPt (5 / 4), ⟨5 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩,
        ⟨5 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    obtain ⟨t, ht, h1⟩ := hsub ⟨7 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
    have := eq_of_annulusPt_eq h1
      (abs_lt.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩)
    linarith [ht.2]

/-- The punctured bigon exists, and it has three punctures, one inner puncture, two boundary
punctures and one boundary component that meets a boundary edge. -/
theorem exists_annulus_pair_ncard :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3},
      (punctureSets.all M).ncard = 3 ∧ (punctureSets.inner M).ncard = 1 ∧
        (punctureSets.boundary M).ncard = 2 ∧ (punctureSets.markedComponents M).ncard = 1 := by
  obtain ⟨M⟩ := nonempty_boundaryEdgeSurface_annulus_pair
  obtain ⟨h1, h2, h3⟩ := image_annulusPt_Ioo_ne
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [punctures_annulus_pair]
    exact ncard_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  · rw [innerPunctures_annulus_pair, ncard_singleton]
  · rw [boundaryPunctures_annulus_pair, ncard_pair h3]
  · rw [markedBoundaryComponents_annulus_pair, ncard_singleton]

/-- Each boundary puncture of the punctured bigon has two end points, the points of its closure
outside it, and its closure meets both boundary edges: it lies between the two edges. -/
theorem closure_boundaryPuncture_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) :
    ∀ P ∈ punctureSets.boundary M, (closure P \ P).ncard = 2 ∧
      (closure P ∩ annulusEdge 0 1).Nonempty ∧ (closure P ∩ annulusEdge 2 3).Nonempty := by
  have hpi := Real.pi_gt_three
  intro P hP
  rw [boundaryPunctures_annulus_pair] at hP
  rcases hP with rfl | rfl
  · refine ⟨ncard_closure_image_annulusPt_Ioo_diff (by norm_num) (by linarith), ?_, ?_⟩
    · rw [closure_image_annulusPt_Ioo (by norm_num)]
      exact ⟨annulusPt 1, ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩, 1, ⟨zero_le_one, le_rfl⟩,
        rfl⟩
    · rw [closure_image_annulusPt_Ioo (by norm_num)]
      exact ⟨annulusPt 2, ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩, 2, ⟨le_rfl, by norm_num⟩,
        rfl⟩
  · refine ⟨ncard_closure_image_annulusPt_Ioo_diff (by linarith) (by linarith), ?_, ?_⟩
    · rw [closure_image_annulusPt_Ioo (by linarith)]
      exact ⟨annulusPt (2 * π), ⟨2 * π, ⟨by linarith, le_rfl⟩, rfl⟩, 0,
        ⟨le_rfl, zero_le_one⟩, annulusPt_two_pi.symm⟩
    · rw [closure_image_annulusPt_Ioo (by linarith)]
      exact ⟨annulusPt 3, ⟨3, ⟨le_rfl, by linarith⟩, rfl⟩, 3, ⟨by norm_num, le_rfl⟩,
        rfl⟩

/-- The set whose components are the punctures of the annulus with the single boundary edge
`annulusEdge 0 1`. -/
theorem edgeComplement_annulus_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    punctureSets.edgeComplement M = (𝓡∂ 2).boundary Annulus \ annulusEdge 0 1 := by
  rw [edgeComplement_eq, sUnion_singleton]

/-- The annulus with one boundary edge, the arc with the angles in `[0, 1]` of the boundary
circle `circle × {0}`, has two punctures: the boundary circle `circle × {1}`, and the open arc
of the circle `circle × {0}` with the angles in `(1, 2 π)`. -/
theorem punctures_annulus_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    punctureSets.all M = {range annulusTopPt, annulusPt '' Ioo 1 (2 * π)} := by
  rw [punctureSets.all, edgeComplement_annulus_single]
  exact setOf_connectedComponentIn_boundary_diff_single

/-- The annulus with one boundary edge has one inner puncture, the circle `circle × {1}`. -/
theorem innerPunctures_annulus_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    punctureSets.inner M = {range annulusTopPt} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [punctures_annulus_single] at hP
    rcases hP with rfl | rfl
    · rfl
    · exact (not_nonempty_homeomorph_circle_image_annulusPt_Ioo (by linarith)
        (by linarith) hc).elim
  · rintro rfl
    exact ⟨by rw [punctures_annulus_single]; exact mem_insert _ _,
      nonempty_homeomorph_range_annulusTopPt⟩

/-- The annulus with one boundary edge has one boundary puncture: the open arc that is left of
the circle `circle × {0}` when the edge is removed. -/
theorem boundaryPunctures_annulus_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    punctureSets.boundary M = {annulusPt '' Ioo 1 (2 * π)} := by
  have hpi := Real.pi_gt_three
  ext P
  constructor
  · rintro ⟨hP, hc⟩
    rw [punctures_annulus_single] at hP
    rcases hP with rfl | rfl
    · exact (not_nonempty_homeomorph_Ioo_range_annulusTopPt hc).elim
    · rfl
  · rintro rfl
    exact ⟨by rw [punctures_annulus_single]; exact mem_insert_of_mem _ rfl,
      nonempty_homeomorph_image_annulusPt_Ioo (by linarith) (by linarith)⟩

/-- The one boundary puncture of the annulus with one boundary edge has two end points, and both
lie on the same boundary edge. -/
theorem closure_boundaryPuncture_annulus_single
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    ∀ P ∈ punctureSets.boundary M,
      (closure P \ P).ncard = 2 ∧ closure P \ P ⊆ annulusEdge 0 1 := by
  have hpi := Real.pi_gt_three
  intro P hP
  rw [boundaryPunctures_annulus_single] at hP
  obtain rfl := hP
  refine ⟨ncard_closure_image_annulusPt_Ioo_diff (by linarith) (by linarith), ?_⟩
  rw [closure_image_annulusPt_Ioo (by linarith),
    image_annulusPt_Icc_diff (by linarith) (by linarith)]
  rintro z (rfl | rfl)
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, annulusPt_two_pi.symm⟩

/-- The annulus with one boundary edge has one boundary component that meets a boundary edge:
the circle `circle × {0}`. -/
theorem markedBoundaryComponents_annulus_single
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    punctureSets.markedComponents M = {range annulusPt} := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl, a, t, hat⟩
    rw [boundary_annulus_eq] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact connectedComponentIn_boundary_annulusPt u
    · rw [connectedComponentIn_boundary_annulusTopPt] at hat
      have hmem : M.param a t ∈ (a : Set Annulus) := M.range_param a ▸ mem_range_self t
      rw [show (a : Set Annulus) = annulusEdge 0 1 from a.2] at hmem
      exact (Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt
        (image_subset_range _ _ hmem) hat).elim
  · rintro rfl
    refine ⟨annulusPt 0, annulusPt_mem_boundary 0,
      (connectedComponentIn_boundary_annulusPt 0).symm, ⟨annulusEdge 0 1, rfl⟩, 0, ?_⟩
    have hmem := mem_range_self (f := M.param ⟨annulusEdge 0 1, rfl⟩) 0
    rw [M.range_param] at hmem
    exact image_subset_range _ _ hmem

/-- The punctured monogon, all at once: two punctures, of which the circle without boundary
edges is the inner one and the open arc is the boundary one, and one boundary component that
meets a boundary edge. -/
theorem punctureSets_annulus_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    M.punctureSets = ({range annulusTopPt, annulusPt '' Ioo 1 (2 * π)}, {range annulusTopPt},
      {annulusPt '' Ioo 1 (2 * π)}, {range annulusPt}) := by
  rw [punctureSets, punctures_annulus_single, innerPunctures_annulus_single,
    boundaryPunctures_annulus_single, markedBoundaryComponents_annulus_single]

/-- The annulus with one boundary edge exists, and it has one inner puncture, one boundary
puncture and one boundary component that meets a boundary edge. -/
theorem exists_annulus_single_ncard :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1},
      (punctureSets.inner M).ncard = 1 ∧ (punctureSets.boundary M).ncard = 1 ∧
        (punctureSets.markedComponents M).ncard = 1 := by
  obtain ⟨M⟩ := nonempty_boundaryEdgeSurface_annulus_single
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [innerPunctures_annulus_single, ncard_singleton]
  · rw [boundaryPunctures_annulus_single, ncard_singleton]
  · rw [markedBoundaryComponents_annulus_single, ncard_singleton]

/-- The annulus without boundary edges: its two boundary circles are its punctures, both are
inner punctures, and it has no boundary puncture and no boundary component that meets an
edge. -/
theorem punctures_annulus_empty (M : BoundaryEdgeSurface Annulus ∅) :
    punctureSets.all M = {range annulusTopPt, range annulusPt} ∧
      punctureSets.inner M = {range annulusTopPt, range annulusPt} ∧
        punctureSets.boundary M = ∅ ∧ punctureSets.markedComponents M = ∅ := by
  have hp : punctureSets.all M = {range annulusTopPt, range annulusPt} := by
    rw [punctureSets.all, edgeComplement_eq, sUnion_empty, sdiff_empty]
    exact setOf_connectedComponentIn_boundary_annulus
  refine ⟨hp, ?_, boundaryPunctures_eq_empty_of_empty M⟩
  ext P
  constructor
  · rintro ⟨hP, -⟩
    exact hp ▸ hP
  · rintro (rfl | rfl)
    · exact ⟨hp ▸ mem_insert _ _, nonempty_homeomorph_range_annulusTopPt⟩
    · exact ⟨hp ▸ mem_insert_of_mem _ rfl, nonempty_homeomorph_range_annulusPt⟩

/-- The annulus without boundary edges, all at once: the two boundary circles are its punctures
and its inner punctures, and the two other sets are empty. -/
theorem punctureSets_annulus_empty (M : BoundaryEdgeSurface Annulus ∅) :
    M.punctureSets = ({range annulusTopPt, range annulusPt},
      {range annulusTopPt, range annulusPt}, ∅, ∅) := by
  obtain ⟨h1, h2, h3, h4⟩ := punctures_annulus_empty M
  rw [punctureSets, h1, h2, h3, h4]

/-- The annulus without boundary edges exists, and it has two inner punctures. -/
theorem exists_annulus_empty_ncard :
    ∃ M : BoundaryEdgeSurface Annulus ∅, (punctureSets.inner M).ncard = 2 := by
  obtain ⟨M⟩ := nonempty_boundaryEdgeSurface_annulus_empty
  refine ⟨M, ?_⟩
  rw [(punctures_annulus_empty M).2.1]
  exact ncard_pair range_annulusTopPt_ne_range_annulusPt

end Annulus

/-! ### The marked surfaces of the stated skein library -/

section ArcMarked

/-- A marked surface gives a marked surface of the stated skein library, `ArcMarkedSurface`, on
the same surface and with the same boundary edges. -/
theorem exists_arcMarkedSurface {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}
    (M : BoundaryEdgeSurface S A) :
    ∃ 𝒮 : ArcMarkedSurface (𝓡∂ 2) S, ⋃ a, range (𝒮.edge a) = ⋃₀ A := by
  have hfin : Fintype A := M.finite.fintype
  refine ⟨{ Edge := A
            edge := fun a =>
              ⟨M.param a, (BoundaryEdgeSurfaceSanity.isEmbedding_param M a).continuous⟩
            injective := ?_
            edge_mem := fun a t => BoundaryEdgeSurfaceSanity.param_mem_boundary M a t
            finrank_eq := finrank_euclideanSpace_fin
            compactSpace := inferInstance
            t2Space := inferInstance }, M.iUnion_range_param⟩
  rintro ⟨a, t⟩ ⟨b, u⟩ h
  have h : M.param a t = M.param b u := h
  have hab : a = b := by
    by_contra hne
    have hne' : (a : Set S) ≠ b := fun h' => hne (Subtype.ext h')
    exact Set.disjoint_left.1 (M.pairwiseDisjoint a.2 b.2 hne')
      (BoundaryEdgeSurfaceSanity.param_mem M a t)
      (show M.param a t ∈ (b : Set S) from h ▸ BoundaryEdgeSurfaceSanity.param_mem M b u)
  subst hab
  exact Prod.ext rfl ((BoundaryEdgeSurfaceSanity.isEmbedding_param M a).injective h)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- For a marked surface and a marked surface of the stated skein library on the same surface
with the same union of boundary edges, the punctures, the inner punctures, the boundary
punctures and the boundary components that meet a boundary edge are the same sets. -/
theorem punctureSets_eq_arcMarkedSurface (M : BoundaryEdgeSurface S A)
    (𝒮 : ArcMarkedSurface (𝓡∂ 2) S) (h : ⋃ a, range (𝒮.edge a) = ⋃₀ A) :
    M.punctureSets =
      (𝒮.punctures, 𝒮.innerPunctures, 𝒮.boundaryPunctures, 𝒮.markedBoundaryComponents) := by
  suffices h' : punctureSets.all M = 𝒮.punctures ∧ punctureSets.inner M = 𝒮.innerPunctures ∧
      punctureSets.boundary M = 𝒮.boundaryPunctures ∧
        punctureSets.markedComponents M = 𝒮.markedBoundaryComponents by
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [punctureSets, h1, h2, h3, h4]
  have hp : punctureSets.all M = 𝒮.punctures := by
    rw [punctureSets.all, edgeComplement_eq, ← h]
    rfl
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [punctureSets.inner, hp]
    rfl
  · rw [punctureSets.boundary, hp]
    rfl
  · ext C
    constructor
    · rintro ⟨x, hx, rfl, a, t, hat⟩
      have hmem : M.param a t ∈ ⋃ b, range (𝒮.edge b) := by
        rw [h]
        exact ⟨a, a.2, BoundaryEdgeSurfaceSanity.param_mem M a t⟩
      obtain ⟨b, s, hbs⟩ := mem_iUnion.1 hmem
      exact ⟨x, hx, rfl, b, s, hbs ▸ hat⟩
    · rintro ⟨x, hx, rfl, b, s, hbs⟩
      have hmem : 𝒮.edge b s ∈ ⋃₀ A := by
        rw [← h]
        exact mem_iUnion.2 ⟨b, mem_range_self s⟩
      obtain ⟨a, ha, hmem'⟩ := hmem
      obtain ⟨t, ht⟩ : 𝒮.edge b s ∈ range (M.param ⟨a, ha⟩) := by
        rw [M.range_param]
        exact hmem'
      exact ⟨x, hx, rfl, ⟨a, ha⟩, t, ht ▸ hbs⟩

end ArcMarked

end Skein.BoundaryEdgeSurface.PuncturesSanity

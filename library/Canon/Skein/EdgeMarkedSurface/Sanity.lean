/-
Tests for marked surfaces as pairs of a surface and its boundary edges.
-/
import Canon.Skein.EdgeMarkedSurface
import Canon.Skein.BoundaryEdgeSurface.Sanity
import Canon.Lemmas.Skein.BoundaryEdgeSum
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# Tests for marked surfaces as pairs of a surface and its boundary edges

General properties of `Skein.EdgeMarkedSurface`, of `IsUnmarked` and of `IsEssential`, and
examples on the closed unit disc, on the closed annulus and on the disjoint union of two discs.

* A marked surface with a given set of boundary edges is a `Skein.BoundaryEdgeSurface` for that
  set, and a marked surface is determined by its boundary edges, its orientation and its
  parametrisations.  The boundary edges are finitely many pairwise disjoint arcs in the
  boundary; the empty set, a point and a set with a point in the interior are not boundary edges.
* A surface has an unmarked structure exactly when it is orientable, and every marked surface
  without boundary is unmarked.
* A marked surface is essential exactly when every connected component meets a boundary edge, or
  when every element of the space of connected components contains one.  A connected marked
  surface is essential exactly when it is not unmarked; a non-empty unmarked surface is not
  essential, and the empty surface is both.  An essential marked surface has at most as many
  connected components as boundary edges.
* The disjoint union of two marked surfaces is a marked surface, which is unmarked, or
  essential, exactly when both are.
* The disc with `n` boundary edges is a marked surface with `n` boundary edges, unmarked for
  `n = 0` only and essential for `n ≠ 0` only; the monogon, the bigon and the triangle are
  essential.  The boundary edges of a disc with its standard orientation run counterclockwise.
  A diameter, the boundary circle, two overlapping arcs, two arcs with a common end point and
  infinitely many arcs are not the boundary edges of a marked surface on the disc.
* The annulus with one boundary edge, on one of its boundary circles, is essential although its
  other boundary circle carries no boundary edge, and so is the annulus with two boundary edges
  on one boundary circle; the annulus without boundary edges is unmarked and not essential.
  Two arcs of a boundary circle of the annulus with a common end point are not both boundary
  edges; the union of two disjoint arcs is not a boundary edge; infinitely many disjoint arcs
  are not the boundary edges of a marked surface.  For the standard orientation of the annulus
  a boundary edge is parametrised by increasing angle, and not by decreasing angle.
* Every marked surface on the closed torus is unmarked and not essential.
* Two discs, or two annuli, with one boundary edge on the first of them form a marked surface
  that is neither unmarked nor essential; two discs with one boundary edge on each are
  essential.
-/

namespace Skein.EdgeMarkedSurfaceSanity

open Set Manifold
open scoped Manifold ContDiff

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-! ### The link with `Skein.BoundaryEdgeSurface` -/

/-- **Link with the marked surfaces with a given set of boundary edges.**  There is a marked
surface on `S` with the set `A` of boundary edges exactly when `(S, A)` carries the structure
`Skein.BoundaryEdgeSurface`. -/
theorem exists_edges_eq_iff (A : Set (Set S)) :
    (∃ M : EdgeMarkedSurface S, M.edges = A) ↔ Nonempty (BoundaryEdgeSurface S A) :=
  ⟨by rintro ⟨M, rfl⟩; exact ⟨M.toBoundaryEdgeSurface⟩, fun ⟨N⟩ => ⟨⟨A, N⟩, rfl⟩⟩

/-- A marked surface is determined by its boundary edges, its orientation and the
parametrisations of its boundary edges. -/
theorem eq_of_edges_eq {M M' : EdgeMarkedSurface S} (h : M.edges = M'.edges)
    (ho : M.toBoundaryEdgeSurface.orientation = M'.toBoundaryEdgeSurface.orientation)
    (hp : ∀ (a : Set S) (ha : a ∈ M.edges), M.toBoundaryEdgeSurface.param ⟨a, ha⟩ =
      M'.toBoundaryEdgeSurface.param ⟨a, h ▸ ha⟩) : M = M' := by
  obtain ⟨A, N⟩ := M
  obtain ⟨A', N'⟩ := M'
  obtain rfl : A = A' := h
  congr 1
  exact BoundaryEdgeSurfaceSanity.eq_of_orientation_eq_of_param_eq ho
    (funext fun a => hp a.1 a.2)

/-! ### The boundary edges -/

/-- A marked surface has finitely many boundary edges. -/
theorem finite_edges (M : EdgeMarkedSurface S) : M.edges.Finite :=
  M.toBoundaryEdgeSurface.finite

/-- The boundary edges of a marked surface are pairwise disjoint. -/
theorem pairwiseDisjoint_edges (M : EdgeMarkedSurface S) : M.edges.PairwiseDisjoint id :=
  M.toBoundaryEdgeSurface.pairwiseDisjoint

/-- A boundary edge is a closed interval embedded in the boundary: the image of a topological
embedding of the closed unit interval, contained in the boundary of the surface. -/
theorem exists_isEmbedding_edge (M : EdgeMarkedSurface S) {a : Set S} (ha : a ∈ M.edges) :
    ∃ φ : unitInterval → S, Topology.IsEmbedding φ ∧ range φ = a ∧ a ⊆ (𝓡∂ 2).boundary S := by
  obtain ⟨φ, hφ, h⟩ := BoundaryEdgeSurfaceSanity.exists_isEmbedding_range_eq
    M.toBoundaryEdgeSurface ha
  exact ⟨φ, hφ, h, BoundaryEdgeSurfaceSanity.edge_subset_boundary M.toBoundaryEdgeSurface ha⟩

/-- A boundary edge is connected. -/
theorem isConnected_edge (M : EdgeMarkedSurface S) {a : Set S} (ha : a ∈ M.edges) :
    IsConnected a :=
  BoundaryEdgeSurfaceSanity.isConnected_edge M.toBoundaryEdgeSurface ha

/-- The empty set is not a boundary edge. -/
theorem empty_notMem_edges (M : EdgeMarkedSurface S) : ∅ ∉ M.edges := fun h =>
  (isConnected_edge M h).nonempty.ne_empty rfl

/-- A point is not a boundary edge. -/
theorem singleton_notMem_edges (M : EdgeMarkedSurface S) (x : S) : {x} ∉ M.edges := fun h =>
  BoundaryEdgeSurfaceSanity.infinite_edge M.toBoundaryEdgeSurface h (finite_singleton x)

/-- A set with a point in the interior of the surface is not a boundary edge. -/
theorem notMem_edges_of_isInteriorPoint (M : EdgeMarkedSurface S) {a : Set S} {x : S}
    (hx : x ∈ a) (hi : (𝓡∂ 2).IsInteriorPoint x) : a ∉ M.edges := fun h =>
  ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1
    (BoundaryEdgeSurfaceSanity.edge_subset_boundary M.toBoundaryEdgeSurface h hx) hi

/-! ### Unmarked surfaces -/

/-- A marked surface is unmarked exactly when no point of the surface lies on a boundary
edge. -/
theorem isUnmarked_iff_sUnion_eq_empty (M : EdgeMarkedSurface S) :
    M.IsUnmarked ↔ ⋃₀ M.edges = ∅ := by
  refine ⟨fun h => by rw [h, sUnion_empty], fun h => eq_empty_iff_forall_notMem.2 fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := (isConnected_edge M ha).nonempty
  exact (eq_empty_iff_forall_notMem.1 h x) ⟨a, ha, hx⟩

/-- A surface carries an unmarked structure of marked surface exactly when it is orientable. -/
theorem exists_isUnmarked_iff :
    (∃ M : EdgeMarkedSurface S, M.IsUnmarked) ↔ Manifold.IsOrientableB (𝓡∂ 2) S :=
  (exists_edges_eq_iff ∅).trans BoundaryEdgeSurfaceSanity.nonempty_empty_iff

/-- A marked surface without boundary is unmarked. -/
theorem isUnmarked_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] (M : EdgeMarkedSurface S) :
    M.IsUnmarked :=
  BoundaryEdgeSurfaceSanity.eq_empty_of_boundaryless M.toBoundaryEdgeSurface

/-! ### Essential surfaces -/

/-- A marked surface is essential exactly when every connected component of the surface meets a
boundary edge: a boundary edge is connected, so it lies in each connected component that it
meets. -/
theorem isEssential_iff_inter_nonempty (M : EdgeMarkedSurface S) :
    M.IsEssential ↔ ∀ x : S, ∃ a ∈ M.edges, (a ∩ connectedComponent x).Nonempty := by
  refine forall_congr' fun x => exists_congr fun a => and_congr_right fun ha => ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (isConnected_edge M ha).nonempty
    exact ⟨y, hy, h hy⟩
  · rintro ⟨y, hy, hyx⟩
    rw [connectedComponent_eq hyx]
    exact (isConnected_edge M ha).isPreconnected.subset_connectedComponent hy

/-- A marked surface is essential exactly when every element of the space of connected
components of the surface, read as a subset of the surface, contains a boundary edge. -/
theorem isEssential_iff_connectedComponents (M : EdgeMarkedSurface S) :
    M.IsEssential ↔ ∀ c : ConnectedComponents S, ∃ a ∈ M.edges,
      a ⊆ ((↑) : S → ConnectedComponents S) ⁻¹' {c} := by
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact h x
  · intro h x
    rw [← connectedComponents_preimage_singleton]
    exact h x

/-- A connected marked surface is essential exactly when it is not unmarked. -/
theorem isEssential_iff_not_isUnmarked [ConnectedSpace S] (M : EdgeMarkedSurface S) :
    M.IsEssential ↔ ¬ M.IsUnmarked := by
  constructor
  · intro h hu
    obtain ⟨a, ha, -⟩ := h (Classical.arbitrary S)
    exact (hu ▸ ha : a ∈ (∅ : Set (Set S)))
  · intro h x
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 h
    exact ⟨a, ha, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact subset_univ a⟩

/-- A non-empty unmarked surface is not essential. -/
theorem not_isEssential_of_isUnmarked [Nonempty S] (M : EdgeMarkedSurface S)
    (h : M.IsUnmarked) : ¬ M.IsEssential := fun he => by
  obtain ⟨a, ha, -⟩ := he (Classical.arbitrary S)
  exact (h ▸ ha : a ∈ (∅ : Set (Set S)))

/-- The empty surface is both unmarked and essential. -/
theorem isEssential_and_isUnmarked_of_isEmpty [IsEmpty S] (M : EdgeMarkedSurface S) :
    M.IsEssential ∧ M.IsUnmarked :=
  ⟨fun x => isEmptyElim x, eq_empty_iff_forall_notMem.2 fun a ha => by
    obtain ⟨x, -⟩ := (isConnected_edge M ha).nonempty
    exact isEmptyElim x⟩

/-- An essential marked surface has at most as many connected components as boundary edges:
choosing a boundary edge in every connected component is an injective map. -/
theorem exists_injective_of_isEssential (M : EdgeMarkedSurface S) (h : M.IsEssential) :
    ∃ f : ConnectedComponents S → M.edges, Function.Injective f := by
  choose a ha hsub using h
  refine ⟨fun c => ⟨a c.out, ha c.out⟩, fun c c' hcc' => ?_⟩
  have h1 : a c.out = a c'.out := congrArg Subtype.val hcc'
  obtain ⟨y, hy⟩ := (isConnected_edge M (ha c.out)).nonempty
  have hy1 : y ∈ connectedComponent c.out := hsub c.out hy
  have hy2 : y ∈ connectedComponent c'.out := hsub c'.out (h1 ▸ hy)
  rw [← Quotient.out_eq c, ← Quotient.out_eq c']
  exact ConnectedComponents.coe_eq_coe'.2
    (connectedComponent_eq hy2 ▸ (connectedComponent_eq hy1).symm ▸ mem_connectedComponent)

/-! ### Disjoint unions -/

/-- **The disjoint union of two marked surfaces** is a marked surface, whose boundary edges are
the boundary edges of the two surfaces; it is unmarked exactly when both surfaces are, and
essential exactly when both surfaces are. -/
theorem exists_sum {S' : Type*} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    (M : EdgeMarkedSurface S) (M' : EdgeMarkedSurface S') :
    ∃ N : EdgeMarkedSurface (S ⊕ S'),
      N.edges = image Sum.inl '' M.edges ∪ image Sum.inr '' M'.edges ∧
      (N.IsUnmarked ↔ M.IsUnmarked ∧ M'.IsUnmarked) ∧
      (N.IsEssential ↔ M.IsEssential ∧ M'.IsEssential) := by
  obtain ⟨N, -⟩ := BoundaryEdgeSurface.exists_sum M.toBoundaryEdgeSurface M'.toBoundaryEdgeSurface
  refine ⟨⟨_, N⟩, rfl, ?_, ?_⟩
  · change image Sum.inl '' M.edges ∪ image Sum.inr '' M'.edges = ∅ ↔ M.edges = ∅ ∧ M'.edges = ∅
    rw [union_empty_iff, image_eq_empty, image_eq_empty]
  · constructor
    · intro h
      refine ⟨fun x => ?_, fun x => ?_⟩
      · obtain ⟨b, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hb⟩ := h (Sum.inl x)
        · rw [connectedComponent_sum_inl] at hb
          exact ⟨a, ha, (image_subset_image_iff Sum.inl_injective).1 hb⟩
        · obtain ⟨y, hy⟩ := (isConnected_edge M' ha).nonempty
          rw [connectedComponent_sum_inl] at hb
          obtain ⟨_, _, e⟩ := hb (mem_image_of_mem _ hy)
          exact absurd e Sum.inl_ne_inr
      · obtain ⟨b, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hb⟩ := h (Sum.inr x)
        · obtain ⟨y, hy⟩ := (isConnected_edge M ha).nonempty
          rw [connectedComponent_sum_inr] at hb
          obtain ⟨_, _, e⟩ := hb (mem_image_of_mem _ hy)
          exact absurd e Sum.inr_ne_inl
        · rw [connectedComponent_sum_inr] at hb
          exact ⟨a, ha, (image_subset_image_iff Sum.inr_injective).1 hb⟩
    · rintro ⟨h, h'⟩ (x | x)
      · obtain ⟨a, ha, hax⟩ := h x
        exact ⟨Sum.inl '' a, Or.inl ⟨a, ha, rfl⟩, by
          rw [connectedComponent_sum_inl]; exact image_mono hax⟩
      · obtain ⟨a, ha, hax⟩ := h' x
        exact ⟨Sum.inr '' a, Or.inr ⟨a, ha, rfl⟩, by
          rw [connectedComponent_sum_inr]; exact image_mono hax⟩

end General

section Disc

open DiscCircle MarkedDisc

/-! ### The disc with `n` boundary edges -/

/-- **The disc with `n` boundary edges.**  The closed unit disc with the `n` arcs `discEdge k`,
`k < n`, of its boundary circle is a marked surface with `n` boundary edges.  It is unmarked
exactly for `n = 0`, and essential exactly for `n ≠ 0`. -/
theorem exists_disc (n : ℕ) :
    ∃ M : EdgeMarkedSurface (ClosedBall 2), M.edges = discEdge '' Iio n ∧ M.edges.ncard = n ∧
      (M.IsUnmarked ↔ n = 0) ∧ (M.IsEssential ↔ n ≠ 0) := by
  obtain ⟨M, hM⟩ := (exists_edges_eq_iff _).2 (BoundaryEdgeSurfaceSanity.nonempty_disc n)
  have hu : M.IsUnmarked ↔ n = 0 := by
    change M.edges = ∅ ↔ n = 0
    rw [hM, image_eq_empty]
    constructor
    · intro h
      by_contra hn
      exact (eq_empty_iff_forall_notMem.1 h 0) (Nat.pos_of_ne_zero hn)
    · rintro rfl
      exact eq_empty_iff_forall_notMem.2 fun k hk => Nat.not_lt_zero k hk
  exact ⟨M, hM, by rw [hM, BoundaryEdgeSurfaceSanity.ncard_image_discEdge], hu,
    (isEssential_iff_not_isUnmarked M).trans (not_congr hu)⟩

/-- **The bigon**: the disc with the two boundary edges `discEdge 0` and `discEdge 1` is a
marked surface with two boundary edges, which is essential and not unmarked. -/
theorem exists_bigon :
    ∃ M : EdgeMarkedSurface (ClosedBall 2), M.edges = {discEdge 0, discEdge 1} ∧
      M.edges.ncard = 2 ∧ M.IsEssential ∧ ¬ M.IsUnmarked := by
  obtain ⟨M, hM⟩ := (exists_edges_eq_iff _).2 BoundaryEdgeSurfaceSanity.nonempty_bigon
  have hne : ¬ M.IsUnmarked := fun h =>
    (h ▸ (hM ▸ mem_insert _ _ : discEdge 0 ∈ M.edges) : discEdge 0 ∈ (∅ : Set (Set _)))
  refine ⟨M, hM, ?_, (isEssential_iff_not_isUnmarked M).2 hne, hne⟩
  rw [hM, ncard_pair]
  exact fun h => by simpa using injective_discEdge h

/-- **The monogon and the triangle**: the disc with one boundary edge, and the disc with three
boundary edges, are essential marked surfaces. -/
theorem exists_monogon_and_triangle :
    (∃ M : EdgeMarkedSurface (ClosedBall 2), M.edges.ncard = 1 ∧ M.IsEssential) ∧
      ∃ M : EdgeMarkedSurface (ClosedBall 2), M.edges.ncard = 3 ∧ M.IsEssential := by
  obtain ⟨M₁, -, h₁, -, he₁⟩ := exists_disc 1
  obtain ⟨M₃, -, h₃, -, he₃⟩ := exists_disc 3
  exact ⟨⟨M₁, h₁, he₁.2 one_ne_zero⟩, ⟨M₃, h₃, he₃.2 (by norm_num)⟩⟩

/-- **The clockwise parametrisation is not allowed.**  On a marked surface on the disc with its
standard orientation whose only boundary edge is the arc `edge u₀ u₁`, the parametrisation of
this edge is not `edgeParam u₁ u₀`, which runs clockwise along the arc. -/
theorem param_ne_edgeParam_swap {u₀ u₁ : ℝ} (h : u₀ < u₁) (M : EdgeMarkedSurface (ClosedBall 2))
    (hM : M.edges = {edge u₀ u₁})
    (ho : M.toBoundaryEdgeSurface.orientation = ClosedBall.orientation 2) (a : M.edges) :
    M.toBoundaryEdgeSurface.param a ≠ edgeParam u₁ u₀ := by
  obtain ⟨A, N⟩ := M
  obtain rfl : A = {edge u₀ u₁} := hM
  exact BoundaryEdgeSurfaceSanity.param_ne_edgeParam_swap h N ho a

/-- The disc with its standard orientation and the one boundary edge `edge u₀ u₁`, `u₀ < u₁`,
parametrised counterclockwise by `edgeParam u₀ u₁`, is a marked surface. -/
theorem exists_edge {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    ∃ M : EdgeMarkedSurface (ClosedBall 2), M.edges = {edge u₀ u₁} ∧
      M.toBoundaryEdgeSurface.orientation = ClosedBall.orientation 2 ∧
      ∀ a, M.toBoundaryEdgeSurface.param a = edgeParam u₀ u₁ := by
  obtain ⟨N, ho, hp⟩ := BoundaryEdgeSurfaceSanity.exists_param_eq_edgeParam h
  exact ⟨⟨_, N⟩, rfl, ho, hp⟩

/-! ### Sets that are not boundary edges of the disc -/

/-- A diameter of the disc is not a boundary edge: it passes through the interior. -/
theorem diameter_notMem_edges (M : EdgeMarkedSurface (ClosedBall 2)) : diameter ∉ M.edges :=
  notMem_edges_of_isInteriorPoint M centre_mem_diameter isInteriorPoint_centre

/-- The whole boundary circle of the disc is not a boundary edge. -/
theorem boundary_notMem_edges (M : EdgeMarkedSurface (ClosedBall 2)) :
    (𝓡∂ 2).boundary (ClosedBall 2) ∉ M.edges := fun h => by
  obtain ⟨x, hx, hn⟩ := BoundaryEdgeSurfaceSanity.exists_not_isPreconnected_diff
    M.toBoundaryEdgeSurface h
  exact hn (isPreconnected_boundary_diff x hx)

/-- Two overlapping arcs of the circle are not both boundary edges of a marked surface. -/
theorem not_overlap (M : EdgeMarkedSurface (ClosedBall 2)) :
    ¬ (edge 0 2 ∈ M.edges ∧ edge 1 3 ∈ M.edges) := by
  rintro ⟨h1, h2⟩
  obtain ⟨A, N⟩ := M
  have hsub : ({edge 0 2, edge 1 3} : Set (Set (ClosedBall 2))) ⊆ A := by
    rintro _ (rfl | rfl)
    exacts [h1, h2]
  obtain ⟨N', -⟩ := BoundaryEdgeSurfaceSanity.exists_subset N hsub
  exact BoundaryEdgeSurfaceSanity.isEmpty_disc_overlap.false N'

/-- Two arcs of the circle with a common end point are not both boundary edges of a marked
surface. -/
theorem not_touch (M : EdgeMarkedSurface (ClosedBall 2)) :
    ¬ (edge 0 1 ∈ M.edges ∧ edge 1 2 ∈ M.edges) := by
  rintro ⟨h1, h2⟩
  obtain ⟨A, N⟩ := M
  have hsub : ({edge 0 1, edge 1 2} : Set (Set (ClosedBall 2))) ⊆ A := by
    rintro _ (rfl | rfl)
    exacts [h1, h2]
  obtain ⟨N', -⟩ := BoundaryEdgeSurfaceSanity.exists_subset N hsub
  exact BoundaryEdgeSurfaceSanity.isEmpty_disc_touch.false N'

/-- Infinitely many disjoint arcs of the circle are not the boundary edges of a marked
surface. -/
theorem edges_ne_range_discEdge (M : EdgeMarkedSurface (ClosedBall 2)) :
    M.edges ≠ range discEdge := fun h =>
  infinite_range_of_injective injective_discEdge (h ▸ finite_edges M)

end Disc

section Annulus

open Surface.CutExamples

/-! ### The annulus with one boundary edge -/

/-- **The punctured monogon.**  The closed annulus with the single boundary edge
`annulusEdge 0 1`, an arc of one of its two boundary circles, is a marked surface that is
essential and not unmarked: the annulus is connected, and it does not matter that its other
boundary circle carries no boundary edge. -/
theorem exists_puncturedMonogon :
    ∃ M : EdgeMarkedSurface Annulus, M.edges = {annulusEdge 0 1} ∧ M.IsEssential ∧
      ¬ M.IsUnmarked := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace Annulus :=
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).surjective.connectedSpace
      (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous
  obtain ⟨N, -⟩ := BoundaryEdgeSurfaceSanity.exists_of_forall_annulusEdge
    (A := {annulusEdge 0 1}) (finite_singleton _)
    (fun a ha => ⟨0, 1, zero_lt_one, by norm_num, ha⟩) (pairwiseDisjoint_singleton _ _)
  have hne : ¬ (⟨_, N⟩ : EdgeMarkedSurface Annulus).IsUnmarked := fun h =>
    (h ▸ mem_singleton _ : annulusEdge 0 1 ∈ (∅ : Set (Set Annulus)))
  exact ⟨⟨_, N⟩, rfl, (isEssential_iff_not_isUnmarked _).2 hne, hne⟩

/-- **The punctured bigon.**  The closed annulus with the two boundary edges `annulusEdge 0 1`
and `annulusEdge 2 3`, two disjoint arcs of one of its boundary circles, is an essential marked
surface with two boundary edges. -/
theorem exists_puncturedBigon :
    ∃ M : EdgeMarkedSurface Annulus, M.edges = {annulusEdge 0 1, annulusEdge 2 3} ∧
      M.edges.ncard = 2 ∧ M.IsEssential := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace Annulus :=
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).surjective.connectedSpace
      (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous
  obtain ⟨M, hM⟩ := (exists_edges_eq_iff _).2 BoundaryEdgeSurfaceSanity.nonempty_annulus_pair
  have h0 : annulusPt 0 ∈ annulusEdge 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hd : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
    disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
  have hne : annulusEdge 0 1 ≠ annulusEdge 2 3 := fun h =>
    Set.disjoint_left.1 hd h0 (h ▸ h0)
  refine ⟨M, hM, by rw [hM, ncard_pair hne], (isEssential_iff_not_isUnmarked M).2 fun h => ?_⟩
  exact (h ▸ (hM ▸ mem_insert _ _ : annulusEdge 0 1 ∈ M.edges) : annulusEdge 0 1 ∈ (∅ : Set _))

/-- **The unmarked annulus.**  The closed annulus without boundary edges is a marked surface
that is unmarked and not essential. -/
theorem exists_unmarked_annulus :
    ∃ M : EdgeMarkedSurface Annulus, M.IsUnmarked ∧ ¬ M.IsEssential := by
  obtain ⟨N, -⟩ := BoundaryEdgeSurfaceSanity.exists_of_forall_annulusEdge
    (A := ∅) finite_empty (fun a ha => absurd ha (notMem_empty a)) (pairwiseDisjoint_empty)
  have : Nonempty Annulus := ⟨annulusPoint⟩
  exact ⟨⟨_, N⟩, rfl, not_isEssential_of_isUnmarked _ rfl⟩

/-- Two arcs of a boundary circle of the annulus with a common end point are not both boundary
edges of a marked surface. -/
theorem annulus_not_touch :
    ¬ ∃ M : EdgeMarkedSurface Annulus, annulusEdge 0 1 ∈ M.edges ∧ annulusEdge 1 2 ∈ M.edges := by
  rintro ⟨⟨A, N⟩, h1, h2⟩
  have hsub : ({annulusEdge 0 1, annulusEdge 1 2} : Set (Set Annulus)) ⊆ A := by
    rintro _ (rfl | rfl)
    exacts [h1, h2]
  obtain ⟨N', -⟩ := BoundaryEdgeSurfaceSanity.exists_subset N hsub
  exact BoundaryEdgeSurfaceSanity.isEmpty_annulus_touch.false N'

/-- The union of two disjoint arcs of a boundary circle of the annulus is not a boundary edge of
a marked surface: a boundary edge is connected. -/
theorem annulus_union_notMem_edges :
    ¬ ∃ M : EdgeMarkedSurface Annulus, annulusEdge 0 1 ∪ annulusEdge 2 3 ∈ M.edges := by
  rintro ⟨M, h⟩
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 (isConnected_edge M h).isPreconnected
    (annulusEdge 0 1) (annulusEdge 2 3) (isClosed_annulusEdge 0 1) (isClosed_annulusEdge 2 3)
    Subset.rfl
    ⟨annulusPt 0, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
    ⟨annulusPt 2, Or.inr ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
  exact Set.disjoint_left.1 (disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)) hz.1 hz.2

/-- The infinitely many pairwise disjoint arcs `annulusEdgeSeq k` of a boundary circle of the
annulus are not the boundary edges of a marked surface. -/
theorem annulus_edges_ne_range :
    ¬ ∃ M : EdgeMarkedSurface Annulus, M.edges = range annulusEdgeSeq := by
  rintro ⟨M, h⟩
  exact infinite_range_of_injective injective_annulusEdgeSeq (h ▸ finite_edges M)

/-- **The boundary edges of the annulus run by increasing angle.**  The annulus with its
standard orientation and the boundary edge `annulusEdge 0 1`, parametrised by increasing angle
by `annulusEdgeParam 0 1`, is a marked surface. -/
theorem exists_annulus_param :
    ∃ M : EdgeMarkedSurface Annulus, M.edges = {annulusEdge 0 1} ∧
      M.toBoundaryEdgeSurface.orientation = annulusOrientation ∧
      ∀ a, M.toBoundaryEdgeSurface.param a = annulusEdgeParam 0 1 := by
  obtain ⟨N, ho, hp⟩ := BoundaryEdgeSurfaceSanity.exists_param_eq_annulusEdgeParam
    (t₀ := 0) (t₁ := 1) zero_lt_one (by norm_num)
  exact ⟨⟨_, N⟩, rfl, ho, hp⟩

/-- **The parametrisation by decreasing angle is not allowed.**  No marked surface on the annulus
with its standard orientation has the boundary edge `annulusEdge 0 1` parametrised by
`annulusEdgeParam 1 0`, which runs along the same arc by decreasing angle. -/
theorem annulus_param_ne_swap :
    ¬ ∃ M : EdgeMarkedSurface Annulus, M.edges = {annulusEdge 0 1} ∧
      M.toBoundaryEdgeSurface.orientation = annulusOrientation ∧
      ∀ a, M.toBoundaryEdgeSurface.param a = annulusEdgeParam 1 0 := by
  rintro ⟨⟨A, N⟩, hM, ho, hp⟩
  obtain rfl : A = {annulusEdge 0 1} := hM
  exact BoundaryEdgeSurfaceSanity.param_ne_annulusEdgeParam_swap zero_lt_one (by norm_num) N ho
    ⟨_, rfl⟩ (hp _)

/-- **Two annuli with a boundary edge on the first only.**  The disjoint union of the annulus
with the boundary edge `annulusEdge 0 1` and of the annulus without boundary edges is a marked
surface that is not unmarked and not essential: the second annulus is a connected component
without boundary edge. -/
theorem exists_twoAnnuli_left :
    ∃ M : EdgeMarkedSurface (Annulus ⊕ Annulus),
      M.edges = {Sum.inl '' annulusEdge 0 1} ∧ ¬ M.IsUnmarked ∧ ¬ M.IsEssential := by
  obtain ⟨M₁, h₁, -, hn₁⟩ := exists_puncturedMonogon
  obtain ⟨M₀, h₀, hn₀⟩ := exists_unmarked_annulus
  obtain ⟨N, hN, hu, he⟩ := exists_sum M₁ M₀
  refine ⟨N, ?_, fun h => hn₁ (hu.1 h).1, fun h => hn₀ (he.1 h).2⟩
  rw [hN, h₁, show M₀.edges = ∅ from h₀, image_singleton, image_empty, union_empty]

end Annulus

section Torus

open Manifold

/-! ### The closed torus -/

/-- **The closed torus.**  The torus carries a structure of marked surface, and every marked
surface on the torus is unmarked and not essential: a closed surface has no boundary edge. -/
theorem torus_isUnmarked :
    Nonempty (EdgeMarkedSurface TorusOverHalfSpace) ∧
      ∀ M : EdgeMarkedSurface TorusOverHalfSpace, M.IsUnmarked ∧ ¬ M.IsEssential := by
  obtain ⟨M, -⟩ := exists_isUnmarked_iff.2 TorusOverHalfSpace.isOrientable
  exact ⟨⟨M⟩, fun M => ⟨isUnmarked_of_boundaryless M,
    not_isEssential_of_isUnmarked M (isUnmarked_of_boundaryless M)⟩⟩

end Torus

section TwoDiscs

open MarkedDisc

/-! ### Two discs -/

/-- **A marked surface that is neither unmarked nor essential.**  The disjoint union of two
discs with one boundary edge, on the first disc, is a marked surface; it is not unmarked, and it
is not essential, since the second disc is a connected component without boundary edge. -/
theorem exists_twoDiscs_left :
    ∃ M : EdgeMarkedSurface (ClosedBall 2 ⊕ ClosedBall 2),
      M.edges = {Sum.inl '' edge 0 1} ∧ ¬ M.IsUnmarked ∧ ¬ M.IsEssential := by
  obtain ⟨M₁, h₁, -⟩ := exists_edge (u₀ := 0) (u₁ := 1) zero_lt_one
  obtain ⟨M₀, h₀⟩ := (exists_edges_eq_iff (S := ClosedBall 2) ∅).2
    ⟨(BoundaryEdgeSurfaceSanity.exists_subset M₁.toBoundaryEdgeSurface (empty_subset _)).choose⟩
  obtain ⟨N, hN, hu, he⟩ := exists_sum M₁ M₀
  refine ⟨N, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hN, h₁, h₀, image_singleton, image_empty, union_empty]
  · have h1 : edge 0 1 ∈ M₁.edges := h₁ ▸ mem_singleton _
    have h2 : M₁.edges = ∅ := (hu.1 h).1
    exact (h2 ▸ h1 : edge 0 1 ∈ (∅ : Set (Set (ClosedBall 2))))
  · exact not_isEssential_of_isUnmarked M₀ h₀ (he.1 h).2

/-- **Two discs with a boundary edge on each** form an essential marked surface. -/
theorem exists_twoDiscs_both :
    ∃ M : EdgeMarkedSurface (ClosedBall 2 ⊕ ClosedBall 2),
      M.edges = {Sum.inl '' edge 0 1, Sum.inr '' edge 0 1} ∧ M.IsEssential := by
  obtain ⟨M₁, h₁, -⟩ := exists_edge (u₀ := 0) (u₁ := 1) zero_lt_one
  have he₁ : M₁.IsEssential := (isEssential_iff_not_isUnmarked M₁).2 fun h =>
    (h ▸ (h₁ ▸ mem_singleton _ : edge 0 1 ∈ M₁.edges) : edge 0 1 ∈ (∅ : Set (Set _)))
  obtain ⟨N, hN, -, he⟩ := exists_sum M₁ M₁
  refine ⟨N, ?_, he.2 ⟨he₁, he₁⟩⟩
  rw [hN, h₁, image_singleton, image_singleton]
  rfl

end TwoDiscs

end Skein.EdgeMarkedSurfaceSanity

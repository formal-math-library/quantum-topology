/-
Tests for 2P-marked surfaces.
-/
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Surface.IdealTriangulationEnds
import Canon.Skein.BoundaryEdgeSurface.Sanity
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for 2P-marked surfaces

* The condition on a surface and a set of boundary edges: it fails for no edge and for a single
  edge, on a surface that is not connected, such as a disjoint union of two surfaces, and when
  a component of the boundary meets no edge; on a connected surface with a connected boundary it
  says that there are at least two edges.
* For a marked surface: a 2P-marked surface is connected and has at least two boundary edges;
  a boundary component contains a boundary edge exactly when it meets one, so the condition on
  the punctures says that no component of the boundary is unmarked; a marked surface with an
  unmarked boundary component, and a surface without boundary, are not 2P-marked.
* Triangulated surfaces: a connected marked surface the complement of whose boundary edges has
  an ideal triangulation has no inner puncture, so it is 2P-marked exactly when it has at least
  two boundary edges.
* On the closed disc: a marked disc is 2P-marked exactly when it has at least two boundary
  edges.  The bigon and the triangle are 2P-marked; the disc with one boundary edge and the disc
  with no boundary edge are not.
* On the closed annulus: the annulus with boundary edges on one of its boundary circles only is
  not 2P-marked, whatever their number, since the other boundary circle is an inner puncture.
  The punctured bigon, the annulus with two boundary edges on one boundary circle, is a
  connected marked surface with two boundary edges that is not 2P-marked; neither is the
  punctured monogon, the annulus with a single boundary edge.
* A 2P-marked surface whose boundary is not connected: with arcs of its two boundary circles
  for boundary edges, the annulus satisfies the condition exactly when each of the two circles
  carries an edge.  The annulus with one boundary edge on each boundary circle is 2P-marked,
  and so is the annulus with two edges on one circle and one on the other; the boundary of the
  annulus is not connected, and no boundary edge lies in all its components.
-/

namespace Skein.TwoPMarkedSanity

open Set Skein.BoundaryEdgeSurface Skein.BoundaryEdgeSurfaceSanity
open scoped Manifold ContDiff

/-! ### The condition on a surface and its boundary edges -/

section Edges

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A surface with at most one boundary edge does not satisfy the condition. -/
theorem not_ofEdges_of_subsingleton {A : Set (Set S)} (h : A.Subsingleton) :
    ¬ IsTwoPMarked.OfEdges A :=
  fun h' => not_subsingleton_iff.2 h'.2.1 h

/-- A surface with no boundary edge does not satisfy the condition. -/
theorem not_ofEdges_empty : ¬ IsTwoPMarked.OfEdges (∅ : Set (Set S)) :=
  not_ofEdges_of_subsingleton subsingleton_empty

/-- A surface with a single boundary edge does not satisfy the condition. -/
theorem not_ofEdges_singleton (a : Set S) : ¬ IsTwoPMarked.OfEdges ({a} : Set (Set S)) :=
  not_ofEdges_of_subsingleton subsingleton_singleton

/-- A surface that is not connected does not satisfy the condition, whatever its boundary
edges. -/
theorem not_ofEdges_of_not_connectedSpace (hS : ¬ ConnectedSpace S) (A : Set (Set S)) :
    ¬ IsTwoPMarked.OfEdges A :=
  fun h => hS h.1

/-- A disjoint union of two non-empty surfaces does not satisfy the condition, whatever its
boundary edges: it is not connected. -/
theorem not_ofEdges_sum {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [Nonempty S] [Nonempty S']
    (A : Set (Set (S ⊕ S'))) : ¬ IsTwoPMarked.OfEdges A := by
  refine not_ofEdges_of_not_connectedSpace (fun h => ?_) A
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨y⟩ := ‹Nonempty S'›
  have h1 : (range (Sum.inl : S → S ⊕ S')) = univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, mem_range_self x⟩
  have h2 : Sum.inr y ∈ range (Sum.inl : S → S ⊕ S') := h1 ▸ mem_univ _
  obtain ⟨z, hz⟩ := h2
  exact Sum.inl_ne_inr hz

/-- An inner puncture is not allowed: if a component of the boundary meets no boundary edge,
the boundary edges being non-empty sets, the condition fails. -/
theorem not_ofEdges_of_disjoint {A : Set (Set S)} (hne : ∀ a ∈ A, a.Nonempty) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (hd : ∀ a ∈ A, Disjoint a (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    ¬ IsTwoPMarked.OfEdges A := by
  intro h
  obtain ⟨a, ha, hsub⟩ := h.2.2 x hx
  obtain ⟨y, hy⟩ := hne a ha
  exact disjoint_left.1 (hd a ha) hy (hsub hy)

/-- On a connected surface whose boundary is connected, a set of subsets of the boundary
satisfies the condition exactly when it has at least two elements. -/
theorem ofEdges_iff_of_isPreconnected_boundary [ConnectedSpace S]
    (hb : IsPreconnected ((𝓡∂ 2).boundary S)) {A : Set (Set S)}
    (hA : ∀ a ∈ A, a ⊆ (𝓡∂ 2).boundary S) : IsTwoPMarked.OfEdges A ↔ A.Nontrivial := by
  refine ⟨fun h => h.2.1, fun h => ⟨inferInstance, h, fun x hx => ?_⟩⟩
  obtain ⟨a, ha⟩ := h.nonempty
  exact ⟨a, ha, by rw [hb.connectedComponentIn hx]; exact hA a ha⟩

end Edges

/-! ### Marked surfaces -/

section Marked

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- A 2P-marked surface is connected. -/
theorem connectedSpace_of_isTwoPMarked {M : BoundaryEdgeSurface S A} (h : M.IsTwoPMarked) :
    ConnectedSpace S :=
  h.1

/-- A 2P-marked surface has at least two boundary edges. -/
theorem two_le_ncard_of_isTwoPMarked {M : BoundaryEdgeSurface S A} (h : M.IsTwoPMarked) :
    2 ≤ A.ncard :=
  have := M.finite.to_subtype
  one_lt_ncard_iff_nontrivial.2 h.2.1

/-- A component of the boundary of a marked surface contains a boundary edge as soon as it meets
it: the boundary edges are connected subsets of the boundary. -/
theorem subset_connectedComponentIn_of_mem (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A)
    {x y : S} (hy : y ∈ a) (hyx : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) :
    a ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  rw [connectedComponentIn_eq hyx]
  exact (isConnected_edge M ha).isPreconnected.subset_connectedComponentIn hy
    (edge_subset_boundary M ha)

/-- The definition with a count, and with the punctures read through the marked locus: a marked
surface is 2P-marked exactly when it is connected, has at least two boundary edges, and has no
unmarked boundary component: every component of its boundary meets the union of the boundary
edges. -/
theorem isTwoPMarked_iff (M : BoundaryEdgeSurface S A) :
    M.IsTwoPMarked ↔ ConnectedSpace S ∧ 2 ≤ A.ncard ∧ ∀ x ∈ (𝓡∂ 2).boundary S,
      (⋃₀ A ∩ connectedComponentIn ((𝓡∂ 2).boundary S) x).Nonempty := by
  have := M.finite.to_subtype
  constructor
  · intro h
    refine ⟨h.1, two_le_ncard_of_isTwoPMarked h, fun x hx => ?_⟩
    obtain ⟨a, ha, hsub⟩ := h.2.2 x hx
    obtain ⟨y, hy⟩ := (isConnected_edge M ha).nonempty
    exact ⟨y, ⟨a, ha, hy⟩, hsub hy⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, one_lt_ncard_iff_nontrivial.1 h2, fun x hx => ?_⟩
    obtain ⟨y, ⟨a, ha, hy⟩, hyx⟩ := h3 x hx
    exact ⟨a, ha, subset_connectedComponentIn_of_mem M ha hy hyx⟩

/-- A marked surface with an inner puncture, a component of the boundary that meets no boundary
edge, is not 2P-marked. -/
theorem not_isTwoPMarked_of_disjoint (M : BoundaryEdgeSurface S A) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (hd : Disjoint (⋃₀ A) (connectedComponentIn ((𝓡∂ 2).boundary S) x)) : ¬ M.IsTwoPMarked :=
  not_ofEdges_of_disjoint (fun _ ha => (isConnected_edge M ha).nonempty) hx
    fun _ ha => hd.mono_left (subset_sUnion_of_mem ha)

/-- A marked surface without boundary is not 2P-marked: it has no boundary edge. -/
theorem not_isTwoPMarked_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S]
    (M : BoundaryEdgeSurface S A) : ¬ M.IsTwoPMarked := by
  have h : A = ∅ := eq_empty_of_boundaryless M
  subst h
  exact not_ofEdges_empty

/-- A marked surface that is connected and whose boundary is connected is 2P-marked exactly when
it has at least two boundary edges. -/
theorem isTwoPMarked_iff_of_isPreconnected_boundary [ConnectedSpace S]
    (hb : IsPreconnected ((𝓡∂ 2).boundary S)) (M : BoundaryEdgeSurface S A) :
    M.IsTwoPMarked ↔ 2 ≤ A.ncard := by
  have := M.finite.to_subtype
  exact (ofEdges_iff_of_isPreconnected_boundary hb fun _ ha => edge_subset_boundary M ha).trans
    one_lt_ncard_iff_nontrivial.symm

/-- A triangulated marked surface has no inner puncture: if the complement of the boundary edges
of a connected marked surface has an ideal triangulation, every component of the boundary
contains a boundary edge, and the surface is 2P-marked exactly when it has at least two boundary
edges. -/
theorem isTwoPMarked_iff_of_idealTriangulation [ConnectedSpace S] (M : BoundaryEdgeSurface S A)
    {U : TopologicalSpace.Opens S} (hU : (U : Set S)ᶜ = ⋃₀ A) {F E : Type*}
    (T : Surface.IdealTriangulation U F E) : M.IsTwoPMarked ↔ 2 ≤ A.ncard := by
  rw [isTwoPMarked_iff]
  refine ⟨fun h => h.2.1, fun h => ⟨inferInstance, h, fun x hx => ?_⟩⟩
  rw [← hU, inter_comm]
  exact T.connectedComponentIn_boundary_inter_compl_nonempty hx

end Marked

/-! ### The closed disc -/

section Disc

open Manifold MarkedDisc

/-- The boundary circle of the closed disc is connected. -/
theorem isPreconnected_boundary_disc : IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
  rw [ClosedBall.boundary_eq]
  have h1 : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 1
  have h2 : ClosedBall.val '' {x : ClosedBall 2 | ‖x.val‖ = 1} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨ClosedBall.mk y hy.le, by rw [mem_ofPred_eq, ClosedBall.val_mk]; exact hy,
        ClosedBall.val_mk y hy.le⟩
  exact ClosedBall.isEmbedding_val.isInducing.isPreconnected_image.1 (h2 ▸ h1)

/-- A marked disc is 2P-marked exactly when it has at least two boundary edges: the disc is
connected and its boundary is one circle, so it has no inner puncture as soon as it has a
boundary edge. -/
theorem isTwoPMarked_disc_iff {A : Set (Set (ClosedBall 2))}
    (M : BoundaryEdgeSurface (ClosedBall 2) A) : M.IsTwoPMarked ↔ 2 ≤ A.ncard :=
  isTwoPMarked_iff_of_isPreconnected_boundary isPreconnected_boundary_disc M

/-- The disc with `n` boundary edges is 2P-marked exactly when `n ≥ 2`: the bigon, the triangle
and the polygons with more sides are 2P-marked; the disc with one boundary edge and the disc
with no boundary edge are not. -/
theorem isTwoPMarked_disc_image_iff (n : ℕ)
    (M : BoundaryEdgeSurface (ClosedBall 2) (discEdge '' Iio n)) : M.IsTwoPMarked ↔ 2 ≤ n := by
  rw [isTwoPMarked_disc_iff, ncard_image_discEdge]

/-- The bigon, the disc with two boundary edges, is a 2P-marked surface. -/
theorem exists_isTwoPMarked_bigon :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {discEdge 0, discEdge 1}, M.IsTwoPMarked := by
  obtain ⟨M⟩ := nonempty_bigon
  refine ⟨M, (isTwoPMarked_disc_iff M).2 ?_⟩
  rw [ncard_pair (injective_discEdge.ne zero_ne_one)]

/-- The disc with one boundary edge is a marked surface that is not 2P-marked. -/
theorem exists_not_isTwoPMarked_monogon :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {discEdge 0}, ¬ M.IsTwoPMarked := by
  have h : ({discEdge 0} : Set (Set (ClosedBall 2))) = discEdge '' Iio 1 := by
    ext a
    simp
  obtain ⟨M⟩ := h ▸ nonempty_disc 1
  exact ⟨M, not_ofEdges_singleton _⟩

end Disc

/-! ### The closed annulus -/

section Annulus

open Surface.CutExamples

/-- The closed annulus is connected. -/
theorem connectedSpace_annulus : ConnectedSpace Annulus :=
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).surjective.connectedSpace
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous

/-- The annulus with boundary edges on one of its boundary circles only does not satisfy the
condition, whatever the number of the edges: the other boundary circle, `circle × {1}`, is a
component of the boundary that contains no boundary edge, an inner puncture. -/
theorem not_ofEdges_annulus {A : Set (Set Annulus)}
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ ≤ t₁ ∧ a = annulusEdge t₀ t₁) :
    ¬ IsTwoPMarked.OfEdges A := by
  intro h
  let e : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Annulus := Manifold.ModelChange.homeomorph _ _ _
  let f : Annulus → ℝ := fun p => ((e.symm p).2 : ℝ)
  have hf : Continuous f :=
    continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  have hbd : ∀ z ∈ (𝓡∂ 2).boundary Annulus, f z = 0 ∨ f z = 1 := by
    intro z hz
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hz
    obtain ⟨⟨c, s⟩, ⟨-, hs⟩, rfl⟩ := hz
    rcases hs with hs | hs
    · exact Or.inl (congrArg Subtype.val hs)
    · exact Or.inr (congrArg Subtype.val hs)
  let q : Annulus := e ((1 : Circle), ⊤)
  have hq : q ∈ (𝓡∂ 2).boundary Annulus := by
    rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
      ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨((1 : Circle), (⊤ : Set.Icc (0 : ℝ) 1)), ⟨mem_univ _, Or.inr rfl⟩, rfl⟩
  obtain ⟨a, ha, hsub⟩ := h.2.2 q hq
  obtain ⟨t₀, t₁, ht, rfl⟩ := hA a ha
  have hp : annulusPt t₀ ∈ connectedComponentIn ((𝓡∂ 2).boundary Annulus) q :=
    hsub ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩
  have hC := isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary Annulus) (x := q)
  obtain ⟨z, hz, hz2⟩ := hC.intermediate_value hp (mem_connectedComponentIn hq)
    hf.continuousOn (show (1 / 2 : ℝ) ∈ Icc (f (annulusPt t₀)) (f q) from
      ⟨by change (0 : ℝ) ≤ 1 / 2; norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩)
  rcases hbd z (connectedComponentIn_subset _ _ hz) with h0 | h1
  · rw [h0] at hz2
    norm_num at hz2
  · rw [h1] at hz2
    norm_num at hz2

/-- The punctured bigon: the annulus with two boundary edges on one of its boundary circles is a
connected marked surface with two boundary edges, and it is not 2P-marked, since its other
boundary circle is an inner puncture. -/
theorem exists_not_isTwoPMarked_puncturedBigon :
    ConnectedSpace Annulus ∧
      ({annulusEdge 0 1, annulusEdge 2 3} : Set (Set Annulus)).ncard = 2 ∧
      ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}, ¬ M.IsTwoPMarked := by
  have hne : annulusEdge 0 1 ≠ annulusEdge 2 3 := by
    intro h
    have hd : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
      disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
    rw [h, disjoint_self] at hd
    have hm : annulusPt 2 ∈ annulusEdge 2 3 := ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩
    rw [hd] at hm
    exact hm
  obtain ⟨M⟩ := nonempty_annulus_pair
  refine ⟨connectedSpace_annulus, ncard_pair hne, M, not_ofEdges_annulus ?_⟩
  rintro a (rfl | rfl)
  · exact ⟨0, 1, zero_le_one, rfl⟩
  · exact ⟨2, 3, by norm_num, rfl⟩

/-- The punctured monogon, the annulus with a single boundary edge, is a marked surface that is
not 2P-marked. -/
theorem exists_not_isTwoPMarked_puncturedMonogon :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}, ¬ M.IsTwoPMarked := by
  obtain ⟨M, -⟩ := exists_of_forall_annulusEdge (A := {annulusEdge 0 1}) (finite_singleton _)
    (fun a ha => ⟨0, 1, zero_lt_one, by norm_num, ha⟩) (pairwiseDisjoint_singleton _ _)
  exact ⟨M, not_ofEdges_singleton _⟩

/-! ### A 2P-marked annulus: boundary edges on both boundary circles -/

/-- An arc of the circle `circle × {0}` is not an arc of the circle `circle × {1}`. -/
theorem annulusEdge_ne_annulusTopEdge {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (t₂ t₃ : ℝ) :
    annulusEdge t₀ t₁ ≠ annulusTopEdge t₂ t₃ := by
  intro h'
  have hd := disjoint_annulusEdge_annulusTopEdge t₀ t₁ t₂ t₃
  rw [← h', disjoint_self] at hd
  have hm : annulusPt t₀ ∈ annulusEdge t₀ t₁ := ⟨t₀, ⟨le_rfl, h⟩, rfl⟩
  rw [hd] at hm
  exact hm

/-- On the annulus, with arcs of its two boundary circles for boundary edges, the condition
holds exactly when each of the two boundary circles carries an edge: the two circles are the
components of the boundary, and two edges on different circles are different. -/
theorem ofEdges_annulus_iff {A : Set (Set Annulus)}
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ ≤ t₁ ∧ (a = annulusEdge t₀ t₁ ∨ a = annulusTopEdge t₀ t₁)) :
    IsTwoPMarked.OfEdges A ↔
      (∃ t₀ t₁ : ℝ, t₀ ≤ t₁ ∧ annulusEdge t₀ t₁ ∈ A) ∧
        ∃ t₀ t₁ : ℝ, t₀ ≤ t₁ ∧ annulusTopEdge t₀ t₁ ∈ A := by
  constructor
  · intro h
    constructor
    · obtain ⟨a, ha, hsub⟩ := h.2.2 (annulusPt 0) (annulusPt_mem_boundary 0)
      obtain ⟨t₀, t₁, ht, rfl | rfl⟩ := hA a ha
      · exact ⟨t₀, t₁, ht, ha⟩
      · rw [connectedComponentIn_boundary_annulusPt] at hsub
        obtain ⟨u, hu⟩ := hsub ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩
        exact absurd hu.symm (annulusTopPt_ne_annulusPt t₀ u)
    · obtain ⟨a, ha, hsub⟩ := h.2.2 (annulusTopPt 0) (annulusTopPt_mem_boundary 0)
      obtain ⟨t₀, t₁, ht, rfl | rfl⟩ := hA a ha
      · rw [connectedComponentIn_boundary_annulusTopPt] at hsub
        obtain ⟨u, hu⟩ := hsub ⟨t₀, ⟨le_rfl, ht⟩, rfl⟩
        exact absurd hu (annulusTopPt_ne_annulusPt u t₀)
      · exact ⟨t₀, t₁, ht, ha⟩
  · rintro ⟨⟨t₀, t₁, ht, ha⟩, t₂, t₃, -, hb⟩
    refine ⟨connectedSpace_annulus, ⟨_, ha, _, hb, annulusEdge_ne_annulusTopEdge ht t₂ t₃⟩,
      fun x hx => ?_⟩
    rw [boundary_annulus_eq] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨_, ha, ?_⟩
      rw [connectedComponentIn_boundary_annulusPt]
      exact image_subset_range _ _
    · refine ⟨_, hb, ?_⟩
      rw [connectedComponentIn_boundary_annulusTopPt]
      exact image_subset_range _ _

/-- A finite set of pairwise disjoint arcs of the two boundary circles of the closed annulus,
each with angles `t₀ < t₁ ≤ t₀ + 1`, is the set of boundary edges of a marked surface on the
annulus with its standard orientation.  The arcs of the circle `circle × {0}` are parametrised
by increasing angle and those of the circle `circle × {1}` by decreasing angle, as the
orientation of the boundary requires. -/
theorem exists_of_forall_annulusEdge_or_annulusTopEdge {A : Set (Set Annulus)} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧
      (a = annulusEdge t₀ t₁ ∨ a = annulusTopEdge t₀ t₁))
    (hd : A.PairwiseDisjoint id) :
    ∃ M : BoundaryEdgeSurface Annulus A, M.orientation = annulusOrientation := by
  have key : ∀ a : A, ∃ φ : unitInterval → Annulus, range φ = a ∧
      ∃ ψ : EuclideanHalfSpace 2 → Annulus, IsOrientedHalfDisc annulusOrientation ψ ∧
        ∀ t : unitInterval, φ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
    intro a
    obtain ⟨t₀, t₁, hlt, hle, h | h⟩ := hA a.1 a.2
    · exact ⟨annulusEdgeParam t₀ t₁, (range_annulusEdgeParam hlt).trans h.symm,
        exists_isOrientedHalfDisc_annulusEdgeParam hlt hle⟩
    · exact ⟨annulusTopEdgeParam t₀ t₁, (range_annulusTopEdgeParam hlt).trans h.symm,
        exists_isOrientedHalfDisc_annulusTopEdgeParam hlt hle⟩
  choose φ hφ hψ using key
  exact ⟨⟨annulusOrientation, hfin, φ, hφ, hψ, hd⟩, rfl⟩

/-- **A 2P-marked surface whose boundary is not connected.**  The annulus with one boundary
edge on each of its two boundary circles is a 2P-marked surface: it is connected, it has two
boundary edges, and each of the two components of its boundary contains one of them.  Its
boundary is not connected, and neither of the two boundary edges lies in all the components of
the boundary. -/
theorem exists_isTwoPMarked_annulus :
    ¬ IsPreconnected ((𝓡∂ 2).boundary Annulus) ∧
      ({annulusEdge 0 1, annulusTopEdge 0 1} : Set (Set Annulus)).ncard = 2 ∧
      ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1},
        M.IsTwoPMarked := by
  have hA : ∀ a ∈ ({annulusEdge 0 1, annulusTopEdge 0 1} : Set (Set Annulus)),
      ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧ (a = annulusEdge t₀ t₁ ∨ a = annulusTopEdge t₀ t₁) := by
    rintro a (rfl | rfl)
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inl rfl⟩
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inr rfl⟩
  have hdis : ({annulusEdge 0 1, annulusTopEdge 0 1} : Set (Set Annulus)).PairwiseDisjoint id := by
    have h : Disjoint (annulusEdge 0 1) (annulusTopEdge 0 1) :=
      disjoint_annulusEdge_annulusTopEdge 0 1 0 1
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab
  obtain ⟨M, -⟩ := exists_of_forall_annulusEdge_or_annulusTopEdge ((finite_singleton _).insert _)
    hA hdis
  refine ⟨not_isPreconnected_boundary_annulus,
    ncard_pair (annulusEdge_ne_annulusTopEdge zero_le_one 0 1), M, (ofEdges_annulus_iff ?_).2
      ⟨⟨0, 1, zero_le_one, mem_insert _ _⟩, 0, 1, zero_le_one, mem_insert_of_mem _ rfl⟩⟩
  intro a ha
  obtain ⟨t₀, t₁, hlt, -, h⟩ := hA a ha
  exact ⟨t₀, t₁, hlt.le, h⟩

/-- No boundary edge of the annulus lies in all the components of its boundary: the reading of
the condition on the punctures that asks for one boundary edge contained in every component of
the boundary fails on the 2P-marked annulus. -/
theorem not_exists_forall_subset_connectedComponentIn_annulus :
    ¬ ∃ a ∈ ({annulusEdge 0 1, annulusTopEdge 0 1} : Set (Set Annulus)),
      ∀ x ∈ (𝓡∂ 2).boundary Annulus,
        a ⊆ connectedComponentIn ((𝓡∂ 2).boundary Annulus) x := by
  rintro ⟨a, rfl | rfl, h⟩
  · have h1 := h (annulusTopPt 0) (annulusTopPt_mem_boundary 0)
    rw [connectedComponentIn_boundary_annulusTopPt] at h1
    obtain ⟨u, hu⟩ := h1 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact annulusTopPt_ne_annulusPt u 0 hu
  · have h1 := h (annulusPt 0) (annulusPt_mem_boundary 0)
    rw [connectedComponentIn_boundary_annulusPt] at h1
    obtain ⟨u, hu⟩ := h1 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact annulusTopPt_ne_annulusPt 0 u hu.symm

/-- The annulus with two boundary edges on one boundary circle and one on the other is a
2P-marked surface with three boundary edges; without the edge on the second circle it is the
punctured bigon, which is not 2P-marked. -/
theorem exists_isTwoPMarked_annulus_three :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3, annulusTopEdge 0 1},
      M.IsTwoPMarked := by
  have hA : ∀ a ∈ ({annulusEdge 0 1, annulusEdge 2 3, annulusTopEdge 0 1} : Set (Set Annulus)),
      ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧ (a = annulusEdge t₀ t₁ ∨ a = annulusTopEdge t₀ t₁) := by
    rintro a (rfl | rfl | rfl)
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inl rfl⟩
    · exact ⟨2, 3, by norm_num, by norm_num, Or.inl rfl⟩
    · exact ⟨0, 1, zero_lt_one, by norm_num, Or.inr rfl⟩
  have hdis : ({annulusEdge 0 1, annulusEdge 2 3, annulusTopEdge 0 1} :
      Set (Set Annulus)).PairwiseDisjoint id := by
    have h1 : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
      disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
    have h2 : Disjoint (annulusEdge 0 1) (annulusTopEdge 0 1) :=
      disjoint_annulusEdge_annulusTopEdge 0 1 0 1
    have h3 : Disjoint (annulusEdge 2 3) (annulusTopEdge 0 1) :=
      disjoint_annulusEdge_annulusTopEdge 2 3 0 1
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · exact h1.symm
    · exact absurd rfl hab
    · exact h3
    · exact h2.symm
    · exact h3.symm
    · exact absurd rfl hab
  obtain ⟨M, -⟩ := exists_of_forall_annulusEdge_or_annulusTopEdge
    (((finite_singleton _).insert _).insert _) hA hdis
  refine ⟨M, (ofEdges_annulus_iff ?_).2 ⟨⟨0, 1, zero_le_one, mem_insert _ _⟩, 0, 1, zero_le_one,
    mem_insert_of_mem _ (mem_insert_of_mem _ rfl)⟩⟩
  intro a ha
  obtain ⟨t₀, t₁, hlt, -, h⟩ := hA a ha
  exact ⟨t₀, t₁, hlt.le, h⟩

/-- The annulus with boundary edges on the circle `circle × {1}` only does not satisfy the
condition either: then the circle `circle × {0}` is an inner puncture. -/
theorem not_ofEdges_annulus_top {A : Set (Set Annulus)}
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ ≤ t₁ ∧ a = annulusTopEdge t₀ t₁) :
    ¬ IsTwoPMarked.OfEdges A := by
  intro h
  obtain ⟨⟨t₀, t₁, ht, ha⟩, -⟩ := (ofEdges_annulus_iff fun a ha => by
    obtain ⟨t₀, t₁, ht, h⟩ := hA a ha
    exact ⟨t₀, t₁, ht, Or.inr h⟩).1 h
  obtain ⟨t₂, t₃, -, h'⟩ := hA _ ha
  exact annulusEdge_ne_annulusTopEdge ht t₂ t₃ h'

end Annulus

end Skein.TwoPMarkedSanity

/-
Tests for marked surfaces with boundary edges.
-/
import Canon.Skein.BoundaryEdgeSurface
import Canon.Skein.MarkedSurface
import Canon.Lemmas.Skein.AnnulusBoundaryCharts
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Skein.BoundaryEdgeSurface.Witnesses.DiscCharts
import Canon.Skein.BoundaryEdgeSurface.Witnesses.DiscCircle

/-!
# Tests for marked surfaces with boundary edges

General properties of `Skein.BoundaryEdgeSurface`, and examples on the closed unit disc and on
the closed annulus.

* The orientation and the parametrisations of the boundary edges are the only data.  Each
  parametrisation is a topological embedding of the closed unit interval into the boundary, so
  that the boundary edges are finitely many disjoint arcs in the boundary: each is compact,
  connected and infinite, and has a point whose removal disconnects it; their union is closed
  and avoids the interior, and the boundary edges are the connected components of their union.
  Boundary edges may be forgotten; a surface without boundary has none, and the surface with no
  boundary edge is a marked surface exactly when it is orientable.
* The orientation determines the direction of each boundary edge: two structures of marked
  surface with the same boundary edges and the same orientation parametrise each edge by
  parametrisations that differ by an increasing change of parameter, and the reversed
  parametrisation of a boundary edge is not allowed.
* One point chosen on each boundary edge gives a marked surface in the sense of Muller, with
  marked points on the boundary.
* On the closed unit disc with its standard orientation, finitely many disjoint arcs of the
  boundary circle, each parametrised counterclockwise, are boundary edges: the disc with no
  boundary edge, with one, with two (the bigon) and with three (the triangle) are marked
  surfaces.
* The parametrisations follow the direction of the boundary: on the disc with its standard
  orientation every parametrisation of a boundary edge runs counterclockwise, from one end point
  of the arc to the other, and the clockwise parametrisation of an arc is not allowed.
* Two overlapping arcs, two arcs with a common end point, a diameter, a point, the union of two
  arcs, the whole boundary circle and infinitely many arcs are not sets of boundary edges.
* On the closed annulus with its standard orientation, finitely many disjoint short arcs of one
  boundary circle, parametrised by increasing angle, are boundary edges, with no boundary edge
  on the other boundary circle; the parametrisation of an arc by decreasing angle is not
  allowed.  Two arcs with a common end point, a point, the union of two arcs and infinitely
  many arcs are not sets of boundary edges.
-/

namespace Skein.BoundaryEdgeSurfaceSanity

open Set
open scoped Manifold ContDiff

section General

open HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- Two structures of marked surface on the same surface with the same boundary edges are equal
as soon as they have the same orientation and the same parametrisations of the boundary edges:
these are the only data. -/
theorem eq_of_orientation_eq_of_param_eq {M M' : BoundaryEdgeSurface S A}
    (h : M.orientation = M'.orientation) (hp : M.param = M'.param) : M = M' := by
  cases M
  cases M'
  simp only [BoundaryEdgeSurface.mk.injEq]
  exact ⟨h, hp⟩

/-- The parametrisation of a boundary edge takes its values in that edge. -/
theorem param_mem (M : BoundaryEdgeSurface S A) (a : A) (t : unitInterval) :
    M.param a t ∈ a.1 := by
  rw [← M.range_param a]
  exact mem_range_self t

/-- The parametrisation of a boundary edge takes its values in the boundary of the surface. -/
theorem param_mem_boundary (M : BoundaryEdgeSurface S A) (a : A) (t : unitInterval) :
    M.param a t ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨ψ, hψ, h⟩ := M.isOrientedEmbedding_param a
  rw [h t]
  exact (hψ.2.2.2 _).2 (bpt_val_zero _)

/-- The parametrisation of a boundary edge is a topological embedding of the closed unit
interval. -/
theorem isEmbedding_param (M : BoundaryEdgeSurface S A) (a : A) :
    Topology.IsEmbedding (M.param a) := by
  obtain ⟨ψ, hψ, h⟩ := M.isOrientedEmbedding_param a
  have he : M.param a = fun t : unitInterval => ψ (bpt (-(t : ℝ))) := funext h
  have hc : Continuous (M.param a) := by
    rw [he]
    exact hψ.1.continuous.comp (continuous_bpt.comp continuous_subtype_val.neg)
  refine (hc.isClosedEmbedding fun t t' e => ?_).isEmbedding
  rw [he] at e
  have hm : ∀ s : unitInterval, bpt (-(s : ℝ)) ∈ standardHalfDisc := fun s =>
    bpt_mem_standardHalfDisc (by rw [abs_neg, abs_of_nonneg s.2.1]; linarith [s.2.2])
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) (hψ.2.2.1 (hm t) (hm t') e)
  simp only [bpt_val_one] at h1
  exact Subtype.ext (neg_injective h1)

/-- A boundary edge is an arc: the image of a topological embedding of the closed unit
interval. -/
theorem exists_isEmbedding_range_eq (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) :
    ∃ γ : unitInterval → S, Topology.IsEmbedding γ ∧ range γ = a :=
  ⟨M.param ⟨a, ha⟩, isEmbedding_param M _, M.range_param _⟩

/-- A boundary edge lies in the boundary of the surface. -/
theorem edge_subset_boundary (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) :
    a ⊆ (𝓡∂ 2).boundary S := by
  have h : range (M.param ⟨a, ha⟩) = a := M.range_param ⟨a, ha⟩
  rw [← h]
  rintro _ ⟨t, rfl⟩
  exact param_mem_boundary M _ t

/-- A boundary edge is compact. -/
theorem isCompact_edge (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) : IsCompact a := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isEmbedding_range_eq M ha
  exact isCompact_range hγ.continuous

/-- A boundary edge is closed. -/
theorem isClosed_edge (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) : IsClosed a :=
  (isCompact_edge M ha).isClosed

/-- A boundary edge is connected. -/
theorem isConnected_edge (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) :
    IsConnected a := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isEmbedding_range_eq M ha
  exact isConnected_range hγ.continuous

/-- A boundary edge has infinitely many points. -/
theorem infinite_edge (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) : a.Infinite := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isEmbedding_range_eq M ha
  have : Infinite unitInterval := infinite_coe_iff.2 (Icc_infinite zero_lt_one)
  exact infinite_range_of_injective hγ.injective

/-- A boundary edge has a point whose removal disconnects it: an inner point of the arc.  A
circle has no such point, so a boundary edge is not a circle. -/
theorem exists_not_isPreconnected_diff (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A) :
    ∃ x ∈ a, ¬ IsPreconnected (a \ {x}) := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isEmbedding_range_eq M ha
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨γ m, mem_range_self m, fun hpre => ?_⟩
  have himg : range γ \ {γ m} = γ '' {m}ᶜ := by
    rw [image_compl_eq_range_sdiff_image hγ.injective, image_singleton]
  rw [himg, hγ.isInducing.isPreconnected_image] at hpre
  have h2 := (hpre.image _ continuous_subtype_val.continuousOn).ordConnected
  have h0 : (0 : ℝ) ∈ Subtype.val '' ({m}ᶜ : Set unitInterval) :=
    ⟨0, fun h => by have := congrArg Subtype.val h; norm_num [m] at this, rfl⟩
  have h1 : (1 : ℝ) ∈ Subtype.val '' ({m}ᶜ : Set unitInterval) :=
    ⟨1, fun h => by have := congrArg Subtype.val h; norm_num [m] at this, rfl⟩
  obtain ⟨t, ht, e⟩ := h2.out h0 h1 (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  exact ht (Subtype.ext e)

/-- **The parametrisations of an arc.**  Every embedding of the closed unit interval onto a
boundary edge differs from the parametrisation of the edge by a homeomorphism of the interval,
which is increasing or decreasing: up to changes of parameter, the arc has one parametrisation
in each of its two directions. -/
theorem exists_homeomorph_of_range_eq (M : BoundaryEdgeSurface S A) (a : A)
    {γ : unitInterval → S} (hγ : Topology.IsEmbedding γ) (h : range γ = a) :
    ∃ φ : unitInterval ≃ₜ unitInterval, γ = M.param a ∘ φ ∧ (StrictMono φ ∨ StrictAnti φ) := by
  have hp := isEmbedding_param M a
  have h' : range γ = range (M.param a) := h.trans (M.range_param a).symm
  let φ : unitInterval ≃ₜ unitInterval :=
    hγ.toHomeomorph.trans ((Homeomorph.setCongr h').trans hp.toHomeomorph.symm)
  refine ⟨φ, funext fun t => ?_, φ.continuous.strictMono_of_inj_boundedOrder' φ.injective⟩
  have h3 : hp.toHomeomorph (φ t) = Homeomorph.setCongr h' (hγ.toHomeomorph t) :=
    hp.toHomeomorph.apply_symm_apply _
  exact (congrArg Subtype.val h3).symm

/-- **The orientation determines the direction of the boundary edges.**  Two structures of
marked surface with the same boundary edges and the same orientation parametrise each boundary
edge in the same direction: the two parametrisations of the edge differ by an increasing
homeomorphism of the unit interval. -/
theorem exists_strictMono_param_eq (M M' : BoundaryEdgeSurface S A)
    (h : M.orientation = M'.orientation) (a : A) :
    ∃ φ : unitInterval ≃ₜ unitInterval, StrictMono φ ∧ M'.param a = M.param a ∘ φ := by
  obtain ⟨φ, hφ, -⟩ :=
    exists_homeomorph_of_range_eq M a (isEmbedding_param M' a) (M'.range_param a)
  obtain ⟨ψ, hψ, hp⟩ := M.isOrientedEmbedding_param a
  obtain ⟨ψ', hψ', hp'⟩ := M'.isOrientedEmbedding_param a
  rw [← h] at hψ'
  refine ⟨φ, BoundaryDirection.strictMono_of_forall_eq hψ hψ' fun t => ?_, hφ⟩
  exact ((hp' t).symm.trans (congrFun hφ t)).trans (hp (φ t))

/-- **The reversed parametrisation is not allowed.**  If `γ` is the parametrisation of a
boundary edge of a marked surface, then the reversed parametrisation `t ↦ γ (1 - t)` of the same
arc is not the parametrisation of this edge for any structure of marked surface with the same
orientation. -/
theorem param_ne_param_comp_symm (M M' : BoundaryEdgeSurface S A)
    (h : M.orientation = M'.orientation) (a : A) :
    M'.param a ≠ M.param a ∘ unitInterval.symm := by
  intro he
  obtain ⟨φ, hφ, hp⟩ := exists_strictMono_param_eq M M' h a
  have hinj := (isEmbedding_param M a).injective
  have hφs : ∀ t, φ t = unitInterval.symm t := fun t =>
    hinj ((congrFun hp t).symm.trans (congrFun he t))
  have h01 := hφ (show (0 : unitInterval) < 1 from zero_lt_one)
  rw [hφs 0, hφs 1, unitInterval.symm_zero, unitInterval.symm_one] at h01
  exact absurd h01 (not_lt.2 zero_le_one)

/-- The union of the boundary edges is closed. -/
theorem isClosed_sUnion (M : BoundaryEdgeSurface S A) : IsClosed (⋃₀ A) := by
  rw [sUnion_eq_biUnion]
  exact M.finite.isClosed_biUnion fun a ha => isClosed_edge M ha

/-- The union of the boundary edges lies in the boundary of the surface. -/
theorem sUnion_subset_boundary (M : BoundaryEdgeSurface S A) : ⋃₀ A ⊆ (𝓡∂ 2).boundary S :=
  sUnion_subset fun _ ha => edge_subset_boundary M ha

/-- The boundary edges avoid the interior of the surface. -/
theorem disjoint_interior (M : BoundaryEdgeSurface S A) :
    Disjoint (⋃₀ A) ((𝓡∂ 2).interior S) :=
  Set.disjoint_left.2 fun x hx =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 (sUnion_subset_boundary M hx)

/-- **The boundary edges are the connected components of their union.**  The connected
component of a point of a boundary edge `a` in the union of all the boundary edges is `a`. -/
theorem connectedComponentIn_sUnion (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A)
    {x : S} (hx : x ∈ a) : connectedComponentIn (⋃₀ A) x = a := by
  refine Subset.antisymm (fun y hy => ?_)
    ((isConnected_edge M ha).isPreconnected.subset_connectedComponentIn hx
      (subset_sUnion_of_mem ha))
  have hfin : (A \ {a}).Finite := M.finite.subset sdiff_subset
  have hb : IsClosed (⋃₀ (A \ {a})) := by
    rw [sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion fun b hb => isClosed_edge M hb.1
  have hdisj : a ∩ ⋃₀ (A \ {a}) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hza, b, ⟨hbA, hba⟩, hzb⟩
    exact Set.disjoint_left.1 (M.pairwiseDisjoint ha hbA (Ne.symm hba)) hza hzb
  have hsub : connectedComponentIn (⋃₀ A) x ⊆ a ∪ ⋃₀ (A \ {a}) := by
    intro z hz
    obtain ⟨b, hbA, hzb⟩ := connectedComponentIn_subset _ _ hz
    by_cases hba : b = a
    · exact Or.inl (hba ▸ hzb)
    · exact Or.inr ⟨b, ⟨hbA, hba⟩, hzb⟩
  have hxc : x ∈ connectedComponentIn (⋃₀ A) x :=
    mem_connectedComponentIn (subset_sUnion_of_mem ha hx)
  rcases hsub hy with h | h
  · exact h
  · obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn a
      (⋃₀ (A \ {a})) (isClosed_edge M ha) hb hsub ⟨x, hxc, hx⟩ ⟨y, hy, h⟩
    rw [hdisj] at hz
    exact absurd hz (notMem_empty z)

/-- Forgetting some of the boundary edges gives a marked surface with the same orientation and
the same parametrisations of the remaining boundary edges. -/
theorem exists_subset (M : BoundaryEdgeSurface S A) {A' : Set (Set S)} (h : A' ⊆ A) :
    ∃ M' : BoundaryEdgeSurface S A', M'.orientation = M.orientation ∧
      ∀ a : A', M'.param a = M.param ⟨a.1, h a.2⟩ :=
  ⟨⟨M.orientation, M.finite.subset h, fun a => M.param ⟨a.1, h a.2⟩,
    fun a => M.range_param ⟨a.1, h a.2⟩, fun a => M.isOrientedEmbedding_param ⟨a.1, h a.2⟩,
    M.pairwiseDisjoint.subset h⟩, rfl, fun _ => rfl⟩

/-- The surface with no boundary edge is a marked surface exactly when it is orientable. -/
theorem nonempty_empty_iff :
    Nonempty (BoundaryEdgeSurface S ∅) ↔ Manifold.IsOrientableB (𝓡∂ 2) S :=
  ⟨fun ⟨M⟩ => ⟨M.orientation⟩, fun ⟨o⟩ => ⟨⟨o, finite_empty, fun a => absurd a.2 (notMem_empty _),
    fun a => absurd a.2 (notMem_empty _), fun a => absurd a.2 (notMem_empty _),
    pairwiseDisjoint_empty⟩⟩⟩

/-- A surface without boundary has no boundary edge. -/
theorem eq_empty_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] (M : BoundaryEdgeSurface S A) :
    A = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨x, hx⟩ := (isConnected_edge M ha).nonempty
  have h := edge_subset_boundary M ha hx
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

/-- Infinitely many arcs are not the boundary edges of a marked surface. -/
theorem isEmpty_of_infinite (h : A.Infinite) : IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => h M.finite⟩

/-- Two different arcs with a common point are not both boundary edges of a marked surface. -/
theorem isEmpty_of_inter_nonempty {a b : Set S} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h : (a ∩ b).Nonempty) : IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => Set.not_disjoint_iff_nonempty_inter.2 h (M.pairwiseDisjoint ha hb hab)⟩

/-- A set with a point in the interior of the surface is not a boundary edge. -/
theorem isEmpty_of_isInteriorPoint {a : Set S} (ha : a ∈ A) {x : S} (hx : x ∈ a)
    (hi : (𝓡∂ 2).IsInteriorPoint x) : IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 (edge_subset_boundary M ha hx) hi⟩

/-- The empty set and a single point are not boundary edges. -/
theorem isEmpty_of_subsingleton {a : Set S} (ha : a ∈ A) (h : a.Subsingleton) :
    IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => infinite_edge M ha h.finite⟩

/-- A set that is not connected, such as the union of two disjoint arcs, is not a boundary
edge. -/
theorem isEmpty_of_not_isConnected {a : Set S} (ha : a ∈ A) (h : ¬ IsConnected a) :
    IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => h (isConnected_edge M ha)⟩

/-- A connected set that stays connected when any one of its points is removed, such as a
circle, is not a boundary edge. -/
theorem isEmpty_of_forall_isPreconnected_diff {a : Set S} (ha : a ∈ A)
    (h : ∀ x ∈ a, IsPreconnected (a \ {x})) : IsEmpty (BoundaryEdgeSurface S A) :=
  ⟨fun M => by
    obtain ⟨x, hx, hn⟩ := exists_not_isPreconnected_diff M ha
    exact hn (h x hx)⟩

/-- **Marked points on the boundary edges.**  A set of points of the boundary edges with at
most one point on each boundary edge is the set of marked points of a marked surface in the
sense of Muller, with the same orientation: a boundary edge plays the part of a marked point. -/
theorem exists_markedSurface [SecondCountableTopology S] (M : BoundaryEdgeSurface S A)
    {B : Set S} (hB : B ⊆ ⋃₀ A) (h1 : ∀ a ∈ A, (B ∩ a).Subsingleton) :
    ∃ M' : MarkedSurface S B, M'.orientation = M.orientation := by
  have hfin : B.Finite := by
    refine (M.finite.biUnion fun a ha => (h1 a ha).finite).subset fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := hB hx
    exact mem_biUnion ha ⟨hx, hxa⟩
  exact ⟨⟨M.orientation, hfin, hB.trans (sUnion_subset_boundary M)⟩, rfl⟩

end General

section Disc

open Manifold DiscCircle MarkedDisc HalfPlaneBoundary

/-! ### The disc with `n` boundary edges -/

/-- A finite set of pairwise disjoint arcs `edge u₀ u₁`, `u₀ < u₁`, of the boundary circle is
the set of boundary edges of a marked surface on the closed unit disc with its standard
orientation, each arc with a parametrisation `edgeParam u₀ u₁`, which runs counterclockwise
from `bdPt u₀` to `bdPt u₁`. -/
theorem exists_of_forall_edge {A : Set (Set (ClosedBall 2))} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ u₀ u₁ : ℝ, u₀ < u₁ ∧ a = edge u₀ u₁) (hd : A.PairwiseDisjoint id) :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) A, M.orientation = ClosedBall.orientation 2 ∧
      ∀ a : A, ∃ u₀ u₁ : ℝ, u₀ < u₁ ∧ a.1 = edge u₀ u₁ ∧ M.param a = edgeParam u₀ u₁ := by
  choose! u₀ u₁ hlt he using hA
  exact ⟨⟨ClosedBall.orientation 2, hfin, fun a => edgeParam (u₀ a.1) (u₁ a.1),
    fun a => (range_edgeParam (hlt a.1 a.2)).trans (he a.1 a.2).symm,
    fun a => exists_isOrientedHalfDisc_edgeParam (hlt a.1 a.2), hd⟩, rfl,
    fun a => ⟨u₀ a.1, u₁ a.1, hlt a.1 a.2, he a.1 a.2, rfl⟩⟩

/-- **The disc with `n` boundary edges.**  The closed unit disc with the `n` arcs `discEdge k`,
`k < n`, of its boundary circle is a marked surface: the disc with no boundary edge for `n = 0`,
with one boundary edge for `n = 1`, the bigon for `n = 2`, the triangle for `n = 3`. -/
theorem nonempty_disc (n : ℕ) :
    Nonempty (BoundaryEdgeSurface (ClosedBall 2) (discEdge '' Iio n)) := by
  have hA : ∀ a ∈ discEdge '' Iio n, ∃ u₀ u₁ : ℝ, u₀ < u₁ ∧ a = edge u₀ u₁ := by
    rintro _ ⟨k, -, rfl⟩
    exact ⟨2 * k, 2 * k + 1, by linarith, rfl⟩
  have hd : (discEdge '' Iio n).PairwiseDisjoint id := by
    rintro _ ⟨k, -, rfl⟩ _ ⟨l, -, rfl⟩ hkl
    exact disjoint_discEdge fun h => hkl (congrArg discEdge h)
  obtain ⟨M, -⟩ := exists_of_forall_edge ((finite_Iio n).image _) hA hd
  exact ⟨M⟩

/-- The disc with `n` boundary edges has `n` boundary edges. -/
theorem ncard_image_discEdge (n : ℕ) : (discEdge '' Iio n).ncard = n := by
  rw [ncard_image_of_injective _ injective_discEdge, ← Finset.coe_range, ncard_coe_finset,
    Finset.card_range]

/-- The bigon: the disc with the two boundary edges `discEdge 0` and `discEdge 1`. -/
theorem nonempty_bigon :
    Nonempty (BoundaryEdgeSurface (ClosedBall 2) {discEdge 0, discEdge 1}) := by
  have h : ({discEdge 0, discEdge 1} : Set (Set (ClosedBall 2))) = discEdge '' Iio 2 := by
    ext a
    simp only [mem_insert_iff, mem_singleton_iff, mem_image, mem_Iio]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [h]
  exact nonempty_disc 2

/-! ### The direction of the parametrisations -/

/-- The disc with one boundary edge `edge u₀ u₁`, with its standard orientation, is a marked
surface with the parametrisation `edgeParam u₀ u₁` of the edge, which runs counterclockwise
from `bdPt u₀` to `bdPt u₁`. -/
theorem exists_param_eq_edgeParam {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {edge u₀ u₁},
      M.orientation = ClosedBall.orientation 2 ∧ ∀ a, M.param a = edgeParam u₀ u₁ :=
  ⟨⟨ClosedBall.orientation 2, finite_singleton _, fun _ => edgeParam u₀ u₁,
    fun a => (range_edgeParam h).trans (mem_singleton_iff.1 a.2).symm,
    fun _ => exists_isOrientedHalfDisc_edgeParam h, pairwiseDisjoint_singleton _ _⟩, rfl,
    fun _ => rfl⟩

/-- **The clockwise parametrisation is not allowed.**  On the disc with its standard
orientation, the parametrisation of the boundary edge `edge u₀ u₁` is never the
parametrisation `edgeParam u₁ u₀`, which runs clockwise along the same arc, from `bdPt u₁` to
`bdPt u₀`. -/
theorem param_ne_edgeParam_swap {u₀ u₁ : ℝ} (h : u₀ < u₁)
    (M : BoundaryEdgeSurface (ClosedBall 2) {edge u₀ u₁})
    (ho : M.orientation = ClosedBall.orientation 2) (a : ({edge u₀ u₁} : Set _)) :
    M.param a ≠ edgeParam u₁ u₀ := by
  intro he
  obtain ⟨ψ, hψ, hp⟩ := M.isOrientedEmbedding_param a
  rw [ho] at hψ
  exact not_exists_isOrientedHalfDisc_edgeParam h ⟨ψ, hψ, fun t => by rw [← hp t, he]⟩

/-- **The boundary edges of the disc run counterclockwise.**  On the disc with its standard
orientation, the parametrisation of every boundary edge extends to a differentiable curve in
the plane whose velocity `w` at each of its points `z` satisfies `0 < z₀ w₁ - z₁ w₀`: the
parametrisation runs counterclockwise along the boundary circle, the direction that the
orientation of the disc gives to its boundary. -/
theorem exists_hasDerivAt_param {A : Set (Set (ClosedBall 2))}
    (M : BoundaryEdgeSurface (ClosedBall 2) A) (ho : M.orientation = ClosedBall.orientation 2)
    (a : A) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), (∀ t : unitInterval, γ t = (M.param a t).val) ∧
      ∀ t : ℝ, ∃ w : EuclideanSpace ℝ (Fin 2), HasDerivAt γ w t ∧
        0 < γ t 0 * w 1 - γ t 1 * w 0 := by
  obtain ⟨ψ, hψ, hp⟩ := M.isOrientedEmbedding_param a
  rw [ho] at hψ
  exact ⟨fun s => (ψ (bpt (-s))).val, fun t => by rw [hp t]; rfl,
    fun t => exists_hasDerivAt_cross_pos hψ t⟩

/-! ### Sets of subsets of the disc that are not sets of boundary edges -/

/-- Infinitely many disjoint arcs of the circle are not the boundary edges of a marked
surface. -/
theorem isEmpty_disc_range : IsEmpty (BoundaryEdgeSurface (ClosedBall 2) (range discEdge)) :=
  isEmpty_of_infinite (infinite_range_of_injective injective_discEdge)

/-- Two overlapping arcs of the circle are not the boundary edges of a marked surface. -/
theorem isEmpty_disc_overlap :
    IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {edge 0 2, edge 1 3}) := by
  refine isEmpty_of_inter_nonempty (a := edge 0 2) (b := edge 1 3) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (fun h => ?_)
    ⟨bdPt 1, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have h0 : bdPt 0 ∈ edge 0 2 := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  rw [h] at h0
  obtain ⟨u, hu, e⟩ := h0
  have := injective_bdPt e
  linarith [hu.1]

/-- Two arcs of the circle with a common end point are not the boundary edges of a marked
surface. -/
theorem isEmpty_disc_touch :
    IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {edge 0 1, edge 1 2}) := by
  refine isEmpty_of_inter_nonempty (a := edge 0 1) (b := edge 1 2) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (fun h => ?_)
    ⟨bdPt 1, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩, ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
  have h0 : bdPt 0 ∈ edge 0 1 := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  rw [h] at h0
  obtain ⟨u, hu, e⟩ := h0
  have := injective_bdPt e
  linarith [hu.1]

/-- A diameter of the disc is not a boundary edge: it is an arc, but it passes through the
interior. -/
theorem isEmpty_disc_diameter : IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {diameter}) :=
  isEmpty_of_isInteriorPoint (mem_singleton _) centre_mem_diameter isInteriorPoint_centre

/-- A point of the circle is not a boundary edge. -/
theorem isEmpty_disc_point :
    IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {{bdPt 0}}) :=
  isEmpty_of_subsingleton (mem_singleton _) subsingleton_singleton

/-- The union of two disjoint arcs of the circle is not a boundary edge. -/
theorem isEmpty_disc_union :
    IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {edge 0 1 ∪ edge 2 3}) := by
  refine isEmpty_of_not_isConnected (mem_singleton _) fun h => ?_
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 h.isPreconnected (edge 0 1) (edge 2 3)
    (MarkedDisc.isClosed_edge 0 1) (MarkedDisc.isClosed_edge 2 3) Subset.rfl
    ⟨bdPt 0, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
    ⟨bdPt 2, Or.inr ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
  exact Set.disjoint_left.1 (disjoint_edge (by norm_num)) hz.1 hz.2

/-- The whole boundary circle of the disc is not a boundary edge: an arc is not a circle. -/
theorem isEmpty_disc_circle :
    IsEmpty (BoundaryEdgeSurface (ClosedBall 2) {(𝓡∂ 2).boundary (ClosedBall 2)}) :=
  isEmpty_of_forall_isPreconnected_diff (mem_singleton _) isPreconnected_boundary_diff

end Disc

section Annulus

open Surface.CutExamples

/-! ### The closed annulus with boundary edges on one boundary circle -/

/-- A finite set of pairwise disjoint arcs `annulusEdge t₀ t₁`, `t₀ < t₁ ≤ t₀ + 1`, of a boundary
circle of the closed annulus is the set of boundary edges of a marked surface on the annulus
with its standard orientation, each arc with a parametrisation `annulusEdgeParam t₀ t₁`, by
increasing angle. -/
theorem exists_of_forall_annulusEdge {A : Set (Set Annulus)} (hfin : A.Finite)
    (hA : ∀ a ∈ A, ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧ a = annulusEdge t₀ t₁)
    (hd : A.PairwiseDisjoint id) :
    ∃ M : BoundaryEdgeSurface Annulus A, M.orientation = annulusOrientation ∧
      ∀ a : A, ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ a.1 = annulusEdge t₀ t₁ ∧
        M.param a = annulusEdgeParam t₀ t₁ := by
  choose! t₀ t₁ hlt hle he using hA
  exact ⟨⟨annulusOrientation, hfin, fun a => annulusEdgeParam (t₀ a.1) (t₁ a.1),
    fun a => (range_annulusEdgeParam (hlt a.1 a.2)).trans (he a.1 a.2).symm,
    fun a => exists_isOrientedHalfDisc_annulusEdgeParam (hlt a.1 a.2) (hle a.1 a.2), hd⟩, rfl,
    fun a => ⟨t₀ a.1, t₁ a.1, hlt a.1 a.2, he a.1 a.2, rfl⟩⟩

/-- The closed annulus with two disjoint arcs of one boundary circle is a marked surface; its
other boundary circle carries no boundary edge. -/
theorem nonempty_annulus_pair :
    Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) := by
  have hA : ∀ a ∈ ({annulusEdge 0 1, annulusEdge 2 3} : Set (Set Annulus)),
      ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 1 ∧ a = annulusEdge t₀ t₁ := by
    rintro a (rfl | rfl)
    · exact ⟨0, 1, by norm_num, by norm_num, rfl⟩
    · exact ⟨2, 3, by norm_num, by norm_num, rfl⟩
  have hd : ({annulusEdge 0 1, annulusEdge 2 3} : Set (Set Annulus)).PairwiseDisjoint id := by
    have h : Disjoint (annulusEdge 0 1) (annulusEdge 2 3) :=
      disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab
  obtain ⟨M, -⟩ := exists_of_forall_annulusEdge ((finite_singleton _).insert _) hA hd
  exact ⟨M⟩

/-- The annulus with one boundary edge `annulusEdge t₀ t₁`, `t₀ < t₁ ≤ t₀ + 1`, with its standard
orientation, is a marked surface with the parametrisation `annulusEdgeParam t₀ t₁` of the edge,
by increasing angle. -/
theorem exists_param_eq_annulusEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge t₀ t₁},
      M.orientation = annulusOrientation ∧ ∀ a, M.param a = annulusEdgeParam t₀ t₁ :=
  ⟨⟨annulusOrientation, finite_singleton _, fun _ => annulusEdgeParam t₀ t₁,
    fun a => (range_annulusEdgeParam h).trans (mem_singleton_iff.1 a.2).symm,
    fun _ => exists_isOrientedHalfDisc_annulusEdgeParam h h1, pairwiseDisjoint_singleton _ _⟩,
    rfl, fun _ => rfl⟩

/-- **The parametrisation by decreasing angle is not allowed.**  On the annulus with its
standard orientation, the parametrisation of the boundary edge `annulusEdge t₀ t₁` is never the
parametrisation `annulusEdgeParam t₁ t₀`, which runs along the same arc by decreasing angle. -/
theorem param_ne_annulusEdgeParam_swap {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1)
    (M : BoundaryEdgeSurface Annulus {annulusEdge t₀ t₁}) (ho : M.orientation = annulusOrientation)
    (a : ({annulusEdge t₀ t₁} : Set (Set Annulus))) : M.param a ≠ annulusEdgeParam t₁ t₀ := by
  obtain ⟨M₀, ho₀, hp₀⟩ := exists_param_eq_annulusEdgeParam h h1
  intro he
  refine param_ne_param_comp_symm M₀ M (ho₀.trans ho.symm) a (he.trans (funext fun t => ?_))
  rw [hp₀ a]
  change annulusPt (t₁ + t * (t₀ - t₁)) = annulusPt (t₀ + (1 - (t : ℝ)) * (t₁ - t₀))
  congr 1
  ring

/-- Two arcs of a boundary circle of the annulus with a common end point are not the boundary
edges of a marked surface. -/
theorem isEmpty_annulus_touch :
    IsEmpty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 1 2}) := by
  refine isEmpty_of_inter_nonempty (a := annulusEdge 0 1) (b := annulusEdge 1 2) (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (fun h => ?_)
    ⟨annulusPt 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩⟩
  have h0 : annulusPt 0 ∈ annulusEdge 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [h] at h0
  obtain ⟨u, hu, e⟩ := h0
  have := injOn_annulusPt (show u ∈ Icc (0 : ℝ) 6 from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 6 from ⟨le_rfl, by norm_num⟩) e
  linarith [hu.1]

/-- A point of the boundary of the annulus is not a boundary edge. -/
theorem isEmpty_annulus_point : IsEmpty (BoundaryEdgeSurface Annulus {{annulusPt 0}}) :=
  isEmpty_of_subsingleton (mem_singleton _) subsingleton_singleton

/-- The union of two disjoint arcs of a boundary circle of the annulus is not a boundary
edge. -/
theorem isEmpty_annulus_union :
    IsEmpty (BoundaryEdgeSurface Annulus {annulusEdge 0 1 ∪ annulusEdge 2 3}) := by
  refine isEmpty_of_not_isConnected (mem_singleton _) fun h => ?_
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 h.isPreconnected (annulusEdge 0 1)
    (annulusEdge 2 3) (isClosed_annulusEdge 0 1) (isClosed_annulusEdge 2 3) Subset.rfl
    ⟨annulusPt 0, Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
    ⟨annulusPt 2, Or.inr ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨2, ⟨le_rfl, by norm_num⟩, rfl⟩⟩
  exact Set.disjoint_left.1 (disjoint_annulusEdge le_rfl (by norm_num) (by norm_num)) hz.1 hz.2

/-- Infinitely many disjoint arcs of a boundary circle of the annulus are not the boundary edges
of a marked surface. -/
theorem isEmpty_annulus_range : IsEmpty (BoundaryEdgeSurface Annulus (range annulusEdgeSeq)) :=
  isEmpty_of_infinite (infinite_range_of_injective injective_annulusEdgeSeq)

end Annulus

end Skein.BoundaryEdgeSurfaceSanity

import Canon.Lemmas.SpineCalculus.DTriangulation.ArcsAtPoint
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.Published2.Triangulation.Carrier
import Canon.Published2.Triangulation.LinkEdges
import Canon.QuantumHyperbolic.DTriangulation
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Tests for links in the 1-skeleton of a triangulation

The condition at the vertices says that the graph formed by the edges consists of cycles. It holds
by itself when the edges cover a tame link. The three sides of a triangle form a link, while a
single edge does not.

The three-sphere has the triangulation by the boundary of a simplex with five vertices. A closed
path through all of them makes it a distinguished triangulation of a knot, and the sides of a
triangle do not.
-/

namespace Published2.TriangulationLinkTests

open Set Topology Triangulation
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-! ### The points of an edge -/

/-- The point with the parameter `r` on the edge from `v` to `w`. -/
noncomputable def edgePoint {v w : Fin T.numVertices} (h : {v, w} ∈ T.faces) : C(I, X) where
  toFun r := T.toHomeomorph ⟨(1 - (r : ℝ)) • Pi.single v 1 + (r : ℝ) • Pi.single w 1,
    mem_iUnion₂.2 ⟨_, h, convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ v)
      (single_mem_stdSimplex ℝ w) (sub_nonneg.2 r.2.2) r.2.1 (by ring), fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2]⟩⟩
  continuous_toFun := T.toHomeomorph.continuous.comp (by fun_prop)

/-- The points of an edge are those with a parameter. -/
theorem range_edgePoint {v w : Fin T.numVertices} (hvw : v ≠ w) (h : {v, w} ∈ T.faces) :
    range (edgePoint T h) = T.simplex {v, w} := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨_, ⟨?_, fun i hi => ?_⟩, rfl⟩
    · exact convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ v)
        (single_mem_stdSimplex ℝ w) (sub_nonneg.2 r.2.2) r.2.1 (by ring)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
  · rintro ⟨y, hy, rfl⟩
    have hsum : (y : Fin T.numVertices → ℝ) v + (y : Fin T.numVertices → ℝ) w = 1 := by
      rw [← hy.1.2, ← Finset.sum_pair hvw]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy.2 i hi
    have h0 : (y : Fin T.numVertices → ℝ) w ∈ I :=
      ⟨hy.1.1 w, by linarith [hy.1.1 v]⟩
    refine ⟨⟨_, h0⟩, congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))⟩
    by_cases hiv : i = v
    · subst hiv
      simpa [hvw] using sub_eq_of_eq_add hsum.symm
    · by_cases hiw : i = w
      · subst hiw
        simp [hvw.symm]
      · simpa [hiv, hiw] using (hy.2 i (by simp [hiv, hiw])).symm

theorem barycentricCoord_edgePoint {v w : Fin T.numVertices} (h : {v, w} ∈ T.faces) (r : I)
    (i : Fin T.numVertices) : barycentricCoord T (edgePoint T h r) i =
      (1 - (r : ℝ)) * (Pi.single v 1 : Fin T.numVertices → ℝ) i +
        (r : ℝ) * (Pi.single w 1 : Fin T.numVertices → ℝ) i := by
  simp [barycentricCoord, edgePoint]

theorem barycentricCoord_eq_zero {x : X} {s : Finset (Fin T.numVertices)} (hx : x ∈ T.simplex s)
    {i : Fin T.numVertices} (hi : i ∉ s) : barycentricCoord T x i = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  simpa [barycentricCoord] using hy.2 i hi

/-- Simplices are closed. -/
theorem isClosed_simplex (s : Finset (Fin T.numVertices)) : IsClosed (T.simplex s) :=
  T.toHomeomorph.isClosed_image.2
    ((AbstractSimplicialComplex.isClosed_closedFace s).preimage continuous_subtype_val)

variable {T} {H : Finset (Finset (Fin T.numVertices))} {L : Set X}

/-- Near each of its points a tame link has a coordinate. -/
theorem exists_coordinate [T2Space X] (hL : QuantumHyperbolic.IsTameLink L) {p : X} (hp : p ∈ L) :
    ∃ (c : C(ℝ, X)) (U : Set X) (θ : X → ℝ), c 0 = p ∧ (∀ s, c s ∈ L) ∧ IsOpen U ∧ p ∈ U ∧
      ContinuousOn θ (L ∩ U) ∧ (∀ x ∈ L ∩ U, c (θ x) = x) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), θ (c s) = s := by
  obtain ⟨n, K, hK, rfl, hν⟩ := hL
  choose ν hν using hν
  let k (i : Fin n) (z : Circle) : X := ν i (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have hk (i : Fin n) : IsEmbedding (k i) := (hν i).1.comp (isEmbedding_prodMkLeft _)
  have hkK (i : Fin n) : range (k i) = K i := by
    rw [← (hν i).2.1]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, congrArg (ν i) (Prod.ext rfl (Subtype.ext (Eq.symm hw)))⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨z, rfl⟩ := (hkK i).symm.subset hi
  have hC : IsClosed (⋃ j ∈ {j | j ≠ i}, K j) := (Set.toFinite _).isClosed_biUnion fun j _ =>
    hkK j ▸ (isCompact_range (hk j).continuous).isClosed
  obtain ⟨c, U, θ, h0, h1, h2, h3, h4, h5, h6⟩ :=
    SpineCalculus.exists_circle_coordinate (hk i) hC z fun h => by
      obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hK hj) hjz hi
  have hsub : ⋃ i, K i ⊆ range (k i) ∪ ⋃ j ∈ {j | j ≠ i}, K j := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain rfl | h := eq_or_ne j i
    · exact .inl ((hkK j).symm.subset hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  exact ⟨c, U, θ, h0, fun s => mem_iUnion.2 ⟨i, (hkK i).subset (h1 s)⟩, h2, h3,
    h4.mono (inter_subset_inter_left _ hsub), fun x hx => h5 x ⟨hsub hx.1, hx.2⟩, h6⟩

/-- When edges cover a tame link, two of them or none meet at each vertex. -/
theorem realizesLink_of_isTameLink [T2Space X] (hL : QuantumHyperbolic.IsTameLink L)
    (hH : ∀ e ∈ H, e ∈ T.faces ∧ e.card = 2) (hU : ⋃ e ∈ H, T.simplex e = L) :
    RealizesLink T H L := by
  classical
  refine ⟨hH, fun v => ?_, hU⟩
  obtain h0 | ⟨e₀, he₀⟩ := {e ∈ H | v ∈ e}.eq_empty_or_nonempty
  · exact .inr (by rw [h0, Finset.card_empty])
  refine .inl ?_
  let ι := {e // e ∈ {e ∈ H | v ∈ e}}
  have hex (e : ι) : ∃ w, v ≠ w ∧ e.1 = {v, w} := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (hH e.1 (Finset.mem_filter.1 e.2).1).2
    have hv := (Finset.mem_filter.1 e.2).2
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, hab, he⟩
    · exact ⟨a, hab.symm, he.trans (Finset.pair_comm a _)⟩
  choose w hvw hw using hex
  have hf (e : ι) : {v, w e} ∈ T.faces := hw e ▸ (hH e.1 (Finset.mem_filter.1 e.2).1).1
  have hr (e : ι) : range (edgePoint T (hf e)) = T.simplex e.1 := by
    rw [range_edgePoint T (hvw e), hw e]
  have hmem (e : ι) (r : I) : edgePoint T (hf e) r ∈ L :=
    hU.subset (mem_iUnion₂.2 ⟨e.1, (Finset.mem_filter.1 e.2).1, (hr e).subset ⟨r, rfl⟩⟩)
  have hstart (e : ι) : edgePoint T (hf e) 0 = edgePoint T (hf ⟨e₀, he₀⟩) 0 :=
    congrArg T.toHomeomorph (Subtype.ext (by simp))
  obtain ⟨c, U, θ, h0, h1, h2, h3, h4, h5, h6⟩ := exists_coordinate hL (hmem ⟨e₀, he₀⟩ 0)
  have hF : IsClosed (⋃ e ∈ {e | e ∈ H ∧ v ∉ e}, T.simplex e) :=
    (H.finite_toSet.subset fun e he => he.1).isClosed_biUnion fun e _ => isClosed_simplex T e
  have hcoord (e : ι) (r : I) : barycentricCoord T (edgePoint T (hf e) r) (w e) = r := by
    simp [barycentricCoord_edgePoint, (hvw e).symm]
  refine (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm.trans
    (SpineCalculus.card_arcs_eq_two (ι := ι) hstart (fun e r r' h => Subtype.ext ?_) hmem
      (fun e e' r r' hr0 _ h => ?_) hF (fun h => ?_) (fun x hx => ?_) h0 h1 h2 h3 h4 h5 h6)
  · rw [← hcoord e r, ← hcoord e r', h]
  · have h7 : w e ∈ ({v, w e'} : Finset _) := by
      by_contra h8
      have h9 := barycentricCoord_eq_zero T
        ((range_edgePoint T (hvw e') (hf e')).subset ⟨r', rfl⟩) h8
      rw [← h, hcoord] at h9
      exact hr0 (Subtype.ext h9)
    rw [Finset.mem_insert, Finset.mem_singleton] at h7
    exact Subtype.ext (by rw [hw e, hw e', h7.resolve_left (hvw e).symm])
  · obtain ⟨e, he, h7⟩ := mem_iUnion₂.1 h
    have h8 := barycentricCoord_eq_zero T h7 he.2
    simp [barycentricCoord_edgePoint, hvw] at h8
  · obtain ⟨e, he, h7⟩ := mem_iUnion₂.1 (hU.symm.subset hx)
    by_cases hv : v ∈ e
    · exact .inr (mem_iUnion.2 ⟨⟨e, Finset.mem_filter.2 ⟨he, hv⟩⟩, (hr _).symm.subset h7⟩)
    · exact .inl (mem_iUnion₂.2 ⟨e, ⟨he, hv⟩, h7⟩)

/-- Edges that cover a set realize a link when the graph formed by them consists of cycles. -/
theorem realizesLink_iff_isCycles (hH : ∀ e ∈ H, e ∈ T.faces ∧ e.card = 2)
    (hU : ⋃ e ∈ H, T.simplex e = L) :
    RealizesLink T H L ↔ (SimpleGraph.fromRel fun v w => {v, w} ∈ H).IsCycles := by
  classical
  have key (v : Fin T.numVertices) :
      ((SimpleGraph.fromRel fun v w => {v, w} ∈ H).neighborSet v).ncard = {e ∈ H | v ∈ e}.card := by
    have hinj : InjOn (fun w => ({v, w} : Finset (Fin T.numVertices)))
        ((SimpleGraph.fromRel fun v w => {v, w} ∈ H).neighborSet v) := fun w hw w' _ h => by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromRel_adj] at hw
      have hw' : w ∈ ({v, w'} : Finset _) := (show ({v, w} : Finset _) = {v, w'} from h) ▸ by simp
      simpa [hw.1.symm] using hw'
    rw [← hinj.ncard_image, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.fromRel_adj, Finset.coe_filter,
      mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨-, h | h⟩, rfl⟩
      · exact ⟨h, by simp⟩
      · exact ⟨Finset.pair_comm w v ▸ h, by simp⟩
    · rintro ⟨he, hv⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (hH e he).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, ⟨hab, .inl he⟩, rfl⟩
      · exact ⟨a, ⟨hab.symm, .inr he⟩, Finset.pair_comm _ _⟩
  constructor
  · intro h v hv
    rw [key]
    refine (h.card_vertex v).resolve_right fun h0 => ?_
    rw [← key, Set.ncard_eq_zero] at h0
    exact hv.ne_empty h0
  · refine fun h => ⟨hH, fun v => ?_, hU⟩
    rw [← key, Set.ncard_eq_zero]
    exact (Set.eq_empty_or_nonempty _).symm.imp_left fun hv => h hv

/-- The three sides of a triangle form a link. -/
theorem realizesLink_triangle {a b c : Fin T.numVertices} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (h : {a, b, c} ∈ T.faces) : RealizesLink T {{a, b}, {b, c}, {c, a}}
      (T.simplex {a, b} ∪ T.simplex {b, c} ∪ T.simplex {c, a}) where
  isEdge := by
    have key {x y : Fin T.numVertices} (hx : x ≠ y) (hs : {x, y} ⊆ ({a, b, c} : Finset _)) :
        {x, y} ∈ T.faces ∧ ({x, y} : Finset _).card = 2 :=
      ⟨T.down_closed _ h _ hs (Finset.insert_nonempty _ _), Finset.card_pair hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨key hab (by simp), key hbc (by simp), key hca (by simp [Finset.insert_subset_iff])⟩
  card_vertex v := by
    have h1 : ({a, b} : Finset _) ≠ {b, c} := fun h => by
      have : a ∈ ({b, c} : Finset _) := h ▸ by simp
      simp [hab, hca.symm] at this
    have h2 : ({b, c} : Finset _) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset _) := h ▸ by simp
      simp [hbc, hab.symm] at this
    have h3 : ({a, b} : Finset _) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset _) := h ▸ by simp
      simp [hbc, hab.symm] at this
    by_cases ha : v = a
    · subst ha
      simp [Finset.filter_insert, Finset.filter_singleton, hab, hca.symm, Finset.card_pair h3]
    · by_cases hb : v = b
      · subst hb
        simp [Finset.filter_insert, Finset.filter_singleton, hbc, hab.symm, Finset.card_pair h1]
      · by_cases hc : v = c
        · subst hc
          simp [Finset.filter_insert, Finset.filter_singleton, hca, hbc.symm, Finset.card_pair h2]
        · simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc]
  iUnion_eq := by
    simp [Set.union_assoc]

/-- The edges determine the link. -/
theorem link_unique {L' : Set X} (h : RealizesLink T H L) (h' : RealizesLink T H L') :
    L = L' :=
  h.iUnion_eq.symm.trans h'.iUnion_eq

/-- A single edge is no link. -/
theorem not_realizesLink_singleton (e : Finset (Fin T.numVertices)) : ¬ RealizesLink T {e} L := by
  intro h
  obtain ⟨v, hv⟩ : e.Nonempty := Finset.card_pos.1 (by
    rw [(h.isEdge e (Finset.mem_singleton_self e)).2]; exact two_pos)
  have h1 := h.card_vertex v
  rw [Finset.filter_singleton, if_pos hv, Finset.card_singleton] at h1
  omega

/-- In a distinguished triangulation two edges of the link meet at every vertex. -/
theorem isDistinguished_iff : IsDistinguished T H L ↔ (∀ e ∈ H, e ∈ T.faces ∧ e.card = 2) ∧
    (∀ v, {e ∈ H | v ∈ e}.card = 2) ∧ ⋃ e ∈ H, T.simplex e = L := by
  constructor
  · refine fun h => ⟨h.isEdge, fun v => (h.card_vertex v).resolve_right fun h0 => ?_, h.iUnion_eq⟩
    obtain ⟨e, he, hv⟩ := h.exists_mem v
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 he hv
  · refine fun h => ⟨⟨h.1, fun v => .inl (h.2.1 v), h.2.2⟩, fun v => ?_⟩
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [h.2.1 v]; exact two_pos)
    exact ⟨e, Finset.mem_filter.1 he⟩

/-- The closed path `0, 1, 2, 3, 4` on the boundary of the simplex with these five vertices. -/
def pentagon : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}

/-- The triangle `0, 1, 2` on the boundary of this simplex. -/
def triangle : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 0}}

/-- Sets of two vertices are edges of the boundary of this simplex. -/
theorem isEdge_simplexBoundary {H : Finset (Finset (Fin 5))} (hH : ∀ e ∈ H, e.card = 2) :
    ∀ e ∈ H, e ∈ (TriangulationB.simplexBoundaryB 3).faces ∧ e.card = 2 := fun e he =>
  ⟨⟨Finset.card_pos.1 (by rw [hH e he]; exact two_pos),
    by rintro rfl; exact absurd (hH _ he) (by decide)⟩, hH e he⟩

/-- The boundary of the simplex with five vertices is a three-sphere. The closed path through all
vertices makes it a distinguished triangulation. -/
theorem exists_isDistinguished :
    ∃ L, IsDistinguished (TriangulationB.simplexBoundaryB 3) pentagon L :=
  ⟨_, isDistinguished_iff.2 ⟨isEdge_simplexBoundary (by decide), by decide, rfl⟩⟩

/-- The triangle forms a link as well, but it misses the vertex `3`. -/
theorem exists_not_isDistinguished :
    ∃ L, RealizesLink (TriangulationB.simplexBoundaryB 3) triangle L ∧
      ¬ IsDistinguished (TriangulationB.simplexBoundaryB 3) triangle L :=
  ⟨_, ⟨isEdge_simplexBoundary (by decide), by decide, rfl⟩,
    fun h => (by decide : ¬ ∃ e ∈ triangle, (3 : Fin 5) ∈ e) (h.exists_mem (3 : Fin 5))⟩

end Published2.TriangulationLinkTests

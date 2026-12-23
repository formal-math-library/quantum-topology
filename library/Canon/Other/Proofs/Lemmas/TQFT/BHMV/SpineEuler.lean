import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColouringCount
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionGroup
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The Euler characteristic of a spine of a handlebody

An embedded trivalent graph is built from finitely many points by attaching arcs at both ends, so
its Euler characteristic is counted by its vertices and edges. A deformation retract of the
standard handlebody of genus `g` has that of a disc with `g` holes, `1 - g`, and is connected. So
in genus one the graph is a circle, and in higher genus it has no circles, is connected and has
`2g - 2` vertices and `3g - 3` edges.

## Main results

* `Canon.EmbeddedTrivalentGraph.hasEulerChar_carrier`;
* `Canon.EmbeddedTrivalentGraph.ends_ne_none_of_two_le`, `isVertexConnected_of_retract`,
  `numVertices_add_two`, `numEdges_add_one`: spines in genus at least two;
* `Canon.EmbeddedTrivalentGraph.numVertices_eq_zero_and_numEdges_eq_one`: spines in genus one.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon.EmbeddedTrivalentGraph

section Carrier

variable {X : Type} [TopologicalSpace X] (Γ : EmbeddedTrivalentGraph X)

/-- An edge meets no edge again at an interior parameter. -/
theorem eq_and_eq_of_interior {e e' : Fin Γ.numEdges} {s s' : I} (h0 : s' ≠ 0) (h1 : s' ≠ 1)
    (h : Γ.edge e s = Γ.edge e' s') : e = e' ∧ s = s' := by
  have hin : ∀ v, Γ.edge e' s' ≠ Γ.vertex v := fun v =>
    Γ.vertex_notMem e' s' v h1 fun hs => absurd hs h0
  rcases hends : Γ.ends e with _ | p
  · rcases eq_or_ne s 1 with rfl | hs
    · rw [← Γ.edge_closed e hends] at h
      exact absurd (Γ.injective e e' 0 s' zero_ne_one (fun _ => hends) h1 (fun hs => absurd hs h0)
        h).2.symm h0
    · exact Γ.injective e e' s s' hs (fun _ => hends) h1 (fun hs => absurd hs h0) h
  · obtain ⟨u, v⟩ := p
    have hend := Γ.edge_ends e u v hends
    have hs : s ≠ 1 := fun hs => hin v (h.symm.trans (hs ▸ hend.2))
    have hs0 : s ≠ 0 := fun hs => hin u (h.symm.trans (hs ▸ hend.1))
    exact Γ.injective e e' s s' hs (fun hs => absurd hs hs0) h1 (fun hs => absurd hs h0) h

/-- A vertex on an edge is one of its ends. -/
theorem exists_ends_of_edge_eq_vertex {e : Fin Γ.numEdges} {s : I} {v : Fin Γ.numVertices}
    (h : Γ.edge e s = Γ.vertex v) : ∃ u w, Γ.ends e = some (u, w) ∧ (v = u ∨ v = w) := by
  rcases hends : Γ.ends e with _ | ⟨u, w⟩
  · rcases eq_or_ne s 1 with rfl | hs
    · rw [← Γ.edge_closed e hends] at h
      exact absurd h (Γ.vertex_notMem e 0 v zero_ne_one fun _ => hends)
    · exact absurd h (Γ.vertex_notMem e s v hs fun _ => hends)
  · have hend := Γ.edge_ends e u w hends
    refine ⟨u, w, rfl, ?_⟩
    rcases eq_or_ne s 1 with rfl | hs
    · exact .inr (Γ.vertex_injective (h.symm.trans hend.2))
    rcases eq_or_ne s 0 with rfl | hs0
    · exact .inl (Γ.vertex_injective (h.symm.trans hend.1))
    · exact absurd h (Γ.vertex_notMem e s v hs fun h' => absurd h' hs0)

/-- Two edges meet only at vertices. -/
theorem eq_or_exists_vertex {e e' : Fin Γ.numEdges} {s s' : I}
    (h : Γ.edge e s = Γ.edge e' s') : e = e' ∨ ∃ v, Γ.edge e s = Γ.vertex v := by
  by_cases hs' : s' ≠ 0 ∧ s' ≠ 1
  · exact .inl (Γ.eq_and_eq_of_interior hs'.1 hs'.2 h).1
  rcases hends' : Γ.ends e' with _ | ⟨u, w⟩
  · have h' : Γ.edge e s = Γ.edge e' 0 := by
      rcases not_and_or.1 hs' with h0 | h1
      · rwa [← not_not.1 h0]
      · rwa [Γ.edge_closed e' hends', ← not_not.1 h1]
    rcases hends : Γ.ends e with _ | ⟨a, b⟩
    · rcases eq_or_ne s 1 with rfl | hs
      · rw [← Γ.edge_closed e hends] at h'
        exact .inl (Γ.injective e e' 0 0 zero_ne_one (fun _ => hends) zero_ne_one
          (fun _ => hends') h').1
      · exact .inl (Γ.injective e e' s 0 hs (fun _ => hends) zero_ne_one
          (fun _ => hends') h').1
    · rcases eq_or_ne s 1 with rfl | hs
      · exact .inr ⟨b, (Γ.edge_ends e a b hends).2⟩
      rcases eq_or_ne s 0 with rfl | hs0
      · exact .inr ⟨a, (Γ.edge_ends e a b hends).1⟩
      · exact .inl (Γ.injective e e' s 0 hs (fun hs => absurd hs hs0) zero_ne_one
          (fun _ => hends') h').1
  · refine .inr ?_
    have hend := Γ.edge_ends e' u w hends'
    rcases not_and_or.1 hs' with h0 | h1
    · exact ⟨u, h.trans ((congrArg _ (not_not.1 h0)).trans hend.1)⟩
    · exact ⟨w, h.trans ((congrArg _ (not_not.1 h1)).trans hend.2)⟩

/-- The points at which the arcs are attached: the vertices, the middles of the edges and a point
of each circle. -/
def node : Fin Γ.numVertices ⊕ Fin Γ.numEdges ⊕ {e : Fin Γ.numEdges // Γ.ends e = none} → X :=
  Sum.elim Γ.vertex
    (Sum.elim (fun e => Γ.edge e ⟨1 / 2, by norm_num, by norm_num⟩) fun e => Γ.edge e.1 0)

/-- The nodes are distinct. -/
theorem node_injective : Function.Injective Γ.node := by
  have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := fun h => by
    simpa using congrArg Subtype.val h
  have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := fun h => by
    simpa using congrArg Subtype.val h
  refine Function.Injective.sumElim Γ.vertex_injective (Function.Injective.sumElim
    (fun e e' h => (Γ.eq_and_eq_of_interior h0 h1 h).1)
    (fun e e' h => Subtype.ext (Γ.injective e.1 e'.1 0 0 zero_ne_one (fun _ => e.2) zero_ne_one
      (fun _ => e'.2) h).1)
    fun e e' h => h0 (Γ.eq_and_eq_of_interior h0 h1 h.symm).2.symm) ?_
  rintro v (e | e) h
  · exact Γ.vertex_notMem e _ v h1 (fun hs => absurd hs h0) h.symm
  · exact Γ.vertex_notMem e.1 0 v zero_ne_one (fun _ => e.2) h.symm

/-- The ends of an edge are nodes. -/
theorem edge_mem_range_node (e : Fin Γ.numEdges) {s : I} (hs : s = 0 ∨ s = 1) :
    Γ.edge e s ∈ range Γ.node := by
  rcases hends : Γ.ends e with _ | ⟨u, v⟩
  · exact ⟨.inr (.inr ⟨e, hends⟩), by
      rcases hs with rfl | rfl
      · rfl
      · exact Γ.edge_closed e hends⟩
  · have h := Γ.edge_ends e u v hends
    rcases hs with rfl | rfl
    · exact ⟨.inl u, h.1.symm⟩
    · exact ⟨.inl v, h.2.symm⟩

/-- A point at an interior parameter is a node only in the middle. -/
theorem eq_half_of_mem_range_node {e : Fin Γ.numEdges} {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h : Γ.edge e s ∈ range Γ.node) : (s : ℝ) = 1 / 2 := by
  obtain ⟨v | e' | ⟨e', he'⟩, hn⟩ := h
  · exact absurd hn.symm (Γ.vertex_notMem e s v h1 fun hs => absurd hs h0)
  · rw [← (Γ.eq_and_eq_of_interior h0 h1 hn).2]
  · exact absurd (Γ.eq_and_eq_of_interior h0 h1 hn).2.symm h0

/-- The parameter of a point of half of an edge, the second half for `true`. -/
def halfParam (b : Bool) (y : closedBall (0 : ℝ) 1) : I :=
  ⟨((y : ℝ) + bif b then 3 else 1) / 4, by
    have h := abs_le.1 (mem_closedBall_zero_iff.1 y.2)
    cases b <;> constructor <;> simp <;> linarith⟩

/-- Half of an edge as an arc. -/
def halfArc (p : Fin Γ.numEdges × Bool) (y : closedBall (0 : ℝ) 1) : X :=
  Γ.edge p.1 (halfParam p.2 y)

/-- Half of an edge is continuous. -/
theorem continuous_halfArc (p : Fin Γ.numEdges × Bool) : Continuous (Γ.halfArc p) :=
  (Γ.edge p.1).continuous.comp (by unfold halfParam; fun_prop)

/-- Inside half of an edge the parameter is interior and not in the middle. -/
theorem halfParam_ne {b : Bool} {y : closedBall (0 : ℝ) 1} (hy : ‖(y : ℝ)‖ ≠ 1) :
    halfParam b y ≠ 0 ∧ halfParam b y ≠ 1 ∧ (halfParam b y : ℝ) ≠ 1 / 2 := by
  have h := abs_lt.1 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) hy)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrArg Subtype.val e
    cases b <;> simp [halfParam] at this <;> linarith
  · have := congrArg Subtype.val e
    cases b <;> simp [halfParam] at this <;> linarith
  · cases b <;> simp [halfParam] at e <;> linarith

/-- The nodes with some halves of edges. -/
def skeleton (S : Finset (Fin Γ.numEdges × Bool)) : Set X :=
  range Γ.node ∪ ⋃ p ∈ S, range (Γ.halfArc p)

/-- The nodes with all halves of edges make the carrier. -/
theorem skeleton_univ : Γ.skeleton Finset.univ = Γ.carrier := by
  refine subset_antisymm ?_ ?_
  · refine union_subset ?_ (iUnion₂_subset fun p _ => ?_)
    · rintro _ ⟨v | e | e, rfl⟩
      · exact .inl ⟨v, rfl⟩
      · exact .inr (mem_iUnion.2 ⟨e, _, rfl⟩)
      · exact .inr (mem_iUnion.2 ⟨e.1, _, rfl⟩)
    · rintro _ ⟨y, rfl⟩
      exact .inr (mem_iUnion.2 ⟨p.1, _, rfl⟩)
  · refine union_subset ?_ (iUnion_subset fun e => ?_)
    · rintro _ ⟨v, rfl⟩
      exact .inl ⟨.inl v, rfl⟩
    · rintro _ ⟨s, rfl⟩
      refine .inr (mem_iUnion₂.2 ⟨(e, decide (1 / 2 ≤ (s : ℝ))), Finset.mem_univ _, ?_⟩)
      have h := s.2
      refine ⟨⟨4 * s - bif decide (1 / 2 ≤ (s : ℝ)) then 3 else 1, ?_⟩,
        congrArg (Γ.edge e) (Subtype.ext (by simp [halfParam]))⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      by_cases hs : 1 / 2 ≤ (s : ℝ) <;> simp only [hs, decide_true, decide_false, cond_true,
        cond_false] <;> constructor <;> linarith [h.1, h.2]

variable [T2Space X]

/-- Attaching a half of an edge takes one from the Euler characteristic. -/
theorem hasEulerChar_skeleton (S : Finset (Fin Γ.numEdges × Bool)) :
    HasEulerChar ↥(Γ.skeleton S) ((Γ.numVertices : ℤ) + Γ.numEdges +
      Nat.card {e : Fin Γ.numEdges // Γ.ends e = none} - S.card) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hr : Finite ↥(range Γ.node) := (finite_range _).to_subtype
    have h := ((hasEulerChar_of_contractible (X := Unit)).prod_finite
      ↥(range Γ.node)).of_homeomorph (Homeomorph.uniqueProd Unit ↥(range Γ.node))
    rw [Nat.card_range_of_injective Γ.node_injective, mul_one] at h
    have h' := h.of_homeomorph (Homeomorph.setCongr
      (show range Γ.node = Γ.skeleton ∅ by simp [skeleton]))
    simpa [Nat.card_sum, add_assoc] using h'
  | insert p S hp ih =>
    have hsub : Γ.skeleton S ⊆ Γ.skeleton (insert p S) :=
      union_subset_union_right _ (biUnion_subset_biUnion_left fun q hq =>
        Finset.mem_insert_of_mem hq)
    have hmem : ∀ y, Γ.halfArc p y ∈ Γ.skeleton (insert p S) := fun y =>
      .inr (mem_iUnion₂.2 ⟨p, Finset.mem_insert_self p S, y, rfl⟩)
    have hclosed : IsClosed (Γ.skeleton S) :=
      (finite_range _).isClosed.union (S.finite_toSet.isClosed_biUnion fun q _ =>
        (isCompact_range (Γ.continuous_halfArc q)).isClosed)
    have hend : ∀ y, Γ.halfArc p y ∈ Γ.skeleton S ↔ ‖(y : ℝ)‖ = 1 := by
      refine fun y => ⟨fun h => by_contra fun hy => ?_, fun hy => .inl ?_⟩
      · obtain ⟨h0, h1, h2⟩ := halfParam_ne (b := p.2) hy
        rcases h with h | h
        · exact h2 (Γ.eq_half_of_mem_range_node h0 h1 h)
        · obtain ⟨q, hq, z, hz⟩ := mem_iUnion₂.1 h
          obtain ⟨he, hs⟩ := Γ.eq_and_eq_of_interior h0 h1 hz
          have hz' := abs_le.1 (mem_closedBall_zero_iff.1 z.2)
          have hy' := abs_lt.1 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) hy)
          have hs' := congrArg Subtype.val hs
          suffices h2 : p.2 = q.2 from hp ((Prod.ext he.symm h2 : p = q) ▸ hq)
          cases hb : p.2 <;> cases hc : q.2 <;> simp [halfParam, hb, hc] at hs' ⊢ <;> linarith
      · have hcase : (y : ℝ) = 1 ∨ (y : ℝ) = -1 := abs_eq zero_le_one |>.1 hy
        cases hb : p.2 <;> rcases hcase with hy | hy
        · exact ⟨.inr (.inl p.1), congrArg (Γ.edge p.1) (Subtype.ext (by
            simp [halfParam, hb, hy]; norm_num))⟩
        · exact Γ.edge_mem_range_node _ (.inl (Subtype.ext (by simp [halfParam, hb, hy])))
        · exact Γ.edge_mem_range_node _ (.inr (Subtype.ext (by
            simp [halfParam, hb, hy]; norm_num)))
        · exact ⟨.inr (.inl p.1), congrArg (Γ.edge p.1) (Subtype.ext (by
            simp [halfParam, hb, hy]; norm_num))⟩
    let f : closedBall (0 : ℝ) 1 → ↥(Γ.skeleton (insert p S)) := fun y => ⟨Γ.halfArc p y, hmem y⟩
    have hf : IsClosedEmbedding f := by
      refine Continuous.isClosedEmbedding ((Γ.continuous_halfArc p).subtype_mk _) fun y z h => ?_
      have h' : Γ.halfArc p y = Γ.halfArc p z := congrArg Subtype.val h
      have key : ∀ y z : closedBall (0 : ℝ) 1, ‖(z : ℝ)‖ ≠ 1 → Γ.halfArc p y = Γ.halfArc p z →
          y = z := fun y z hz h => by
        obtain ⟨h0, h1, -⟩ := halfParam_ne (b := p.2) hz
        have := congrArg Subtype.val (Γ.eq_and_eq_of_interior h0 h1 h).2
        exact Subtype.ext (by simpa [halfParam] using this)
      by_cases hz : ‖(z : ℝ)‖ = 1
      · by_cases hy : ‖(y : ℝ)‖ = 1
        · -- both are ends of the half, one of them in the middle of the edge
          have hmid : ∀ y z : closedBall (0 : ℝ) 1, (halfParam p.2 z : ℝ) = 1 / 2 →
              Γ.halfArc p y = Γ.halfArc p z → y = z := fun y z hm h => by
            have h0 : halfParam p.2 z ≠ 0 := fun e => by simp [e] at hm
            have h1 : halfParam p.2 z ≠ 1 := fun e => by simp [e] at hm
            have := congrArg Subtype.val (Γ.eq_and_eq_of_interior h0 h1 h).2
            exact Subtype.ext (by simpa [halfParam] using this)
          have hcz : (z : ℝ) = 1 ∨ (z : ℝ) = -1 := abs_eq zero_le_one |>.1 hz
          have hcy : (y : ℝ) = 1 ∨ (y : ℝ) = -1 := abs_eq zero_le_one |>.1 hy
          rcases hcy with hy | hy <;> rcases hcz with hz | hz
          · exact Subtype.ext (hy.trans hz.symm)
          · cases hb : p.2
            · exact (hmid z y (by simp [halfParam, hb, hy]; norm_num) h'.symm).symm
            · exact hmid y z (by simp [halfParam, hb, hz]; norm_num) h'
          · cases hb : p.2
            · exact hmid y z (by simp [halfParam, hb, hz]; norm_num) h'
            · exact (hmid z y (by simp [halfParam, hb, hy]; norm_num) h'.symm).symm
          · exact Subtype.ext (hy.trans hz.symm)
        · exact (key z y hy h'.symm).symm
      · exact key y z hz h'
    have hcover : (Subtype.val ⁻¹' Γ.skeleton S : Set ↥(Γ.skeleton (insert p S))) ∪ range f =
        univ := eq_univ_of_forall fun ⟨x, hx⟩ => by
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
        rcases Finset.mem_insert.1 hq with rfl | hq
        · obtain ⟨y, rfl⟩ := hxq
          exact .inr ⟨y, rfl⟩
        · exact .inl (.inr (mem_iUnion₂.2 ⟨q, hq, hxq⟩))
    have hs : HasEulerChar ↥(univ : Set (sphere (0 : ℝ) 1)) 2 := by
      have he : (sphere (0 : ℝ) 1) = {-1, 1} := by
        ext x
        simp [abs_eq (zero_le_one (α := ℝ)), or_comm]
      have hfin : Finite (sphere (0 : ℝ) 1) :=
        (he ▸ toFinite _ : (sphere (0 : ℝ) 1).Finite).to_subtype
      have hcard : Nat.card (sphere (0 : ℝ) 1) = 2 := by
        rw [Nat.card_coe_set_eq, he, ncard_pair (by norm_num)]
      have h := ((hasEulerChar_of_contractible (X := Unit)).prod_finite
        (sphere (0 : ℝ) 1)).of_homeomorph (Homeomorph.uniqueProd Unit _)
      rw [hcard, mul_one] at h
      exact h.of_homeomorph (Homeomorph.Set.univ _).symm
    have := HasEulerChar.of_disc (hclosed.preimage continuous_subtype_val) hf hcover
      (N := univ) (J := univ) isOpen_univ (fun y => by
        refine (hend y).trans ⟨fun h => ⟨⟨y, mem_sphere_zero_iff_norm.2 h⟩, trivial, rfl⟩, ?_⟩
        rintro ⟨z, -, hz⟩
        exact hz ▸ mem_sphere_zero_iff_norm.1 z.2)
      subset_rfl ⟨fun q => q.2, continuous_snd⟩ (fun _ => rfl) (fun _ => trivial)
      (fun _ _ _ => rfl) (ih.of_homeomorph (subsetHomeomorph hsub)) hs
    convert this using 1
    rw [Finset.card_insert_of_notMem hp]
    push_cast
    ring

/-- The Euler characteristic of the carrier: the vertices and the circles less the edges. -/
theorem hasEulerChar_carrier : HasEulerChar ↥Γ.carrier ((Γ.numVertices : ℤ) +
    Nat.card {e : Fin Γ.numEdges // Γ.ends e = none} - Γ.numEdges) := by
  have h := (Γ.hasEulerChar_skeleton Finset.univ).of_homeomorph
    (Homeomorph.setCongr Γ.skeleton_univ)
  convert h using 1
  simp
  ring

/-- In a connected graph a set of vertices and edges closed under incidence is empty or all. -/
theorem eq_univ_of_isPreconnected (hconn : IsPreconnected Γ.carrier)
    (P : Set (Fin Γ.numEdges)) (Q : Set (Fin Γ.numVertices))
    (hPQ : ∀ e u w, Γ.ends e = some (u, w) → (e ∈ P ↔ u ∈ Q) ∧ (e ∈ P ↔ w ∈ Q))
    (hne : P.Nonempty ∨ Q.Nonempty) : P = univ ∧ Q = univ := by
  let A : Set X := Γ.vertex '' Q ∪ ⋃ e ∈ P, range (Γ.edge e)
  let B : Set X := Γ.vertex '' Qᶜ ∪ ⋃ e ∈ Pᶜ, range (Γ.edge e)
  have hcl : ∀ (P' : Set (Fin Γ.numEdges)) (Q' : Set (Fin Γ.numVertices)),
      IsClosed (Γ.vertex '' Q' ∪ ⋃ e ∈ P', range (Γ.edge e)) := fun P' Q' =>
    (toFinite _).isClosed.union ((toFinite P').isClosed_biUnion fun e _ =>
      (isCompact_range (Γ.edge e).continuous).isClosed)
  have hsub : ∀ (P' : Set (Fin Γ.numEdges)) (Q' : Set (Fin Γ.numVertices)),
      Γ.vertex '' Q' ∪ ⋃ e ∈ P', range (Γ.edge e) ⊆ Γ.carrier := fun P' Q' =>
    union_subset ((image_subset_range _ _).trans subset_union_left)
      (iUnion₂_subset fun e _ => (subset_iUnion (fun e => range (Γ.edge e)) e).trans
        subset_union_right)
  have hA : ∀ {v}, Γ.vertex v ∈ A → v ∈ Q := fun {v} hv => by
    rcases hv with ⟨u, hu, he⟩ | hv
    · exact Γ.vertex_injective he ▸ hu
    · obtain ⟨e, he, s, hs⟩ := mem_iUnion₂.1 hv
      obtain ⟨u, w, hends, rfl | rfl⟩ := Γ.exists_ends_of_edge_eq_vertex hs
      · exact (hPQ e _ _ hends).1.1 he
      · exact (hPQ e _ _ hends).2.1 he
  have hB : ∀ {v}, Γ.vertex v ∈ B → v ∉ Q := fun {v} hv hQ => by
    rcases hv with ⟨u, hu, he⟩ | hv
    · exact hu ((Γ.vertex_injective he).symm ▸ hQ)
    · obtain ⟨e, he, s, hs⟩ := mem_iUnion₂.1 hv
      obtain ⟨u, w, hends, rfl | rfl⟩ := Γ.exists_ends_of_edge_eq_vertex hs
      · exact he ((hPQ e _ _ hends).1.2 hQ)
      · exact he ((hPQ e _ _ hends).2.2 hQ)
  have hdisj : A ∩ B = ∅ := eq_empty_of_forall_notMem fun x ⟨hxA, hxB⟩ => by
    have hv : ∀ v, x = Γ.vertex v → False := fun v hv => hB (hv ▸ hxB) (hA (hv ▸ hxA))
    rcases hxA with ⟨v, -, hx⟩ | hxA
    · exact hv v hx.symm
    rcases hxB with ⟨v, -, hx⟩ | hxB
    · exact hv v hx.symm
    obtain ⟨e, he, s, rfl⟩ := mem_iUnion₂.1 hxA
    obtain ⟨e', he', s', hs⟩ := mem_iUnion₂.1 hxB
    rcases Γ.eq_or_exists_vertex hs.symm with rfl | ⟨v, h⟩
    · exact he' he
    · exact hv v h
  have hcov : Γ.carrier ⊆ A ∪ B := by
    rintro x (⟨v, rfl⟩ | hx)
    · by_cases hv : v ∈ Q
      · exact .inl (.inl ⟨v, hv, rfl⟩)
      · exact .inr (.inl ⟨v, hv, rfl⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hx
      by_cases hP : e ∈ P
      · exact .inl (.inr (mem_iUnion₂.2 ⟨e, hP, he⟩))
      · exact .inr (.inr (mem_iUnion₂.2 ⟨e, hP, he⟩))
  have hAne : (Γ.carrier ∩ A).Nonempty := by
    rw [inter_eq_right.2 (hsub P Q)]
    rcases hne with ⟨e, he⟩ | ⟨v, hv⟩
    · exact ⟨_, .inr (mem_iUnion₂.2 ⟨e, he, 0, rfl⟩)⟩
    · exact ⟨_, .inl ⟨v, hv, rfl⟩⟩
  have hBemp : Γ.carrier ∩ B = ∅ := not_nonempty_iff_eq_empty.1 fun hBne => by
    simpa [hdisj] using isPreconnected_closed_iff.1 hconn A B (hcl P Q) (hcl Pᶜ Qᶜ) hcov hAne hBne
  rw [inter_eq_right.2 (hsub Pᶜ Qᶜ)] at hBemp
  exact ⟨eq_univ_of_forall fun e => by_contra fun he =>
      eq_empty_iff_forall_notMem.1 hBemp (Γ.edge e 0) (.inr (mem_iUnion₂.2 ⟨e, he, 0, rfl⟩)),
    eq_univ_of_forall fun v => by_contra fun hv =>
      eq_empty_iff_forall_notMem.1 hBemp (Γ.vertex v) (.inl ⟨v, hv, rfl⟩)⟩

/-- A connected graph is connected as a graph. -/
theorem isVertexConnected_of_isPreconnected (hconn : IsPreconnected Γ.carrier) :
    Γ.IsVertexConnected := fun f hf u v =>
  (((Γ.eq_univ_of_isPreconnected hconn {e | ∃ a b, Γ.ends e = some (a, b) ∧ f a = f u}
    {w | f w = f u} (fun e a b h => by
      have hiff : (∃ a' b', Γ.ends e = some (a', b') ∧ f a' = f u) ↔ f a = f u :=
        ⟨fun ⟨a', b', h', hfa⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj (h.symm.trans h')); exact hfa,
        fun hfa => ⟨a, b, h, hfa⟩⟩
      exact ⟨hiff, hiff.trans (by rw [mem_ofPred_eq, hf e a b h])⟩)
    (.inr ⟨u, rfl⟩)).2 ▸ mem_univ v : v ∈ {w | f w = f u})).symm

/-- A connected graph with a circle is that circle. -/
theorem eq_circle_of_isPreconnected (hconn : IsPreconnected Γ.carrier) {e : Fin Γ.numEdges}
    (he : Γ.ends e = none) : Γ.numVertices = 0 ∧ Γ.numEdges = 1 := by
  obtain ⟨hP, hQ⟩ := Γ.eq_univ_of_isPreconnected hconn {e} ∅ (fun e' u w h => by
    have : e' ≠ e := fun hee => by simp [hee, he] at h
    simp [this]) (.inl ⟨e, rfl⟩)
  have hV : IsEmpty (Fin Γ.numVertices) := ⟨fun v => notMem_empty v (hQ ▸ mem_univ v)⟩
  have hE : Subsingleton (Fin Γ.numEdges) :=
    ⟨fun a b => (mem_singleton_iff.1 (hP.symm.subset (mem_univ a))).trans
      (mem_singleton_iff.1 (hP.symm.subset (mem_univ b))).symm⟩
  exact ⟨Nat.eq_zero_of_not_pos fun h => hV.false ⟨0, h⟩,
    le_antisymm (Fin.subsingleton_iff_le_one.1 hE) (Fin.pos e)⟩

omit [T2Space X] in
/-- Without circles the ends of the edges are three at each vertex. -/
theorem two_mul_numEdges (h : ∀ e, Γ.ends e ≠ none) : 2 * Γ.numEdges = 3 * Γ.numVertices := by
  classical
  have hex : ∀ x, ∃ v, Γ.endVertex x = some v := fun x => by
    rcases hx : Γ.ends x.1 with _ | p
    · exact absurd hx (h _)
    · exact ⟨bif x.2 then p.2 else p.1, by simp [endVertex, hx]⟩
  choose f hf using hex
  have hfib : ∀ v, Nat.card {x // f x = v} = 3 := fun v =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      ⟨fun hx => hx ▸ hf x, fun hx => Option.some.inj ((hf x).symm.trans hx)⟩)).trans
      (Γ.trivalent v)
  have := (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm.trans Nat.card_sigma
  rw [Finset.sum_congr rfl fun v _ => hfib v] at this
  simp at this
  omega

end Carrier

/-! ### Spines of the standard handlebody -/

variable {g : ℕ}

/-- The handlebody of genus `g` has Euler characteristic `1 - g`. -/
theorem hasEulerChar_standardHandlebody :
    HasEulerChar ↥(standardHandlebodyUnion [g]) (1 - g : ℤ) := by
  have hP : HasEulerChar ↥(BHMVPlanar.planarRegion g) (1 - g : ℤ) := by
    refine (StandardSurface.hasEulerChar_openRegion (g := g)).of_homeomorph
      (Complex.equivRealProdCLM.toHomeomorph.subtype fun z => ?_)
    simp [StandardSurface.openRegion, StandardSurface.planeFactor, HandlebodyProfile.factor,
      Option.forall, BHMVPlanar.planarRegion]
  have : ContractibleSpace openUnitInterval :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv openUnitInterval Unit
  refine (hP.of_homotopyEquiv (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
    (Homeomorph.prodUnique _ Unit).toHomotopyEquiv).symm).of_homeomorph
    { toFun := BHMVPlanar.thickenedRegionMap g
      invFun := BHMVPlanar.thickenedRegionInv g
      left_inv := BHMVPlanar.leftInverse_thickenedRegionInv g
      right_inv := BHMVPlanar.rightInverse_thickenedRegionInv g
      continuous_toFun := (BHMVPlanar.contMDiff_thickenedRegionMap g).continuous
      continuous_invFun := (BHMVPlanar.contMDiff_thickenedRegionInv g).continuous }

variable (Γ : EmbeddedTrivalentGraph ↥(standardHandlebodyUnion [g]))
  (hΓ : IsDeformationRetract Γ.carrier)

include hΓ

/-- A spine is connected and has Euler characteristic `1 - g`. -/
theorem isPreconnected_and_count : IsPreconnected Γ.carrier ∧ Γ.carrier.Nonempty ∧
    (Γ.numVertices : ℤ) + Nat.card {e : Fin Γ.numEdges // Γ.ends e = none} - Γ.numEdges =
      1 - g := by
  obtain ⟨H, h0, h1, hfix⟩ := hΓ
  have hpc : IsPathConnected (univ : Set ↥(standardHandlebodyUnion [g])) := by
    have := (isPathConnected_univ (X := BHMVPlanar.planarRegion g × openUnitInterval)).image
      (BHMVPlanar.contMDiff_thickenedRegionMap g).continuous
    rwa [image_univ, (BHMVPlanar.rightInverse_thickenedRegionInv g).surjective.range_eq] at this
  have himg : (fun x => H (1, x)) '' univ = Γ.carrier :=
    subset_antisymm (image_subset_iff.2 fun x _ => h1 x) fun a ha => ⟨a, trivial, hfix a ha⟩
  have hc : IsPathConnected Γ.carrier := himg ▸ hpc.image (by fun_prop)
  refine ⟨hc.isConnected.isPreconnected, hc.nonempty, ?_⟩
  have hsym : ContinuousMap.Homotopy (ContinuousMap.id _)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Γ.carrier, _)).comp
        ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩) :=
    { toContinuousMap := H
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  exact (Γ.hasEulerChar_carrier.of_homotopyEquiv
    { toFun := ⟨Subtype.val, continuous_subtype_val⟩
      invFun := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
      left_inv := by
        rw [show (⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩ : C(_, Γ.carrier)).comp
          ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id _ from
            ContinuousMap.ext fun a => Subtype.ext (hfix a.1 a.2)]
      right_inv := ⟨hsym.symm⟩ }).unique hasEulerChar_standardHandlebody

/-- A spine in genus at least two has no circle. -/
theorem ends_ne_none_of_two_le (hg : 2 ≤ g) (e : Fin Γ.numEdges) : Γ.ends e ≠ none := fun he => by
  obtain ⟨hc, -, hχ⟩ := Γ.isPreconnected_and_count hΓ
  obtain ⟨hV, hE⟩ := Γ.eq_circle_of_isPreconnected hc he
  have : Nonempty {e : Fin Γ.numEdges // Γ.ends e = none} := ⟨⟨e, he⟩⟩
  have h1 : Nat.card {e : Fin Γ.numEdges // Γ.ends e = none} = 1 :=
    le_antisymm ((Finite.card_subtype_le _).trans (by simp [hE])) Nat.card_pos
  omega

/-- A spine is connected as a graph. -/
theorem isVertexConnected_of_retract : Γ.IsVertexConnected :=
  Γ.isVertexConnected_of_isPreconnected (Γ.isPreconnected_and_count hΓ).1

/-- A spine in genus at least two has `2g - 2` vertices. -/
theorem numVertices_add_two (hg : 2 ≤ g) : Γ.numVertices + 2 = 2 * g := by
  have hn := Γ.ends_ne_none_of_two_le hΓ hg
  obtain ⟨-, -, hχ⟩ := Γ.isPreconnected_and_count hΓ
  have : IsEmpty {e : Fin Γ.numEdges // Γ.ends e = none} := ⟨fun e => hn e.1 e.2⟩
  rw [Nat.card_of_isEmpty] at hχ
  have := Γ.two_mul_numEdges hn
  omega

/-- A spine in genus at least two has one edge fewer than its vertices and the genus. -/
theorem numEdges_add_one (hg : 2 ≤ g) : Γ.numEdges + 1 = Γ.numVertices + g := by
  have := Γ.numVertices_add_two hΓ hg
  have := Γ.two_mul_numEdges (Γ.ends_ne_none_of_two_le hΓ hg)
  omega

end Canon.EmbeddedTrivalentGraph

namespace Canon.EmbeddedTrivalentGraph

/-- A spine of a solid torus is a circle. -/
theorem numVertices_eq_zero_and_numEdges_eq_one
    (Γ : EmbeddedTrivalentGraph ↥(standardHandlebodyUnion [1]))
    (hΓ : IsDeformationRetract Γ.carrier) : Γ.numVertices = 0 ∧ Γ.numEdges = 1 := by
  obtain ⟨hc, ⟨x, hx⟩, hχ⟩ := Γ.isPreconnected_and_count hΓ
  by_cases hn : ∃ e, Γ.ends e = none
  · obtain ⟨e, he⟩ := hn
    exact Γ.eq_circle_of_isPreconnected hc he
  · have hn' : ∀ e, Γ.ends e ≠ none := fun e he => hn ⟨e, he⟩
    have : IsEmpty {e : Fin Γ.numEdges // Γ.ends e = none} := ⟨fun e => hn ⟨e.1, e.2⟩⟩
    rw [Nat.card_of_isEmpty] at hχ
    have := Γ.two_mul_numEdges hn'
    rcases hx with ⟨v, -⟩ | hx
    · exact absurd v.2 (by omega)
    · obtain ⟨e, -⟩ := mem_iUnion.1 hx
      exact absurd e.2 (by omega)

end Canon.EmbeddedTrivalentGraph

end

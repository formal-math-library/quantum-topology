/-
Tests for closed lollipop trees.
-/
import Canon.Published3.WRT.ClosedLollipopTree
import Canon.Lemmas.Links3.WRT.TrivalentGraph
import Canon.Lemmas.Skein.StripGraph.PlaneRing
import Canon.WRT.LollipopTree.Sanity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tests for closed lollipop trees

* As an abstract graph of genus at least two, a closed lollipop tree has `2 g - 2` vertices and
  `3 g - 3` edges, and without its loops it is a tree.
* A disc with holes that retracts onto such a graph makes it a closed lollipop tree.
* Examples: the round loop of the annulus, two loops joined by a stick and three loops whose sticks
  meet in a vertex, of genus one, two and three.
* Non-examples: two loops joined through a further cycle, a graph of two pieces, a loop with a stick
  to a univalent vertex, the theta graph, and the round loop in the plane, which is one only as an
  abstract graph.
-/

namespace Published3.WRT.ClosedLollipopTreeSanity

open scoped Manifold
open Skein Skein.StripGraph Skein.StripGraphExamples _root_.WRT.LollipopTreeSanity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : StripGraph F nV nE} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}

/-- A closed lollipop tree is a single loop or has genus at least two, `2 g - 2` vertices, which are
trivalent, and `3 g - 3` edges. -/
theorem card_vertices_edges (h : IsClosedLollipopShape ends loop) : g = 1 ∧ nV = 1 ∧ nE = 1 ∨
    (2 ≤ g ∧ nV + 2 = 2 * g ∧ nE + 3 = 3 * g) ∧
      ∀ v, (Finset.univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card = 3 := by
  obtain ⟨⟨hc, h1⟩, -, h3 | ⟨hV, hE⟩⟩ := h
  · obtain ⟨v⟩ := hc.nonempty
    have h2 := v.pos
    have h4 := two_mul_card_edges_of_trivalent h3
    exact .inr ⟨by omega, h3⟩
  · exact .inl ⟨by omega, hV, hE⟩

/-- Without its loops a closed lollipop tree is a tree. -/
theorem isTree (h : IsClosedLollipopShape ends loop) :
    (SimpleGraph.fromRel fun v w => ∃ e, ends e false = v ∧ ends e true = w).IsTree := by
  obtain ⟨⟨hc, h1⟩, ⟨hl, h2⟩, -⟩ := h
  set T := SimpleGraph.fromRel fun v w => ∃ e, ends e false = v ∧ ends e true = w
  have h3 : T.edgeSet ⊆ (fun e => s(ends e false, ends e true)) '' (Set.range loop)ᶜ := by
    rintro ⟨v, w⟩ ⟨hne, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩
    · exact ⟨e, fun he => hne ((h2 e).2 he), rfl⟩
    · exact ⟨e, fun he => hne ((h2 e).2 he).symm, Sym2.eq_swap⟩
  have h4 : (Set.range loop)ᶜ.ncard + g = nE := by
    have := Set.ncard_add_ncard_compl (Set.range loop)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hl] at this
    simp at this ⊢
    omega
  have h5 := (Set.ncard_le_ncard h3).trans (Set.ncard_image_le (Set.toFinite _))
  have h6 := hc.card_vert_le_card_edgeSet_add_one
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have h7 : Nat.card T.edgeSet = T.edgeSet.ncard := rfl
  rw [Nat.card_fin] at h6 ⊢
  omega

/-- A disc with `g` holes that retracts onto the graph makes it a closed lollipop tree. -/
theorem isClosedLollipopTree_of_shape (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) (h : IsClosedLollipopShape G.ends loop) :
    IsClosedLollipopTree G loop := by
  have h0 := card_vertices_edges h
  have h1 (v : Fin nV) : (G.halfEdges v).card ≠ 1 := by
    rcases h0 with ⟨-, rfl, rfl⟩ | ⟨-, h3⟩
    · have : G.halfEdges v = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
      simp [this]
    · exact ((h3 v).trans_ne (by norm_num))
  exact ⟨⟨hF, hG, h.2.1.1, h.2.1.2, h0.imp_right fun h2 => ⟨.inl h2.1.1, fun v => .inl (h2.2 v)⟩,
    fun ⟨v, hv⟩ => absurd hv (h1 v)⟩, h1⟩

/-- A closed lollipop tree has positive genus: the surface is no disc. -/
theorem genus_pos (h : IsClosedLollipopTree G loop) : 0 < g :=
  _root_.WRT.LollipopTreeSanity.genus_pos h.1 h.2

/-! ### Examples -/

/-- The round loop in the annulus is a closed lollipop tree of genus one. -/
theorem isClosedLollipopTree_ring : IsClosedLollipopTree ring (id : Fin 1 → Fin 1) :=
  ⟨isLollipopTree_ring, fun v => by
    rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]
    norm_num⟩

/-- Two loops joined by a stick are a closed lollipop tree of genus two. -/
theorem isClosedLollipopTree_two :
    IsClosedLollipopTree LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) :=
  ⟨isLollipopTree_two, by simp only [halfEdges, LollipopTwoGraph.graph]; decide⟩

/-- Three loops whose sticks meet in a vertex are a closed lollipop tree of genus three. -/
theorem isClosedLollipopTree_three :
    IsClosedLollipopTree LollipopThreeGraph.graph (![0, 1, 2] : Fin 3 → Fin 6) :=
  ⟨isLollipopTree_three, by simp only [halfEdges, LollipopThreeGraph.graph]; decide⟩

/-- The abstract graph of two loops joined by a stick. -/
theorem isClosedLollipopShape_two : IsClosedLollipopShape
    (![fun _ => 0, fun _ => 1, fun b => if b then 1 else 0] : Fin 3 → Bool → Fin 2) ![0, 1] := by
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, ?_⟩, .inl (by decide)⟩
  simp only [Set.mem_range]
  decide

/-! ### Non-examples -/

/-- Two loops whose sticks end on a further cycle, of two edges, are no closed lollipop tree: the
first Betti number is three. -/
theorem not_isClosedLollipopShape_cycle : ¬ IsClosedLollipopShape
    (![fun _ => 0, fun _ => 3, fun b => if b then 1 else 0, fun b => if b then 1 else 2,
      fun b => if b then 1 else 2, fun b => if b then 2 else 3] : Fin 6 → Bool → Fin 4)
    ![0, 1] := fun h =>
  absurd h.1.2 (by decide)

/-- The disjoint union of this graph and of two loops joined by a stick is none either, although it
has as many vertices and edges as one with four loops. -/
theorem not_isClosedLollipopShape_disconnected : ¬ IsClosedLollipopShape
    (![fun _ => 0, fun _ => 3, fun _ => 4, fun _ => 5, fun b => if b then 1 else 0,
      fun b => if b then 1 else 2, fun b => if b then 1 else 2, fun b => if b then 2 else 3,
      fun b => if b then 4 else 5] : Fin 9 → Bool → Fin 6) ![0, 1, 2, 3] := fun h =>
  absurd h.1.1 (by decide)

/-- A loop with a stick to a univalent vertex is a lollipop tree, but no closed one. -/
theorem not_isClosedLollipopTree_stick :
    ¬ IsClosedLollipopTree StickGraph.graph (![0] : Fin 1 → Fin 2) := fun h =>
  h.2 1 (by simp only [halfEdges, StickGraph.graph]; decide)

/-- The theta graph is no closed lollipop tree: it has no loops. -/
theorem not_isClosedLollipopTree_theta (loop : Fin g → Fin 3) :
    ¬ IsClosedLollipopTree (ladder 3 le_rfl) loop := fun h =>
  not_isLollipopTree_theta loop h.1

/-- The plane is no annulus. -/
theorem isEmpty_plane_homeomorph :
    IsEmpty (EuclideanSpace ℝ (Fin 2) ≃ₜ interior (Manifold3.discWithHoles 1)) := by
  refine ⟨fun e => ?_⟩
  have hI : ∀ z : ℂ, z ∈ interior (Manifold3.discWithHoles 1) ↔ 1 / 4 < ‖z‖ ∧ ‖z‖ < 2 := by
    intro z
    rw [Manifold3.interior_discWithHoles]
    simp [and_comm]; norm_num
  let core : C(Circle, interior (Manifold3.discWithHoles 1)) :=
    ⟨fun z => ⟨z, (hI z).2 (by rw [Circle.norm_coe]; norm_num)⟩, by fun_prop⟩
  let angle : C(interior (Manifold3.discWithHoles 1), Circle) :=
    Surface.Disc.directionFrom 0 ⟨Subtype.val, continuous_subtype_val⟩ fun z h => by
      have := ((hI z).1 z.2).1
      rw [show (z : ℂ) = 0 from h, norm_zero] at this
      linarith
  have : ContractibleSpace (interior (Manifold3.discWithHoles 1)) := e.symm.contractibleSpace
  refine Circle.not_nullhomotopic_of_comp_eq_id core angle (fun z => Circle.ext ?_)
    ((id_nullhomotopic _).comp_left core)
  change ((z : ℂ) - 0) / ‖(z : ℂ) - 0‖ = z
  rw [sub_zero, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The round loop in the plane is a closed lollipop tree as an abstract graph. -/
theorem isClosedLollipopShape_planeRing :
    IsClosedLollipopShape planeRing.ends (id : Fin 1 → Fin 1) :=
  ⟨⟨(SimpleGraph.connected_iff _).2 ⟨fun v w => by rw [Subsingleton.elim v w], ⟨0⟩⟩, rfl⟩,
    ⟨Function.injective_id, fun e => ⟨fun _ => ⟨e, rfl⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    .inr ⟨rfl, rfl⟩⟩

/-- It is no closed lollipop tree in the plane, which does not retract onto it. -/
theorem not_isClosedLollipopTree_planeRing :
    ¬ IsClosedLollipopTree planeRing (id : Fin 1 → Fin 1) := fun h =>
  h.1.1.elim isEmpty_plane_homeomorph.false

end Published3.WRT.ClosedLollipopTreeSanity

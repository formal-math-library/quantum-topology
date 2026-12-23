import Canon.Lemmas.Topology.PiecewiseLinear.EulerBoundary
import Canon.Lemmas.Topology.SpineModels.ConedSphere
import Canon.Lemmas.Topology.SpineModels.Dimension
import Canon.Lemmas.Topology.SpineModels.EulerSums
import Canon.Lemmas.Topology.SpineModels.PinchedBalls
import Canon.Lemmas.Topology.SpineModels.SolidCore
import Canon.Lemmas.Topology.SquareNotInGraph
import Canon.Models.BipyramidSpines
import Canon.Models.SpineMoveInManifold
import Canon.Models.SpineMoveInverse
import Canon.Models.SpineMoveWhisker
import Canon.Models.SuspendedTetrahedronGraph
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Canon.Topology.PiecewiseLinear.Spine
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.DualOfDouble
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.FoldedTetrahedron
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SphereGluings
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.TetraBoundary

/-!
# Tests for spines and their moves

* Spines: the cone point is a spine of a coned ball and of the boundary of the 4-simplex, but no
  special one; a spine of a manifold with boundary is connected and has its Euler characteristic, so
  neither the empty set nor a sphere inside the ball is a spine of it; a spine of a closed manifold
  has Euler characteristic one; neither the ball itself nor its boundary is a spine of it, nor a
  closed manifold one of itself; two balls with one common point, which form no manifold, have no
  spine, although they collapse; the truncated double of a tetrahedron has a special spine with two
  vertices, which is no special spine of the ball; the boundary of a tetrahedron, simple, is a
  special spine of nothing; a solid tetrahedron inside a ball is a spine of it, but special spines
  have no tetrahedra.
* Bipyramids: an example; the apices differ, and the segment between them has to pass through
  the interior of the middle triangle, so that neither apex lies between the other and it.
* Moves: in one bipyramid the two butterflies become the three by a 2–3 move and the three the
  two by a 3–2 move, also inside a larger polyhedron, the rest of which stays, the two pieces
  meeting the boundary in one graph; a special spine of the 3-sphere without five balls with four
  vertices becomes one with five; the moves trade two vertices for three, so a special polyhedron
  with just two admits no 3–2 move, and the dual spine of one folded tetrahedron, which has one
  vertex, admits no move at all; each move undoes the other, and keeps it true that
  every clopen part has a vertex; the pieces contain the centres of their tetrahedra, the three
  contain the middle of the new edge, neither contains a corner; no move starts from or ends in a
  finite set, and none starts from the graph on the boundary; the result of a move is compact; in a
  bipyramid the complements of the two pieces are homeomorphic relative to the boundary, so after a
  move inside a manifold the complement is still a collar; a piece glued in again stays where it
  was, so an isolated point stays one.
-/

namespace SpineSanity

open Set Geometry Geometry.SimplicialComplex

section Spines

open SpineModels

/-- The cone point is a spine of the coned ball. -/
theorem isSpine_apex : (realise cone).IsSpine (realise apex).space := by
  refine ⟨by convert isCombinatorialManifoldWithBoundary_cone_sphere.1 <;> rfl,
    isConnected_cone_sphere.1, .inl ⟨?_, ?_, polyhedronCollapses_cone⟩⟩ <;> rw [boundary_cone]
  exacts [nonempty_space_rim, space_apex_subset]

/-- The boundary of the 4-simplex is closed, and with one open ball removed it has a spine at the
opposite corner. -/
theorem isSpine_closed :
    ((realise sphere).boundary 3).space = ∅ ∧ (realise sphere).IsSpine (realise apex).space := by
  obtain ⟨-, -, h⟩ := isSpine_apex
  refine ⟨space_boundary_sphere,
    by convert isCombinatorialManifoldWithBoundary_cone_sphere.2 <;> rfl,
    isConnected_cone_sphere.2, .inr ⟨space_boundary_sphere, realise cone, realise facet,
      isCombinatorialBall_facet, space_facet_subset,
      by convert isCombinatorialManifoldWithBoundary_cone_sphere.1 <;> rfl, ?_, ?_⟩⟩
  · rw [boundary_facet, space_sphere_diff]
  · exact h.resolve_right fun h => nonempty_space_rim.ne_empty (boundary_cone ▸ h.1)

/-- A spine of a manifold with boundary is connected, and a complex on it has the Euler
characteristic of the manifold. -/
theorem isConnected_and_euler_of_isSpine :
    ∀ (n : ℕ) (M T : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hM : M.faces.Finite)
      (hT : T.faces.Finite), (M.boundary 3).space.Nonempty → M.IsSpine T.space →
        IsConnected T.space ∧ ∑ s ∈ hM.toFinset, (-1 : ℤ) ^ (s.card - 1) =
          ∑ s ∈ hT.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  rintro n M T hM hT hb ⟨-, hc, ⟨-, -, h⟩ | ⟨he, -⟩⟩
  · exact ⟨(HandleCalculus.isConnected_iff_of_polyhedronCollapses h).1 hc,
      HandleCalculus.euler_sum_eq_of_polyhedronCollapses hM hT h⟩
  · exact absurd he hb.ne_empty

/-- A complex on a spine of a closed manifold has Euler characteristic one: exactly one ball is
removed, so neither a circle nor a 2-sphere is a spine of the 3-sphere. -/
theorem euler_of_isSpine_closed :
    ∀ (n : ℕ) (M T : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hT : T.faces.Finite),
      (M.boundary 3).space = ∅ → M.IsSpine T.space →
        ∑ s ∈ hT.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  rintro n M T hT hM ⟨hm, -, ⟨h, -⟩ | ⟨-, N, B, hB, hBM, hN, hNs, -, -, h⟩⟩
  · exact absurd hM h.ne_empty
  · exact (HandleCalculus.euler_sum_eq_of_polyhedronCollapses hN.1 hT h).symm.trans
      (euler_sum_eq_one_of_ball_removed hm hM hB hBM hNs hN.1)

/-- The empty set is no spine of the ball. -/
theorem not_isSpine_empty : ¬(realise cone).IsSpine ∅ := by
  rintro ⟨-, hc, ⟨-, -, h⟩ | ⟨h, -⟩⟩
  · exact not_nonempty_empty (HandleCalculus.nonempty_of_polyhedronCollapses h hc.nonempty)
  · exact nonempty_space_rim.ne_empty (boundary_cone ▸ h)

/-- Neither the ball nor its boundary is a spine of it: a spine lies in the interior. -/
theorem not_isSpine_cone_rim :
    ¬(realise cone).IsSpine (realise cone).space ∧
      ¬(realise cone).IsSpine (realise rim).space := by
  constructor <;> rintro ⟨-, -, ⟨-, h, -⟩ | ⟨h, -⟩⟩ <;> rw [boundary_cone] at h
  · exact (h (space_rim_subset nonempty_space_rim.some_mem)).2 nonempty_space_rim.some_mem
  · exact nonempty_space_rim.ne_empty h
  · exact (h nonempty_space_rim.some_mem).2 nonempty_space_rim.some_mem
  · exact nonempty_space_rim.ne_empty h

/-- A sphere inside the ball is no spine of it, although the ball without a smaller one inside the
sphere collapses onto the sphere: no ball is removed from a manifold with boundary. -/
theorem not_isSpine_middle :
    middle.space ⊆ (realise cone).space \ ((realise cone).boundary 3).space ∧
      ¬(realise cone).IsSpine middle.space := by
  rw [boundary_cone]
  refine ⟨space_middle_subset, fun h => ?_⟩
  have := (isConnected_and_euler_of_isSpine 5 _ _ (finite_faces_realise cone) finite_faces_middle
    (boundary_cone ▸ nonempty_space_rim) h).2
  rw [euler_sum_cone, euler_sum_middle] at this
  exact absurd this (by decide)

/-- A closed manifold is no spine of itself. -/
theorem not_isSpine_closed_self : ¬(realise sphere).IsSpine (realise sphere).space := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, N, B, -, -, -, hN, ⟨y, hy⟩, h, -⟩⟩
  · exact h.ne_empty space_boundary_sphere
  · obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    exact (h (hN.subset (N.convexHull_subset_space hs.1 hys)).1).2 hy

/-- Two balls with one common point collapse onto a point off their boundary, but they form no
manifold: its boundary would have Euler characteristic two, and theirs has three.  So no set is a
spine of them. -/
theorem collapses_and_not_isSpine_pinchedBalls :
    PolyhedronCollapses (realise PinchedBalls.whole).space (realise PinchedBalls.apex).space ∧
      ∀ P, ¬(realise PinchedBalls.whole).IsSpine P := by
  refine ⟨PinchedBalls.polyhedronCollapses_whole, fun P ⟨hmanifold, _⟩ => ?_⟩
  have hfin : ((realise PinchedBalls.whole).boundary 3).faces.Finite :=
    PinchedBalls.boundary_whole ▸ finite_faces_realise _
  have h := hmanifold.euler_sum (finite_faces_realise _) hfin
  simp only [PinchedBalls.boundary_whole, PinchedBalls.euler_sum_whole_spheres] at h
  norm_num at h

/-- The cone point is a spine but no special spine. -/
theorem not_isSpecialSpine_apex : ¬(realise cone).IsSpecialSpine (realise apex) := by
  rintro ⟨h, -⟩
  rw [space_apex] at h
  exact not_isSpecialPolyhedron_singleton _ h

/-- A special spine with two vertices. -/
theorem exists_isSpecialSpine :
    (realise TruncatedDouble.whole).IsSpecialSpine (realise TruncatedDouble.dual) ∧
      (spineVertices (realise TruncatedDouble.dual).space).Nontrivial :=
  ⟨TruncatedDouble.isSpecialSpine_dual, TruncatedDouble.nontrivial_vertices_dual⟩

/-- A special polyhedron need not be a special spine of a given manifold: the one with two vertices
is none of the ball, as their Euler characteristics differ. -/
theorem not_isSpecialSpine_cone :
    IsSpecialPolyhedron (realise TruncatedDouble.dual).space ∧
      ¬(realise cone).IsSpecialSpine (realise TruncatedDouble.dual) := by
  refine ⟨TruncatedDouble.isSpecialSpine_dual.1, ?_⟩
  rintro ⟨-, Q, hQ, ⟨e⟩⟩
  have h := HandleCalculus.euler_sum_eq_of_plEquiv e (finite_faces_realise _) e.isPLMap_invFun.1
  rw [TruncatedDouble.euler_sum_dual, ← (isConnected_and_euler_of_isSpine 5 _ _
    (finite_faces_realise cone) e.isPLMap_invFun.1 (boundary_cone ▸ nonempty_space_rim) hQ).2,
    euler_sum_cone] at h
  exact absurd h (by decide)

/-- Simple is not enough: the boundary of a tetrahedron is a simple polyhedron and a special spine
of nothing. -/
theorem not_isSpecialSpine_tetraBoundary :
    IsSimpleSpine (realise tetraBoundary).space ∧
      ∀ (n : ℕ) (M : Geometry.SimplicialComplex ℝ (Fin n → ℝ)),
        ¬M.IsSpecialSpine (realise tetraBoundary) :=
  ⟨simple_not_special_tetraBoundary.1, fun _ _ h => simple_not_special_tetraBoundary.2 h.1⟩

/-- A spine may be solid: a triangulated tetrahedron collapses onto a smaller one inside it. -/
theorem isSpine_solid :
    (realise SolidCore.whole).IsSpine (realise SolidCore.core).space ∧
      ∃ s ∈ (realise SolidCore.core).faces, s.card = 4 := by
  refine ⟨⟨by convert SolidCore.isCombinatorialManifoldWithBoundary_whole <;> rfl,
    SolidCore.isConnected_whole, .inl ⟨SolidCore.boundary_whole.1, SolidCore.boundary_whole.2,
      SolidCore.polyhedronCollapses_whole⟩⟩, ?_⟩
  exact ⟨_, image_corner_mem_faces_iff.2 (show ({4, 5, 6, 7} : Finset (Fin 8)) ∈ _ from
    ⟨by simp, by decide⟩), Finset.card_image_of_injective _ corner_injective⟩

/-- A special spine has only vertices, edges and triangles, and so has the spine in `M` that it is
PL homeomorphic to: a bound on the dimension of spines would not change the special ones. -/
theorem card_le_three_of_isSpecialSpine :
    ∀ (m n : ℕ) (M : Geometry.SimplicialComplex ℝ (Fin m → ℝ))
      (P : Geometry.SimplicialComplex ℝ (Fin n → ℝ)), M.IsSpecialSpine P →
        (∀ s ∈ P.faces, s.card ≤ 3) ∧ ∃ Q : Geometry.SimplicialComplex ℝ (Fin m → ℝ),
          M.IsSpine Q.space ∧ (∀ s ∈ Q.faces, s.card ≤ 3) ∧ Nonempty (PLEquiv P Q) := by
  rintro m n M P ⟨hP, Q, hQ, ⟨e⟩⟩
  exact ⟨fun s => card_le_three_of_isSimpleSpine hP.1 (.refl _), Q, hQ,
    fun s => card_le_three_of_isSimpleSpine hP.1 e.toHomeomorph.symm, ⟨e⟩⟩

end Spines

section Bipyramids

/-- The bipyramid on three points of a plane and two points on opposite sides. -/
theorem exists_bipyramid :
    ∃ b : Bipyramid, b.a = ![1, 0, 0] ∧ b.c = ![0, 1, 0] ∧ b.d = ![-1, -1, 0] ∧
      b.p = ![0, 0, 1] ∧ b.q = ![0, 0, -1] :=
  ⟨BipyramidSpines.model, rfl, rfl, rfl, rfl, rfl⟩

/-- The apices differ. -/
theorem apices_ne : ∀ b : Bipyramid, b.p ≠ b.q := by
  intro b h
  obtain ⟨t, α, β, γ, -, -, -, -, -, hsum, heq⟩ := b.crosses
  rw [← h, ← add_smul, sub_add_cancel, one_smul] at heq
  have h0 := affineIndependent_iff.1 b.affineIndependent Finset.univ ![1, -α, -β, -γ]
    (by simp [Fin.sum_univ_four]; linarith)
    (by simp [Fin.sum_univ_four, heq]; abel) 0 (Finset.mem_univ _)
  simp at h0

/-- An apex beyond the other on one side of the middle triangle makes no bipyramid. -/
theorem not_bipyramid_same_side :
    ∀ b : Bipyramid, b.a = ![1, 0, 0] → b.c = ![0, 1, 0] → b.d = ![-1, -1, 0] →
      b.p = ![0, 0, 1] → b.q ≠ ![0, 0, 3] := by
  intro b ha hc hd hp hq
  obtain ⟨t, α, β, γ, ht, -, -, -, -, -, heq⟩ := b.crosses
  have := congrFun heq 2
  simp [ha, hc, hd, hp, hq] at this
  linarith

/-- An apex between the other and the middle triangle makes no bipyramid. -/
theorem not_bipyramid_between :
    ∀ b : Bipyramid, b.a = ![1, 0, 0] → b.c = ![0, 1, 0] → b.d = ![-1, -1, 0] →
      b.p = ![0, 0, 1] → b.q ≠ ![0, 0, 1 / 2] := by
  intro b ha hc hd hp hq
  obtain ⟨t, α, β, γ, -, ht, -, -, -, -, heq⟩ := b.crosses
  have := congrFun heq 2
  simp [ha, hc, hd, hp, hq] at this
  linarith

/-- The second apex lies off the plane of the middle triangle too. -/
theorem affineIndependent_second : ∀ b : Bipyramid, AffineIndependent ℝ ![b.q, b.a, b.c, b.d] :=
  SpineMoveVertices.affineIndependent_lower

/-- A segment of apices through an edge of the middle triangle makes no bipyramid. -/
theorem not_bipyramid_through_edge :
    ∀ b : Bipyramid, b.a = ![1, 0, 0] → b.c = ![0, 1, 0] → b.d = ![-1, -1, 0] →
      b.p = ![0, 0, 1] → b.q ≠ ![1, 1, -1] := by
  intro b ha hc hd hp hq
  obtain ⟨t, α, β, γ, -, -, -, -, hγ, hsum, heq⟩ := b.crosses
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  simp [ha, hc, hd, hp, hq] at h0 h1 h2
  linarith

/-- The middle of the new edge lies on the spine of the three tetrahedra. -/
theorem midpoint_mem_dualThree : ∀ b : Bipyramid, (1 / 2 : ℝ) • (b.p + b.q) ∈ b.dualThree :=
  fun b => Or.inl <| Or.inl <| mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2,
    mem_iUnion.2 ⟨⟨by decide, by decide, by decide⟩, subset_convexHull ℝ _ (by simp)⟩⟩⟩⟩

/-- The centre of the second tetrahedron lies on the spine of the two. -/
theorem centre_mem_dualTwo :
    ∀ b : Bipyramid, (1 / 4 : ℝ) • (b.q + b.a + b.c + b.d) ∈ b.dualTwo :=
  fun b => Or.inr <| mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2,
    mem_iUnion.2 ⟨⟨by decide, by decide, by decide⟩, subset_convexHull ℝ _ (by simp)⟩⟩⟩⟩

/-- The spines of the triangulations contain no corner. -/
theorem apex_not_mem_duals :
    ∀ b : Bipyramid, b.a = ![1, 0, 0] → b.c = ![0, 1, 0] → b.d = ![-1, -1, 0] →
      b.p = ![0, 0, 1] → b.q = ![0, 0, -1] → b.p ∉ b.dualTwo ∧ b.p ∉ b.dualThree := by
  intro b ha hc hd hp hq
  have key : ∀ e : Fin 4 → Fin 3 → ℝ, (∀ i, e i 2 ≤ 1) → (∀ i j, i ≠ j → e i 2 + e j 2 < 2) →
      ∀ v ∈ butterfly e, v 2 < 1 := by
    intro e he he' v hv
    simp only [butterfly, mem_iUnion] at hv
    obtain ⟨i, j, k, ⟨hij, hik, hjk⟩, hv⟩ := hv
    refine convexHull_min (t := {v : Fin 3 → ℝ | v 2 < 1}) ?_ ?_ hv
    · have h01 := he' 0 1 (by decide)
      have := he 2
      have := he 3
      have := he' i j hij
      have := he k
      simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · exact convex_halfSpace_lt (LinearMap.proj 2).isLinear 1
  have hpz : b.p 2 = 1 := by simp [hp]
  simp only [Bipyramid.dualTwo, Bipyramid.dualThree, mem_union, not_or]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    refine fun h => (key _ ?_ ?_ _ h).ne hpz <;>
    simp [Fin.forall_fin_succ, ha, hc, hd, hp, hq] <;> norm_num

end Bipyramids

section Moves

/-- In a bipyramid the spine of two tetrahedra becomes the spine of three by a 2–3 move. -/
theorem exists_isSpineMoveTwoThree :
    ∃ (b : Bipyramid) (P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      b.a = ![1, 0, 0] ∧ b.c = ![0, 1, 0] ∧ b.d = ![-1, -1, 0] ∧ b.p = ![0, 0, 1] ∧
        b.q = ![0, 0, -1] ∧ P.space = b.dualTwo ∧ P'.space = b.dualThree ∧ IsSpineMoveTwoThree P P' :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, BipyramidSpines.space_two, BipyramidSpines.space_three,
    BipyramidSpines.isSpineMoveTwoThree_model⟩

/-- In a bipyramid the spine of three tetrahedra becomes the spine of two by a 3–2 move. -/
theorem exists_isSpineMoveThreeTwo :
    ∃ (b : Bipyramid) (P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      b.a = ![1, 0, 0] ∧ b.c = ![0, 1, 0] ∧ b.d = ![-1, -1, 0] ∧ b.p = ![0, 0, 1] ∧
        b.q = ![0, 0, -1] ∧ P.space = b.dualThree ∧ P'.space = b.dualTwo ∧ IsSpineMoveThreeTwo P P' :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, BipyramidSpines.space_three, BipyramidSpines.space_two,
    BipyramidSpines.isSpineMoveThreeTwo_model⟩

/-- A move changes only a piece of a larger polyhedron: with a segment attached to the two
butterflies at the middle of an edge and pointing out of the bipyramid, the segment stays. -/
theorem exists_isSpineMove_inside_larger :
    ∃ (b : Bipyramid) (P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      b.a = ![1, 0, 0] ∧ b.c = ![0, 1, 0] ∧ b.d = ![-1, -1, 0] ∧ b.p = ![0, 0, 1] ∧
        b.q = ![0, 0, -1] ∧ P.space = b.dualTwo ∪ segment ℝ ![1 / 2, 0, 1 / 2] ![1, 0, 1] ∧
          P'.space = b.dualThree ∪ segment ℝ ![1 / 2, 0, 1 / 2] ![1, 0, 1] ∧
            P.space ≠ b.dualTwo ∧ P'.space ≠ b.dualThree ∧
              IsSpineExchange b.solid b.dualTwo b.dualThree P P' ∧ IsSpineMoveTwoThree P P' ∧
                IsSpineMoveThreeTwo P' P := by
  open SpineMoveWhisker in
  refine ⟨_, twoWhisker, threeWhisker, rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun h => ?_, fun h => ?_,
    isSpineExchange_twoWhisker, isSpineMoveTwoThree_whisker, isSpineMoveThreeTwo_whisker⟩
  · rw [space_twoWhisker, foot_eq.1, foot_eq.2]
  · rw [space_threeWhisker, foot_eq.1, foot_eq.2]
  · exact tip_not_mem.1 (h ▸ space_twoWhisker ▸ Or.inr (right_mem_segment ℝ _ _))
  · exact tip_not_mem.2 (h ▸ space_threeWhisker ▸ Or.inr (right_mem_segment ℝ _ _))

/-- The bipyramid without one piece and the bipyramid without the other are homeomorphic by a map
that fixes the boundary: a move does not change what the spine is a spine of. -/
theorem exists_homeomorph_complements :
    ∃ φ : ↥(BipyramidSpines.model.solid \ BipyramidSpines.model.dualTwo) ≃ₜ
        ↥(BipyramidSpines.model.solid \ BipyramidSpines.model.dualThree),
      ∀ x : ↥(BipyramidSpines.model.solid \ BipyramidSpines.model.dualTwo),
        (x : Fin 3 → ℝ) ∈ frontier BipyramidSpines.model.solid → (φ x : Fin 3 → ℝ) = x :=
  BipyramidSpines.exists_homeomorph_complements

/-- `P` lies off the boundary of `M`, and its complement is an open collar of the boundary, like that
of a spine. -/
def HasCollar {n : ℕ} (M P : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) : Prop :=
  P.space ⊆ M.space \ (M.boundary 3).space ∧
    Nonempty (↥(M.space \ P.space) ≃ₜ ↥(M.boundary 3).space × ↥(Ico (0 : ℝ) 1))

/-- `f` embeds the bipyramid `b` in `M` off the boundary, and there `b` meets `P` in the dual spine of
its two tetrahedra. -/
def MeetsInDualTwo {n : ℕ} (M P : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (b : Bipyramid)
    (f : (Fin 3 → ℝ) → Fin n → ℝ) : Prop :=
  InjOn f b.solid ∧ ContinuousOn f b.solid ∧ IsPLEmbeddingOn b.dualTwo f ∧
    IsPLEmbeddingOn b.dualThree f ∧ f '' b.solid ⊆ M.space \ (M.boundary 3).space ∧
      IsOpen ((↑) ⁻¹' (f '' (b.solid \ frontier b.solid)) : Set M.space) ∧
        f '' b.solid ∩ P.space = f '' b.dualTwo

/-- The source's move: a bipyramid in the interior of `M` meets a polyhedron, whose complement is a
collar of the boundary, in the dual spine of two tetrahedra.  With the dual spine of three in its
place there is a 2–3 move, back a 3–2 move, and the complement is a collar again. -/
theorem isSpineMove_inside :
    ∀ (n : ℕ) (M P P' R : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
      (f : (Fin 3 → ℝ) → Fin n → ℝ), P.faces.Finite → P'.faces.Finite → R.faces.Finite →
      HasCollar M P → MeetsInDualTwo M P BipyramidSpines.model f →
      R.space = P.space \
        f '' (BipyramidSpines.model.dualTwo \ frontier BipyramidSpines.model.solid) →
      P'.space = f '' BipyramidSpines.model.dualThree ∪ R.space →
        IsSpineMoveTwoThree P P' ∧ IsSpineMoveThreeTwo P' P ∧ HasCollar M P' := by
  rintro n M P P' R f hP hP' hR ⟨hPM, hc⟩ ⟨hinj, hcont, htwo, hthree, hfX, hopen, hmeet⟩ hRs hP's
  obtain ⟨hmove, -, hnew⟩ := BipyramidSpines.isSpineRelBoundary_move hinj hcont htwo hthree hfX
    hopen hmeet hR hRs hP' hP's ⟨⟨P, hP, rfl⟩, hPM, hc⟩
  exact ⟨hmove, SpineMoveInverse.isSpineMoveTwoThree_iff.1 hmove, hnew⟩

/-- The two pieces are glued along one graph on the boundary of the bipyramid. -/
theorem duals_inter_frontier :
    BipyramidSpines.model.dualTwo ∩ frontier BipyramidSpines.model.solid =
      BipyramidSpines.model.dualThree ∩ frontier BipyramidSpines.model.solid := by
  rw [BipyramidSpines.dualTwo_inter_frontier, BipyramidSpines.dualThree_inter_frontier]

/-- A triangle of distinct centres is infinite, and so are both pieces. -/
theorem infinite_duals (b : Bipyramid) : b.dualTwo.Infinite ∧ b.dualThree.Infinite := by
  have seg : ∀ x y : Fin 3 → ℝ, x ≠ y → (segment ℝ x y).Infinite := fun x y h => by
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite (zero_lt_one' ℝ)).image (AffineMap.lineMap_injective ℝ h).injOn
  have hp : b.p ≠ b.q := apices_ne b
  have key : ∀ e : Fin 4 → Fin 3 → ℝ, ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (1 / 3 : ℝ) • (e i + e j + e k) ≠ (1 / 2 : ℝ) • (e i + e j) → (butterfly e).Infinite := by
    intro e i j k hij hik hjk hne
    refine (seg _ _ hne).mono fun v hv => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k,
      mem_iUnion.2 ⟨⟨hij, hik, hjk⟩, ?_⟩⟩⟩⟩
    exact convexHull_mono (by simp) (segment_subset_convexHull
      (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) hv)
  have hind := affineIndependent_iff.1 b.affineIndependent Finset.univ
  refine ⟨(key ![b.p, b.a, b.c, b.d] 0 1 2 (by decide) (by decide) (by decide) fun h => ?_).mono
    subset_union_left, ?_⟩
  · have h' : (-(1 / 6 : ℝ)) • b.p + (-(1 / 6 : ℝ)) • b.a + (1 / 3 : ℝ) • b.c = 0 := by
      linear_combination (norm := (simp; module)) h
    have := hind ![-(1 / 6), -(1 / 6), 1 / 3, 0] (by simp [Fin.sum_univ_four]; norm_num)
      (by simpa [Fin.sum_univ_four] using h') 2 (Finset.mem_univ _)
    simp at this
  · by_cases h : (1 / 3 : ℝ) • (b.p + b.q + b.a) = (1 / 2 : ℝ) • (b.p + b.q)
    · refine ((key ![b.p, b.q, b.a, b.c] 0 1 3 (by decide) (by decide) (by decide) fun h' => ?_).mono
        subset_union_left).mono subset_union_left
      simp only [Matrix.cons_val] at h'
      have hac : b.a = b.c := by
        linear_combination (norm := module) (3 : ℝ) • h - (3 : ℝ) • h'
      have := hind ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
        (by simp [Fin.sum_univ_four, hac]) 1 (Finset.mem_univ _)
      simp at this
    · exact ((key ![b.p, b.q, b.a, b.c] 0 1 2 (by decide) (by decide) (by decide)
        (by simpa using h)).mono subset_union_left).mono subset_union_left

/-- No move starts from a finite set and none ends in one. -/
theorem not_isSpineMove_of_finite :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), P.space.Finite ∨ P'.space.Finite →
      ¬IsSpineMoveTwoThree P P' ∧ ¬IsSpineMoveThreeTwo P P' := by
  intro P P' h
  constructor <;>
  · rintro ⟨b, f, g, k, ⟨hf, -⟩, hfP, -, ⟨hg, -⟩, -, hu, -, -⟩
    rcases h with h | h
    · first
        | exact (infinite_duals b).1 (Finite.of_finite_image (h.subset hfP) hf)
        | exact (infinite_duals b).2 (Finite.of_finite_image (h.subset hfP) hf)
    · first
        | exact (infinite_duals b).2 (Finite.of_finite_image (h.subset (hu ▸ subset_union_left)) hg)
        | exact (infinite_duals b).1 (Finite.of_finite_image (h.subset (hu ▸ subset_union_left)) hg)

/-- A 2–3 move starts from at least two vertices and ends with at least three. -/
theorem vertices_of_isSpineMoveTwoThree :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), IsSpineMoveTwoThree P P' →
      (∃ u : Fin 2 → P.space, Function.Injective u ∧ ∀ i, u i ∈ spineVertices P.space) ∧
        ∃ v : Fin 3 → P'.space, Function.Injective v ∧ ∀ i, v i ∈ spineVertices P'.space :=
  fun _ _ h => SpineMoveVertices.exists_vertices_of_isSpineMoveTwoThree h

/-- A 3–2 move starts from at least three vertices and ends with at least two. -/
theorem vertices_of_isSpineMoveThreeTwo :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), IsSpineMoveThreeTwo P P' →
      (∃ u : Fin 3 → P.space, Function.Injective u ∧ ∀ i, u i ∈ spineVertices P.space) ∧
        ∃ v : Fin 2 → P'.space, Function.Injective v ∧ ∀ i, v i ∈ spineVertices P'.space :=
  fun _ _ h => SpineMoveVertices.exists_vertices_of_isSpineMoveThreeTwo h

open SpineModels in
/-- A move between two special spines of one 3-manifold, the 3-sphere without five balls.  The first
has four vertices, the second five. -/
theorem exists_isSpineMove_isSpecialSpine :
    ∃ M P P' : Geometry.SimplicialComplex ℝ (Fin 52 → ℝ),
      M.IsSpecialSpine P ∧ M.IsSpecialSpine P' ∧ (spineVertices P.space).ncard = 4 ∧
        (spineVertices P'.space).ncard = 5 ∧ IsSpineMoveTwoThree P P' ∧ IsSpineMoveThreeTwo P' P :=
  ⟨puncturedSphere, fourSpine, fiveSpine,
    ⟨isSpecialPolyhedron_fourSpine.1, fourSpine, isSpine_fourSpine,
      ⟨.ofLinearBijOn finite_faces_fourSpine finite_faces_fourSpine LinearMap.id (bijOn_id _)⟩⟩,
    ⟨isSpecialPolyhedron_fiveSpine.1, fiveSpine, isSpine_fiveSpine, nonempty_plEquiv_self _⟩,
    isSpecialPolyhedron_fourSpine.2, isSpecialPolyhedron_fiveSpine.2, isSpineMoveTwoThree_fourSpine,
    SpineMoveInverse.isSpineMoveTwoThree_iff.1 isSpineMoveTwoThree_fourSpine⟩

open SpineModels in
/-- The dual spine of one folded tetrahedron, a special spine of the 3-sphere without two balls, has
one vertex, and no move starts from it or ends in it. -/
theorem exists_isSpecialSpine_without_moves :
    ∃ M P : Geometry.SimplicialComplex ℝ (Fin 17 → ℝ),
      M.IsSpecialSpine P ∧ (spineVertices P.space).ncard = 1 ∧
        ∀ (n : ℕ) (P' : Geometry.SimplicialComplex ℝ (Fin n → ℝ)), ¬IsSpineMoveTwoThree P P' ∧
          ¬IsSpineMoveThreeTwo P P' ∧ ¬IsSpineMoveTwoThree P' P ∧ ¬IsSpineMoveThreeTwo P' P := by
  obtain ⟨h, h1⟩ := isSpecialPolyhedron_oneSpine
  refine ⟨twicePuncturedSphere, oneSpine, ⟨h, oneSpine, isSpine_oneSpine, nonempty_plEquiv_self _⟩,
    h1, fun n P' => ?_⟩
  have key : ∀ {k : ℕ} (u : Fin (k + 2) → oneSpine.space), Function.Injective u →
      ¬∀ i, u i ∈ spineVertices oneSpine.space := fun u hu hv => by
    obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
    rw [hp] at hv
    exact absurd (hu ((hv 0).trans (hv 1).symm)) Fin.zero_ne_one
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨⟨u, hu, hv⟩, -⟩ := SpineMoveVertices.exists_vertices_of_isSpineMoveTwoThree hm
    exact key u hu hv
  · obtain ⟨⟨u, hu, hv⟩, -⟩ := SpineMoveVertices.exists_vertices_of_isSpineMoveThreeTwo hm
    exact key u hu hv
  · obtain ⟨-, u, hu, hv⟩ := SpineMoveVertices.exists_vertices_of_isSpineMoveTwoThree hm
    exact key u hu hv
  · obtain ⟨-, u, hu, hv⟩ := SpineMoveVertices.exists_vertices_of_isSpineMoveThreeTwo hm
    exact key u hu hv

/-- The suspended edge graph of a tetrahedron, a special polyhedron with two vertices, allows no
3–2 move and is the result of no 2–3 move. -/
theorem not_isSpineMove_suspension :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ),
      (Nonempty (P.space ≃ₜ SuspendedTetrahedronGraph.space) → ¬IsSpineMoveThreeTwo P P') ∧
        (Nonempty (P'.space ≃ₜ SuspendedTetrahedronGraph.space) →
          ¬IsSpineMoveTwoThree P P') := by
  intro P P'
  have key : ∀ S : Set (Fin 3 → ℝ), Nonempty (S ≃ₜ SuspendedTetrahedronGraph.space) →
      ∀ u : Fin 3 → S, Function.Injective u → ¬∀ i, u i ∈ spineVertices S := by
    rintro S ⟨e⟩ u hu hv
    have : CompactSpace SuspendedTetrahedronGraph.space :=
      isCompact_iff_compactSpace.1 SuspendedTetrahedronGraph.isCompact_space
    have hm : ∀ i, e (u i) = SuspendedTetrahedronGraph.north ∨
        e (u i) = SuspendedTetrahedronGraph.south := fun i => by
      have : e (u i) ∈ spineVertices SuspendedTetrahedronGraph.space :=
        (SpinePointKinds.kind_openEmbedding_iff e.isOpenEmbedding
          TetrahedralCone.isConeModel_vertexCone (u i)).2 (hv i)
      simpa [SuspendedTetrahedronGraph.spineVertices_eq] using this
    have hne : ∀ i j, i ≠ j → e (u i) ≠ e (u j) := fun i j h h' => h (hu (e.injective h'))
    rcases hm 0 with h0 | h0 <;> rcases hm 1 with h1 | h1 <;> rcases hm 2 with h2 | h2 <;>
      first
      | exact hne 0 1 (by decide) (h0.trans h1.symm)
      | exact hne 0 2 (by decide) (h0.trans h2.symm)
      | exact hne 1 2 (by decide) (h1.trans h2.symm)
  exact ⟨fun h hmove => (vertices_of_isSpineMoveThreeTwo P P' hmove).1.elim
      fun u hu => key _ h u hu.1 hu.2,
    fun h hmove => (vertices_of_isSpineMoveTwoThree P P' hmove).2.elim
      fun u hu => key _ h u hu.1 hu.2⟩

/-- In a bipyramid the piece of two becomes the piece of three, and the result of any move is
compact: nothing lies outside the kept part and the part glued in. -/
theorem exists_isSpineMove_and_isCompact :
    (∃ (b : Bipyramid) (P P' R : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      P.faces.Finite ∧ P'.faces.Finite ∧ R.faces.Finite ∧ P.space = b.dualTwo ∧
        P'.space = b.dualThree ∧ R.space = b.dualTwo ∩ frontier b.solid ∧
          R.space = b.dualThree ∩ frontier b.solid ∧ IsSpineMoveTwoThree P P') ∧
      ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ),
        IsSpineMoveTwoThree P P' ∨ IsSpineMoveThreeTwo P P' → IsCompact P'.space := by
  classical
  refine ⟨⟨BipyramidSpines.model, BipyramidSpines.two, BipyramidSpines.three,
    BipyramidSpines.rimGraph,
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_twoFs (finite_faces_onFinsupp _),
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_threeFs (finite_faces_onFinsupp _),
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_rimFs (finite_faces_onFinsupp _),
    BipyramidSpines.space_two,
    BipyramidSpines.space_three, BipyramidSpines.dualTwo_inter_frontier.symm,
    BipyramidSpines.dualThree_inter_frontier.symm, BipyramidSpines.isSpineMoveTwoThree_model⟩, ?_⟩
  rintro P P' (⟨b, f, g, h, -, -, -, hg, hh, hu, -⟩ | ⟨b, f, g, h, -, -, -, hg, hh, hu, -⟩) <;>
  · obtain ⟨hQ, hgc⟩ := SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hg
    obtain ⟨hR, hhc⟩ := SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hh
    exact hu ▸ (hQ.image_of_continuousOn hgc).union (hR.image_of_continuousOn hhc)

/-- The parameters `s, t` give the point with weights `1 - (s + t) / 2`, `s / 2` and `t / 2` on
the centre, the middle of a face and the middle of an edge. -/
theorem exists_square_dualTwo (b : Bipyramid) :
    ∃ φ : ℝ × ℝ → Fin 3 → ℝ, Continuous φ ∧ InjOn φ (Icc 0 1 ×ˢ Icc 0 1) ∧
      MapsTo φ (Icc 0 1 ×ˢ Icc 0 1) b.dualTwo := by
  set A := (1 / 4 : ℝ) • (b.p + b.a + b.c + b.d) with hA
  set B := (1 / 3 : ℝ) • (b.p + b.a + b.c) with hB
  set C := (1 / 2 : ℝ) • (b.p + b.a) with hC
  refine ⟨fun z => (1 - (z.1 + z.2) / 2) • A + (z.1 / 2) • B + (z.2 / 2) • C, by fun_prop, ?_, ?_⟩
  · rintro ⟨s, t⟩ - ⟨s', t'⟩ - h
    simp only [hA, hB, hC] at h
    let w : Fin 4 → ℝ := fun i =>
      ((s' + t' - s - t) / 8) + ![(s - s') / 6 + (t - t') / 4, (s - s') / 6 + (t - t') / 4,
        (s - s') / 6, 0] i
    have hw := affineIndependent_iff.1 b.affineIndependent Finset.univ w
      (by simp [w, Fin.sum_univ_four]; ring)
      (by simp only [w, Fin.sum_univ_four, Matrix.cons_val]
          linear_combination (norm := module) h)
    have h2 := hw 2 (Finset.mem_univ _)
    have h3 := hw 3 (Finset.mem_univ _)
    simp [w] at h2 h3
    exact Prod.ext (by linarith) (by linarith)
  · rintro ⟨s, t⟩ ⟨⟨hs, hs'⟩, ht, ht'⟩
    refine Or.inl <| mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2,
      mem_iUnion.2 ⟨⟨by decide, by decide, by decide⟩, ?_⟩⟩⟩⟩
    have := (convex_convexHull ℝ ({A, B, C} : Set (Fin 3 → ℝ))).sum_mem
      (t := Finset.univ) (w := ![1 - (s + t) / 2, s / 2, t / 2]) (z := ![A, B, C])
      (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    simpa [Fin.sum_univ_three, hA, hB, hC] using this

/-- The graph on the boundary becomes nothing by a move: the piece cut out has to lie in the
polyhedron, and two butterflies do not fit into a graph. -/
theorem exists_isSpineMove_not_of_graph :
    ∃ (b : Bipyramid) (P P' R : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      P.faces.Finite ∧ P'.faces.Finite ∧ R.faces.Finite ∧ P.space = b.dualTwo ∧
        P'.space = b.dualThree ∧ R.space = b.dualTwo ∩ frontier b.solid ∧
          R.space = b.dualThree ∩ frontier b.solid ∧ IsSpineMoveTwoThree P P' ∧
            ¬IsSpineMoveTwoThree R P' := by
  classical
  refine ⟨BipyramidSpines.model, BipyramidSpines.two, BipyramidSpines.three,
    BipyramidSpines.rimGraph,
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_twoFs (finite_faces_onFinsupp _),
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_threeFs (finite_faces_onFinsupp _),
    finite_faces_imageOfInjOn _ _ BipyramidSpines.injOn_rimFs (finite_faces_onFinsupp _),
    BipyramidSpines.space_two,
    BipyramidSpines.space_three, BipyramidSpines.dualTwo_inter_frontier.symm,
    BipyramidSpines.dualThree_inter_frontier.symm, BipyramidSpines.isSpineMoveTwoThree_model, ?_⟩
  rintro ⟨b, f, g, h, hf, hfR, -⟩
  obtain ⟨φ, hφ, hinj, hmaps⟩ := exists_square_dualTwo b
  -- the graph is a union of the segments between a centre of a face and a middle of its edge
  refine not_mapsTo_square_iUnion_segment
    (fun p : Finset (Fin 5) × Finset (Fin 5) => BipyramidSpines.centre p.1)
    (fun p => BipyramidSpines.centre p.2)
    ((SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hf).2.comp hφ.continuousOn hmaps)
    (hf.1.comp hinj hmaps) fun z hz => ?_
  have hmem := hfR (mem_image_of_mem f (hmaps hz))
  rw [BipyramidSpines.rimGraph, BipyramidSpines.space_piece] at hmem
  · obtain ⟨G, hG, hv⟩ := mem_iUnion₂.1 hmem
    obtain ⟨T, -, S, -, -, rfl⟩ := BipyramidSpines.mem_rimFs.1 hG
    exact mem_iUnion.2 ⟨(T, S), by simpa [image_pair, convexHull_pair] using hv⟩
  · intro G hG
    obtain ⟨T, -, S, -, -, rfl⟩ := BipyramidSpines.mem_rimFs.1 hG
    simp

/-- An arc cut out and glued in again at the same end: an isolated point stays one, since the arc
is glued where it was and not at that point. -/
theorem isolated_of_exchange_arc :
    ∀ P P' : Geometry.SimplicialComplex ℝ ℝ,
      IsSpineExchange ({0} : Set (Fin 3 → ℝ)) (segment ℝ 0 ![1, 0, 0]) (segment ℝ 0 ![1, 0, 0]) P P' →
      (∃ x : P.space, IsOpen ({x} : Set P.space)) → ∃ y : P'.space, IsOpen ({y} : Set P'.space) := by
  rintro P P' ⟨f, g, h, hf, hfP, -, hg, hh, hu, hi, hglue⟩ ⟨x, hx⟩
  obtain ⟨hQ, hfc⟩ := SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hf
  obtain ⟨-, hgc⟩ := SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hg
  obtain ⟨hR, hhc⟩ := SpineMoveVertices.continuousOn_of_isPLEmbeddingOn hh
  have hfr : frontier ({0} : Set (Fin 3 → ℝ)) = {0} := by
    rw [isClosed_singleton.frontier_eq, interior_singleton, sdiff_empty]
  rw [hfr] at hR hhc hh hu hi hglue
  let Q : Set (Fin 3 → ℝ) := segment ℝ 0 ![1, 0, 0]
  have h0 : (0 : Fin 3 → ℝ) ∈ Q := left_mem_segment ℝ _ _
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ Q := right_mem_segment ℝ _ _
  have h01 : f 0 ≠ f ![1, 0, 0] := fun e => by simpa using congrFun (hf.1 h0 h1 e) 0
  -- the image of the arc is connected and has two points, so it misses the isolated point
  have hxf : (x : ℝ) ∉ f '' Q := by
    intro hmem
    obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 hx
    have hV : ∀ v ∈ P.space, v ∈ U → v = x := fun v hv hvU =>
      congrArg Subtype.val (show (⟨v, hv⟩ : P.space) ∈ ({x} : Set P.space) from hUx ▸ hvU)
    obtain ⟨v, hv, hvx⟩ : ∃ v ∈ f '' Q, v ≠ x := by
      by_cases e : f 0 = x
      · exact ⟨_, mem_image_of_mem f h1, e ▸ h01.symm⟩
      · exact ⟨_, mem_image_of_mem f h0, e⟩
    have hxU : (x : ℝ) ∈ U := by
      have : x ∈ Subtype.val ⁻¹' U := hUx ▸ mem_singleton x
      exact this
    obtain ⟨w, hw, hwU, hwx⟩ := ((convex_segment _ _).isPreconnected.image f hfc) U {(x : ℝ)}ᶜ hU
      isOpen_compl_singleton (fun w _ => (em (w = (x : ℝ))).imp (fun e : w = (x : ℝ) => e ▸ hxU) id)
      ⟨x, hmem, hxU⟩ ⟨v, hv, hvx⟩
    exact hwx (hV w (hfP hw) hwU)
  have hxR : (x : ℝ) ∈ P.space \ f '' (Q \ {0}) :=
    ⟨x.2, fun h' => hxf (image_mono sdiff_subset h')⟩
  refine ⟨⟨h x, hu ▸ Or.inr (mem_image_of_mem h hxR)⟩, ?_⟩
  -- its image avoids the arc glued in and the rest of the kept part, both compact
  obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.1 hx
  have hclosed : IsClosed (g '' Q ∪ h '' ((P.space \ f '' (Q \ {0})) ∩ Uᶜ)) :=
    (hQ.image_of_continuousOn hgc).isClosed.union ((hR.inter_right hU.isClosed_compl
      ).image_of_continuousOn (hhc.mono inter_subset_left)).isClosed
  have hxU : (x : ℝ) ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := hUx ▸ mem_singleton x
    exact this
  convert hclosed.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ P'.space))) using 1
  ext ⟨v, hv⟩
  simp only [mem_singleton_iff, Subtype.mk.injEq, mem_preimage, mem_compl_iff, mem_union, not_or]
  constructor
  · rintro rfl
    refine ⟨fun hg' => hxf ?_, fun ⟨w, hw, e⟩ => hw.2 (hh.1 hw.1 hxR e ▸ hxU)⟩
    obtain ⟨z, hz, ez⟩ := hi.subset ⟨hg', mem_image_of_mem h hxR⟩
    have hfz : f z ∈ P.space \ f '' (Q \ {0}) :=
      ⟨hfP (mem_image_of_mem f hz.1), fun ⟨w, hw, e⟩ => hw.2 (hf.1 hw.1 hz.1 e ▸ hz.2)⟩
    exact hh.1 hxR hfz (ez.symm.trans (hglue z hz)) ▸ mem_image_of_mem f hz.1
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨w, hw, rfl⟩ := (hu.symm.subset hv).resolve_left hv₁
    have hwU : w ∈ U := not_not.1 fun e => hv₂ ⟨w, ⟨hw, e⟩, rfl⟩
    exact congrArg h (congrArg Subtype.val
      (show (⟨w, hw.1⟩ : P.space) ∈ ({x} : Set P.space) from hUx ▸ hwU))

/-- The moves are exchanges of pieces, read in either direction, and an exchange glues the new
piece where the old one was cut out: an arc cut out and glued in again keeps an isolated point. -/
theorem exchanges_glue_where_cut :
    (∀ (b : Bipyramid) (P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)),
      IsSpineExchange b.solid b.dualTwo b.dualThree P P' →
        IsSpineMoveTwoThree P P' ∧ IsSpineMoveThreeTwo P' P) ∧
    ∀ P P' : Geometry.SimplicialComplex ℝ ℝ,
      IsSpineExchange ({0} : Set (Fin 3 → ℝ)) (segment ℝ 0 ![1, 0, 0]) (segment ℝ 0 ![1, 0, 0])
        P P' → (∃ x : P.space, IsOpen ({x} : Set P.space)) →
        ∃ y : P'.space, IsOpen ({y} : Set P'.space) :=
  ⟨fun b P _ h => ⟨⟨b, h⟩, (SpineMoveInverse.isSpineMoveTwoThree_iff (P := P)).1 ⟨b, h⟩⟩,
    isolated_of_exchange_arc⟩

/-- `P'` comes from `P` by a 2–3 move exactly when `P` comes from `P'` by a 3–2 move. -/
theorem isSpineMoveTwoThree_iff_threeTwo :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ),
      IsSpineMoveTwoThree P P' ↔ IsSpineMoveThreeTwo P' P :=
  fun _ _ => SpineMoveInverse.isSpineMoveTwoThree_iff

/-- A consequence of gluing along the old boundary graph: if every clopen part of the polyhedron
has a vertex, then so it is after a move.  (Were the new piece glued elsewhere, its old boundary
graph could come off as a part without vertices.) -/
theorem clopen_vertices_of_move :
    ∀ P P' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ),
      IsSpineMoveTwoThree P P' ∨ IsSpineMoveThreeTwo P P' →
        (∀ U : Set P.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P.space).Nonempty) →
          ∀ U : Set P'.space, IsClopen U → U.Nonempty → (U ∩ spineVertices P'.space).Nonempty :=
  fun _ _ h => SpineMoveInverse.clopen_vertices_of_move h

end Moves

end SpineSanity

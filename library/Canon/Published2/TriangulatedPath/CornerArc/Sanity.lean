/-
Tests for the corner arcs of a triangulated surface.
-/
import Canon.Published2.TriangulatedPath.CornerArc
import Canon.Published2.TriangulatedPath.Route.Sanity

/-!
# Tests for `Published2.TriangulatedPath.IsCornerArc`

* A corner arc starts and ends on boundary edges, so a surface without boundary edges has none.
* The segment from the side `k` of the ideal triangle to its side `k + 2` is a corner arc at the
  vertex `k`, but at no other vertex; the segment to the side `k + 1` is none.
* In the square cut along its diagonal the path from the bottom side to the left side is a corner
  arc. It crosses the diagonal. -/

namespace Published2

namespace TriangulatedPath

namespace CornerArcSanity

open Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- Property. A corner arc starts on a boundary edge. -/
theorem source_mem {v : T.Vertex} {x y : S} {γ : Path x y} (h : IsCornerArc T v γ) :
    ∃ e, T.IsBoundaryEdge e ∧ x ∈ T.edgeSet e := by
  obtain ⟨_, _, _, _, hr, h1, _⟩ := h
  exact ⟨_, h1, hr.source_mem⟩

/-- Property. A corner arc ends on a boundary edge. -/
theorem target_mem {v : T.Vertex} {x y : S} {γ : Path x y} (h : IsCornerArc T v γ) :
    ∃ e, T.IsBoundaryEdge e ∧ y ∈ T.edgeSet e := by
  obtain ⟨_, _, _, _, hr, _, h2, _⟩ := h
  exact ⟨_, h2, hr.target_mem⟩

/-- Non-example. A surface without boundary edges has no corner arcs. -/
theorem not_isCornerArc (hT : ∀ e, ¬ T.IsBoundaryEdge e) (v : T.Vertex) {x y : S} (γ : Path x y) :
    ¬ IsCornerArc T v γ := fun h =>
  let ⟨e, he, _⟩ := source_mem h
  hT e he

/-- Value. In a surface with a single triangle and three different sides the segment from the side
`k` to the side `k + 2` is a corner arc at the vertex `k`. -/
theorem isCornerArc_face {T : IdealTriangulation S Unit (Fin 3)} (hT : T.side = fun _ k => k)
    (k : Fin 3) : IsCornerArc T (T.vertex () k)
      ((trianglePath (triangleMid k) (triangleMid (k + 2))).map (T.continuous_faceMap ())) := by
  have hb : ∀ e, T.IsBoundaryEdge e := fun e =>
    ⟨((), e), by rw [hT], fun p hp => Prod.ext rfl (by rw [hT] at hp; exact hp)⟩
  refine ⟨_, [((), k, k + 2)], List.cons_ne_nil _ _, .refl _,
    RouteSanity.hasRoute_face T () (by revert k; decide), hb _, hb _, fun s hs => ?_⟩
  obtain rfl := List.mem_singleton.1 hs
  exact ⟨rfl, rfl⟩

/-- In a surface with a single triangle and three different sides a corner arc at `v` from the
middle of the side `k` to the middle of the side `m` turns left around the vertex `k`, which is
`v`. -/
theorem eq_of_isCornerArc_face {T : IdealTriangulation S Unit (Fin 3)} (hT : T.side = fun _ k => k)
    {k m : Fin 3} {v : T.Vertex} {γ : Path (T.sideMid ((), k)) (T.sideMid ((), m))}
    (h : IsCornerArc T v γ) : T.vertex () k = v ∧ m = k + 2 := by
  obtain ⟨γ', l, -, -, hr, -, -, hs⟩ := h
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 (RouteSanity.length_eq_one hT hr)
  have hmem : ∀ i j : Fin 3, T.sideMid ((), i) ∈ T.edgeSet (T.side () j) → i = j := by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.1 (T.edgeSet_disjoint (by rwa [hT]))
      (T.faceMap_mem_edgeSet (f := ()) (sideAt_add_two i (1 / 2))) h
  have h1 : k = s.2.1 := hmem _ _ hr.source_mem
  have h2 : m = s.2.2 := hmem _ _ hr.target_mem
  rw [h1, h2]
  exact hs _ (List.mem_singleton_self _)

/-- Non-example. In a surface with a single triangle and three different sides a path from the side
`k` to the side `k + 1` is not a corner arc: it turns right. -/
theorem not_isCornerArc_face {T : IdealTriangulation S Unit (Fin 3)} (hT : T.side = fun _ k => k)
    (k : Fin 3) (v : T.Vertex) (γ : Path (T.sideMid ((), k)) (T.sideMid ((), k + 1))) :
    ¬ IsCornerArc T v γ := fun h =>
  absurd (add_left_cancel (eq_of_isCornerArc_face hT h).2) (by decide)

/-- Non-example. In a surface with a single triangle and three different sides a path that starts on
the side `k` is a corner arc at no other ideal vertex than the vertex `k`. -/
theorem not_isCornerArc_face_vertex {T : IdealTriangulation S Unit (Fin 3)}
    (hT : T.side = fun _ k => k) {k i : Fin 3} (hi : i ≠ k) (m : Fin 3)
    (γ : Path (T.sideMid ((), k)) (T.sideMid ((), m))) : ¬ IsCornerArc T (T.vertex () i) γ :=
  fun h => hi (congrArg (Quot.lift (fun p : Unit × Fin 3 => p.2) fun p q hpq =>
    absurd (Prod.ext (Subsingleton.elim _ _) (by simpa only [hT] using hpq.2)) hpq.1)
    (eq_of_isCornerArc_face hT h).1).symm

/-- Example. In the square cut along its diagonal the path from the bottom side across the diagonal
to the left side is a corner arc at the common corner of these two sides. -/
theorem isCornerArc_square : IsCornerArc IdealTriangulation.square
    (IdealTriangulation.square.vertex 0 0) RouteSanity.squarePath := by
  have hb : ∀ e : Fin 5, e ≠ 0 → IdealTriangulation.square.IsBoundaryEdge e := by
    have key : ∀ e : Fin 5, e ≠ 0 → ∃ p : Fin 2 × Fin 3, IdealTriangulation.squareSide p.1 p.2 = e ∧
        ∀ q : Fin 2 × Fin 3, IdealTriangulation.squareSide q.1 q.2 = e → q = p := by decide
    exact key
  refine ⟨_, _, List.cons_ne_nil _ _, .refl _, RouteSanity.hasRoute_squarePath, hb _ (by decide),
    hb _ (by decide), fun s hs => ?_⟩
  rcases List.mem_pair.1 hs with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨Quot.sound ⟨by decide, rfl⟩, rfl⟩

end CornerArcSanity

end TriangulatedPath

end Published2

import Canon.Published3.Surface.TriangleAdjacency.Sanity
import Canon.Published3.Surface.TriangleBlocks
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests for the blocks of a triangle

The blocks of the puzzle pieces of Fomin, Shapiro and Thurston, for every number of sides on the
boundary, and those of the triangulated four-punctured sphere.  The blocks of all triangles together
have the edges of the quiver of the triangulation.
-/

namespace Published3.TriangleBlocksSanity

open Surface Surface.SkewAdjacencySanity

section

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]

omit [Fintype F] [DecidableEq E] in
/-- An edge that is a side twice does not lie on the boundary. -/
theorem not_isBoundaryEdge_of_ne {T : IdealTriangulation S F E} {e : E}
    (h : ∃ p q : F × Fin 3, p ≠ q ∧ T.side p.1 p.2 = e ∧ T.side q.1 q.2 = e) :
    ¬ T.IsBoundaryEdge e := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  exact fun h' => hpq (h'.unique hp hq)

/-- The block of type `t` whose vertices are the arcs `v 0`, `v 1`, … of a triangulation. -/
def arcBlock (T : IdealTriangulation S F E) (t : Cluster.BlockType) {n : ℕ} (v : Fin n → E)
    (hn : t.card = n := by decide) (h : ∀ i j, v i = v j → i = j := by decide)
    (h' : ∀ i, ∃ p q : F × Fin 3, p ≠ q ∧ T.side p.1 p.2 = v i ∧ T.side q.1 q.2 = v i := by
      decide) : Cluster.Block {e : E // ¬ T.IsBoundaryEdge e} :=
  ⟨t, fun i => ⟨v (i.cast hn), not_isBoundaryEdge_of_ne (h' _)⟩,
    fun _ _ e => Fin.cast_injective hn (h _ _ (congrArg Subtype.val e))⟩

/-- A self-folded triangle contributes no blocks. -/
theorem eq_nil_of_folded {T : IdealTriangulation S F E} {f : F}
    {L : List (Cluster.Block {e : E // ¬ T.IsBoundaryEdge e})} (h : IsTriangleBlocks T f L)
    (hf : ¬ Function.Injective (T.side f)) : L = [] := by
  simpa [hf] using h.1

/-- **Theorem 13.3 of Fomin, Shapiro and Thurston**, the edges: the quiver of a triangulation is
the sum of the blocks that its triangles contribute. -/
theorem signedAdjacency_eq_sum_blocks (T : IdealTriangulation S F E)
    {L : F → List (Cluster.Block {e : E // ¬ T.IsBoundaryEdge e})}
    (hL : ∀ f, IsTriangleBlocks T f (L f)) (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    T.signedAdjacency i j = ∑ f, arrowMatrix (Cluster.gluedGraph (L f).get) i j := by
  rw [TriangleAdjacencySanity.signedAdjacency_eq_sum_triangleAdjacency, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [(hL f).2 i j]
  split_ifs with hf
  · rfl
  · have h : ∃ k, T.side f k = T.side f (k + 1) := by
      by_contra h
      exact hf (injective_of_forall_ne_add_one fun k hk => h ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := h
    rw [TriangleAdjacencySanity.triangleAdjacency_of_folded T hk, Matrix.zero_apply]

end

/-! ### A triangle without self-folded triangles -/

/-- The first triangle of the punctured torus contributes a block of type II. -/
theorem isTriangleBlocks_torus :
    IsTriangleBlocks torus 0 [arcBlock torus .II ![0, 2, 1]] := by
  decide

/-- The edges of the triangle lead clockwise from side to side: the opposite orientation fails. -/
theorem not_isTriangleBlocks_torus :
    ¬ IsTriangleBlocks torus 0 [arcBlock torus .II ![0, 1, 2]] := by
  decide

/-- The middle triangle of the pentagon has one side on the boundary and contributes an edge. -/
theorem isTriangleBlocks_pent : IsTriangleBlocks pent 1 [arcBlock pent .I ![5, 6]] := by
  decide

/-- The first triangle of the pentagon has two sides on the boundary and contributes nothing. -/
theorem isTriangleBlocks_pent_zero : IsTriangleBlocks pent 0 [] := by
  decide

/-! ### A triangle with one self-folded triangle: the punctured digon -/

/-- The labelling of the punctured digon with the sides `0`, `1`, glued along both sides to a
triangle with the side `4` on the boundary. -/
def digonTwoSide : Fin 3 → Fin 3 → Fin 5 := ![![0, 2, 1], ![2, 3, 3], ![1, 0, 4]]

/-- Every edge is a side at most twice. -/
theorem sideLeTwo_digonTwo : SideLeTwo digonTwoSide := by
  unfold SideLeTwo
  decide

/-- A twice-punctured monogon, cut into a punctured digon and a triangle. -/
def digonTwo : IdealTriangulation (IdealRealization digonTwoSide) (Fin 3) (Fin 5) :=
  IdealTriangulation.ofSide digonTwoSide (by decide) sideLeTwo_digonTwo

/-- The labelling of the punctured digon with the sides `0`, `1`, glued along the side `1` to a
triangle with the sides `4`, `5` on the boundary. -/
def digonOneSide : Fin 3 → Fin 3 → Fin 6 := ![![0, 2, 1], ![2, 3, 3], ![1, 4, 5]]

/-- Every edge is a side at most twice. -/
theorem sideLeTwo_digonOne : SideLeTwo digonOneSide := by
  unfold SideLeTwo
  decide

/-- A punctured triangle, cut into a punctured digon and a triangle. -/
def digonOne : IdealTriangulation (IdealRealization digonOneSide) (Fin 3) (Fin 6) :=
  IdealTriangulation.ofSide digonOneSide (by decide) sideLeTwo_digonOne

/-- The punctured digon contributes a block of type IV: the ends of the common edge are its sides,
the other vertices the loop and the folded edge. -/
theorem isTriangleBlocks_digonTwo :
    IsTriangleBlocks digonTwo 0 [arcBlock digonTwo .IV ![1, 0, 2, 3]] := by
  decide

/-- With one side on the boundary it contributes a block of type III. -/
theorem isTriangleBlocks_digonOne :
    IsTriangleBlocks digonOne 0 [arcBlock digonOne .IIIb ![1, 2, 3]] := by
  decide

/-- With both sides on the boundary it contributes no edges. -/
theorem isTriangleBlocks_digon : IsTriangleBlocks digon 0 [] := by
  decide

/-- The self-folded triangle contributes nothing itself. -/
theorem isTriangleBlocks_digon_one : IsTriangleBlocks digon 1 [] := by
  decide

/-! ### A triangle with two self-folded triangles: the twice-punctured monogon -/

/-- The labelling of the twice-punctured monogon with the side `0`, glued to a triangle with the
sides `5`, `6` on the boundary. -/
def pieceOneSide : Fin 4 → Fin 3 → Fin 7 := ![![0, 3, 1], ![1, 2, 2], ![3, 4, 4], ![0, 5, 6]]

/-- Every edge is a side at most twice. -/
theorem sideLeTwo_pieceOne : SideLeTwo pieceOneSide := by
  unfold SideLeTwo
  decide

/-- A twice-punctured digon, cut into a twice-punctured monogon and a triangle. -/
def pieceOne : IdealTriangulation (IdealRealization pieceOneSide) (Fin 4) (Fin 7) :=
  IdealTriangulation.ofSide pieceOneSide (by decide) sideLeTwo_pieceOne

/-- The twice-punctured monogon contributes a block of type V around its side. -/
theorem isTriangleBlocks_pieceOne :
    IsTriangleBlocks pieceOne 0 [arcBlock pieceOne .V ![0, 1, 2, 3, 4]] := by
  decide

/-- With its side on the boundary it contributes the four edges from an arc around the one puncture
to an arc around the other. -/
theorem isTriangleBlocks_piece :
    IsTriangleBlocks piece 0 [arcBlock piece .I ![1, 3], arcBlock piece .I ![1, 4],
      arcBlock piece .I ![2, 3], arcBlock piece .I ![2, 4]] := by
  decide

/-! ### A triangle with three self-folded triangles: the four-punctured sphere -/

/-- The labelling of the four-punctured sphere, a triangle with the sides `0`, `2`, `4` and three
self-folded triangles. -/
def sphereSide : Fin 4 → Fin 3 → Fin 6 := ![![0, 2, 4], ![0, 1, 1], ![2, 3, 3], ![4, 5, 5]]

/-- Every edge is a side at most twice. -/
theorem sideLeTwo_sphere : SideLeTwo sphereSide := by
  unfold SideLeTwo
  decide

/-- The triangulation of the four-punctured sphere with three self-folded triangles. -/
def sphere : IdealTriangulation (IdealRealization sphereSide) (Fin 4) (Fin 6) :=
  IdealTriangulation.ofSide sphereSide (by decide) sideLeTwo_sphere

/-- The four-punctured sphere: four blocks of type II, the triangles of an octahedron no two of
which have a common edge. -/
theorem isTriangleBlocks_sphere :
    IsTriangleBlocks sphere 0 [arcBlock sphere .II ![0, 4, 2], arcBlock sphere .II ![0, 5, 3],
      arcBlock sphere .II ![1, 4, 3], arcBlock sphere .II ![1, 5, 2]] := by
  decide

end Published3.TriangleBlocksSanity

import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency

/-!
# The signed adjacencies within one triangle

Fomin, Shapiro and Thurston write the signed adjacency matrix of an ideal triangulation `T` as the
sum of the matrices `B^Δ` of its triangles.  In these matrices an arc along which a triangle is
folded counts as the loop around it.

## Main definitions

* `Published3.enclosingLoop T i`: the edge `π_T(i)`, the loop around a folded edge `i`, and any
  other edge itself.
* `Published3.triangleAdjacency T f`: the matrix `B^Δ` of the triangle `f`.
-/

namespace Published3

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]

/-- Exactly one edge stands for the edge `i`. -/
theorem existsUnique_mem_enclosingEdges (T : Surface.IdealTriangulation S F E) (i : E) :
    ∃! e, e ∈ Surface.enclosingEdges T.side i ∧ True := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (T.card_enclosingEdges i)
  exact ⟨e, by simp [he], by simp [he]⟩

/-- **The map `π_T`** of an ideal triangulation `T`.  If a self-folded triangle of `T` is folded
along the edge `i`, then `π_T(i)` is the remaining side of that triangle, the loop that encloses
`i`; if there is no such triangle, then `π_T(i) = i`.  It is the only element of the set
`Surface.enclosingEdges T.side i`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: defined for every edge of `T`, while the source has it for the arcs, the edges that are not on the boundary; a boundary edge is sent to itself. -/
def enclosingLoop (T : Surface.IdealTriangulation S F E) (i : E) : E :=
  (Surface.enclosingEdges T.side i).choose (fun _ => True) (existsUnique_mem_enclosingEdges T i)

/-- **The matrix `B^Δ`** of one triangle `Δ = f` of an ideal triangulation `T`, its contribution to
the signed adjacency matrix.  The entry at the edges `i`, `j` is `1` if `π_T(i)` and `π_T(j)` are
sides of `f` with `π_T(j)` following `π_T(i)` in the clockwise order, `-1` if the same holds with
the counterclockwise order, and `0` otherwise.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: the sides `0, 1, 2` of a triangle are listed counterclockwise, so going clockwise the side `k` follows the side `k + 1`; rows and columns for the boundary edges are kept, and a self-folded triangle, which the source leaves out, has the zero matrix. -/
def triangleAdjacency (T : Surface.IdealTriangulation S F E) (f : F) : Matrix E E ℤ :=
  Matrix.of fun i j =>
    if ∃ k, T.side f (k + 1) = enclosingLoop T i ∧ T.side f k = enclosingLoop T j then 1
    else if ∃ k, T.side f k = enclosingLoop T i ∧ T.side f (k + 1) = enclosingLoop T j then -1
    else 0

end Published3

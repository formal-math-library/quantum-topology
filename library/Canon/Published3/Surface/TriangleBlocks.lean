import Canon.Published3.Cluster.BlockDecomposable
import Canon.Published3.Surface.TriangleAdjacency

/-!
# The blocks of a triangle

The quiver of a triangulated surface has a block decomposition.  Fomin, Shapiro and Thurston cut the
surface into puzzle pieces: a piece is a triangle with three different sides, together with the
self-folded triangles whose loops are sides of it.  Each piece contributes blocks whose vertices are
the arcs of the piece.

## Main definitions

* `Published3.IsTriangleBlocks T f L`: the blocks in the list `L` are those that the triangle `f`
  contributes to the block decomposition of the quiver of `T`.
-/

namespace Published3

open Cluster (BlockType)

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]

/-- The number of self-folded triangles whose loop is a side of the triangle `f`. -/
def loopSides (T : Surface.IdealTriangulation S F E) (f : F) : ℕ :=
  (Finset.univ.filter fun k : Fin 3 =>
    ∃ g m, T.side g m = T.side g (m + 1) ∧ T.side g (m + 2) = T.side f k).card

/-- The number of sides of the triangle `f` on the boundary: those that lie on an edge which is a
side only once. -/
def boundarySides (T : Surface.IdealTriangulation S F E) (f : F) : ℕ :=
  (Finset.univ.filter fun k : Fin 3 =>
    (Finset.univ.filter fun p : F × Fin 3 => T.side p.1 p.2 = T.side f k).card = 1).card

/-- The possible types of the blocks of a puzzle piece with `m` self-folded triangles and `n` outer
sides on the boundary. -/
def pieceTypes (m n : ℕ) : List (List BlockType) :=
  match m, n with
  | 0, 0 => [[.II]]
  | 0, 1 => [[.I]]
  | 1, 0 => [[.IV]]
  | 1, 1 => [[.IIIa], [.IIIb]]
  | 2, 0 => [[.V]]
  | 2, 1 => [[.I, .I, .I, .I]]
  | 3, 0 => [[.II, .II, .II, .II]]
  | _, _ => [[]]

/-- The blocks in the list `L`, with vertices among the arcs of the ideal triangulation `T`, are the
*blocks that the triangle `f` contributes* to the block decomposition of the quiver of `T`.  They
depend on the puzzle piece of `f`, which consists of `f` and the self-folded triangles whose loops
are sides of `f`, and on the outer sides of the piece that lie on the boundary.

* A triangle without self-folded triangles contributes a block of type II, or of type I if one of
  its sides is on the boundary, or nothing if more of them are.
* A punctured digon contributes a block of type IV, or of type III if one of its sides is on the
  boundary, or two separate vertices if both are.
* A twice-punctured monogon contributes a block of type V, or four blocks of type I if its side is
  on the boundary.
* The triangle with three self-folded triangles, in the four-punctured sphere, contributes four
  blocks of type II.

The edges of these blocks together are those that the matrix `B^Δ` of `f` prescribes.

See more: fomin-shapiro-thurston-triangulated-surfaces p.49
See more: fomin-shapiro-thurston-triangulated-surfaces p.50
Convention: the two separate vertices of a punctured digon with both sides on the boundary are not listed as blocks; a self-folded triangle belongs to the piece of another triangle and contributes nothing itself. -/
def IsTriangleBlocks (T : Surface.IdealTriangulation S F E) (f : F)
    (L : List (Cluster.Block {e : E // ¬ T.IsBoundaryEdge e})) : Prop :=
  L.map (·.type) ∈ (if Function.Injective (T.side f) then
      pieceTypes (loopSides T f) (boundarySides T f) else [[]]) ∧
    ∀ i j, arrowMatrix (Cluster.gluedGraph L.get) i j = triangleAdjacency T f i j

instance [DecidableEq F] [Fintype E] (T : Surface.IdealTriangulation S F E) (f : F)
    (L : List (Cluster.Block {e : E // ¬ T.IsBoundaryEdge e})) :
    Decidable (IsTriangleBlocks T f L) :=
  haveI : DecidablePred T.IsBoundaryEdge := fun e => by
    unfold Surface.IdealTriangulation.IsBoundaryEdge ExistsUnique; infer_instance
  haveI : Fintype {e : E // ¬ T.IsBoundaryEdge e} := Subtype.fintype _
  haveI : DecidablePred fun i : {e : E // ¬ T.IsBoundaryEdge e} =>
      ∀ j, arrowMatrix (Cluster.gluedGraph L.get) i j = triangleAdjacency T f i j :=
    fun _ => inferInstance
  instDecidableAnd

end Published3

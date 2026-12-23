/-
Tests for `Surface.IdealTriangulation.clockwisePairing`.
-/
import Canon.Surface.IdealTriangulation.ClockwisePairing
import Canon.Surface.IdealTriangulation.SkewAdjacency.Sanity

/-!
# Tests for the immediate-clockwise pairing

The pairing of two edges is the entry of the skew-adjacency matrix.  It changes sign when the two
edges are exchanged, vanishes on a single edge and lies between `-2` and `2`.  It is
the number of corners of faces at which the first edge is followed counterclockwise by the
second, minus the number of corners at which the second is followed by the first; it then
vanishes on two edges that are never sides of one face, and its sum over the first edge
vanishes.  Values on surfaces of the source's kind: the triangle, the square cut by a diagonal,
the pentagon cut by two diagonals, the annulus with one marked point on each boundary circle,
where the two arcs pair to `2`.  Outside the source's setting: the once-punctured torus, a
self-folded triangle, and the punctured digon, where the folded side pairs to zero with every
edge.
-/

namespace Surface

namespace ClockwisePairingSanity

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
  (T : IdealTriangulation S F E)

/-- The pairings of the edges are the entries of the skew-adjacency matrix of the
triangulation. -/
theorem clockwisePairing_eq_skewAdjacency (x y : E) :
    T.clockwisePairing x y = T.skewAdjacency x y :=
  rfl

/-- The pairing counts corners.  At the corner of a face between its sides `k` and `k + 1` the end
of the side `k + 1` is immediately clockwise of the end of the side `k`; the pairing of `x` and
`y` is the number of corners at which `x` is the side `k` and `y` the side `k + 1`, minus the
number of corners at which `y` is the side `k` and `x` the side `k + 1`. -/
theorem clockwisePairing_eq_card_sub_card (x y : E) :
    T.clockwisePairing x y =
      (Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = x ∧ T.side p.1 (p.2 + 1) = y} : ℤ) -
        Fintype.card {p : F × Fin 3 // T.side p.1 p.2 = y ∧ T.side p.1 (p.2 + 1) = x} :=
  SkewAdjacencySanity.skewAdjacency_idealTriangulation_eq_card_sub_card T x y

/-- In the setting of the source, where all the marked points lie on the boundary, the pairing
is the number of pairs of an end of `x` and an end of `y` with the second immediately clockwise
to the first, no end between them, minus the number of pairs in the opposite position. -/
theorem clockwisePairing_eq_card_immediatelyClockwise
    (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v) (x y : E) :
    T.clockwisePairing x y =
      (Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = x ∧ p.2.edge = y ∧
          SkewAdjacencySanity.ImmediatelyClockwise T p.2 p.1} : ℤ) -
        Nat.card {p : T.HalfEdge × T.HalfEdge // p.1.edge = y ∧ p.2.edge = x ∧
          SkewAdjacencySanity.ImmediatelyClockwise T p.2 p.1} :=
  SkewAdjacencySanity.skewAdjacency_eq_card_immediatelyClockwise T hT x y

/-- Exchanging the two edges changes the sign of the pairing. -/
theorem clockwisePairing_skew (x y : E) : T.clockwisePairing x y = -T.clockwisePairing y x :=
  SkewAdjacencySanity.skewAdjacency_idealTriangulation_skew T x y

/-- The pairing of an edge with itself vanishes. -/
theorem clockwisePairing_self (x : E) : T.clockwisePairing x x = 0 :=
  SkewAdjacencySanity.skewAdjacency_idealTriangulation_self T x

/-- Two edges that are never sides of one face have no ends next to each other: they pair to
zero. -/
theorem clockwisePairing_eq_zero_of_forall_ne (x y : E) (h : ∀ f k l, T.side f k = x → T.side f l ≠ y) : T.clockwisePairing x y = 0 := by
  rw [clockwisePairing_eq_card_sub_card T]
  have h1 : IsEmpty {p : F × Fin 3 // T.side p.1 p.2 = x ∧ T.side p.1 (p.2 + 1) = y} :=
    ⟨fun p => h p.1.1 p.1.2 (p.1.2 + 1) p.2.1 p.2.2⟩
  have h2 : IsEmpty {p : F × Fin 3 // T.side p.1 p.2 = y ∧ T.side p.1 (p.2 + 1) = x} :=
    ⟨fun p => h p.1.1 (p.1.2 + 1) p.1.2 p.2.2 p.2.1⟩
  rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  simp

/-- Of the four pairs of ends of two edges at most two are consecutive in one sense: the
pairing is at most `2`. -/
theorem clockwisePairing_le_two (x y : E) : T.clockwisePairing x y ≤ 2 :=
  SkewAdjacencySanity.skewAdjacency_idealTriangulation_le_two T x y

/-- The pairing is at least `-2`. -/
theorem neg_two_le_clockwisePairing (x y : E) : -2 ≤ T.clockwisePairing x y := by
  have h := clockwisePairing_le_two T y x
  rw [clockwisePairing_skew T y x] at h
  omega

/-- The pairings of all edges with a fixed edge sum to zero: the fixed edge is the second side of as many corners as it is the first side of. -/
theorem sum_clockwisePairing [Fintype E] (y : E) :
    ∑ x, T.clockwisePairing x y = 0 :=
  SkewAdjacencySanity.sum_skewAdjacency_idealTriangulation T y

/-- At a self-folded triangle, which has a puncture inside, the folded side pairs to zero with
every edge. -/
theorem clockwisePairing_folded {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) (y : E) :
    T.clockwisePairing (T.side f k) y = 0 :=
  SkewAdjacencySanity.skewAdjacency_folded_row_eq_zero T h y

end

/-- The ideal triangle, triangulated by itself: the side `k` lies on the edge `k`. -/
def tri : IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The square, triangulated by its diagonal `0`: the sides `1, 2` lie on one triangle and the
sides `3, 4` on the other. -/
def quad :
    IdealTriangulation (IdealRealization (![![1, 2, 0], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5))
      (Fin 2) (Fin 5) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The pentagon with sides `0, 1, 2, 3, 4` in counterclockwise order, triangulated by the two
diagonals `5` and `6` from one vertex. -/
def pent :
    IdealTriangulation
      (IdealRealization (![![0, 1, 5], ![5, 2, 6], ![6, 3, 4]] : Fin 3 → Fin 3 → Fin 7))
      (Fin 3) (Fin 7) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The annulus with one marked point on each boundary circle, triangulated by the two arcs `0`
and `1`; the edges `2` and `3` are the boundary circles. -/
def ann :
    IdealTriangulation (IdealRealization (![![2, 0, 1], ![1, 3, 0]] : Fin 2 → Fin 3 → Fin 4))
      (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured torus, triangulated by three arcs: two triangles with the same three
sides. -/
def torus :
    IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- The once-punctured monogon, triangulated by one self-folded triangle: the sides `1` and `2`
of the triangle are glued along the edge `1`, which ends at the puncture inside the loop `0`. -/
def monogon :
    IdealTriangulation (IdealRealization fun _ : Unit => (![0, 1, 1] : Fin 3 → Fin 2)) Unit
      (Fin 2) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- In the triangle, whose sides `0, 1, 2` are read counterclockwise, the end of each side is
followed clockwise by the end of the next side: the pairings of consecutive sides are `1`. -/
theorem clockwisePairing_tri :
    tri.clockwisePairing 0 1 = 1 ∧ tri.clockwisePairing 1 2 = 1 ∧
      tri.clockwisePairing 2 0 = 1 := by
  decide

/-- In the other order the sides of the triangle pair to `-1`: the sign tells which of the two
ends comes first. -/
theorem clockwisePairing_tri_neg :
    tri.clockwisePairing 1 0 = -1 ∧ tri.clockwisePairing 2 1 = -1 ∧
      tri.clockwisePairing 0 2 = -1 := by
  decide

/-- The pairing is not symmetric. -/
theorem clockwisePairing_tri_not_symmetric :
    ¬ ∀ x y : Fin 3, tri.clockwisePairing x y = tri.clockwisePairing y x := by
  decide

/-- In the square cut by the diagonal `0`, with the sides `1, 2` on one triangle and `3, 4` on
the other, the diagonal meets the four sides at its two ends, with alternating signs. -/
theorem clockwisePairing_quad_diagonal :
    quad.clockwisePairing 0 1 = 1 ∧ quad.clockwisePairing 0 2 = -1 ∧
      quad.clockwisePairing 0 3 = 1 ∧ quad.clockwisePairing 0 4 = -1 := by
  decide

/-- Two sides of the square on the same triangle meet at a corner of the square, with no end
of the diagonal between them. -/
theorem clockwisePairing_quad_sides :
    quad.clockwisePairing 1 2 = 1 ∧ quad.clockwisePairing 3 4 = 1 := by
  decide

/-- Two sides of the square on different triangles pair to zero: they are opposite, with no
common vertex, or they meet at a vertex where an end of the diagonal lies between their
ends. -/
theorem clockwisePairing_quad_across :
    quad.clockwisePairing 1 3 = 0 ∧ quad.clockwisePairing 2 4 = 0 ∧
      quad.clockwisePairing 2 3 = 0 ∧ quad.clockwisePairing 4 1 = 0 := by
  decide

/-- The two diagonals `5`, `6` of the pentagon meet at one vertex, where the end of `5` is
immediately clockwise of the end of `6`. -/
theorem clockwisePairing_pent :
    pent.clockwisePairing 6 5 = 1 ∧ pent.clockwisePairing 5 6 = -1 := by
  decide

/-- In the annulus with one marked point on each boundary circle the two arcs `0`, `1` have
consecutive ends at both marked points, in the same sense: two of the four pairs of ends count,
and the pairing is `2`. -/
theorem clockwisePairing_ann :
    ann.clockwisePairing 0 1 = 2 ∧ ann.clockwisePairing 1 0 = -2 := by
  decide

/-- The pairings of the boundary circles `2`, `3` of the annulus with the two arcs, and with
each other. -/
theorem clockwisePairing_ann_boundary :
    ann.clockwisePairing 2 0 = 1 ∧ ann.clockwisePairing 2 1 = -1 ∧
      ann.clockwisePairing 3 0 = 1 ∧ ann.clockwisePairing 3 1 = -1 ∧
        ann.clockwisePairing 2 3 = 0 := by
  decide

/-- In the once-punctured torus, which has its marked point in the interior, any two of the
three arcs pair to `2` or `-2`. -/
theorem clockwisePairing_torus :
    torus.clockwisePairing 0 1 = 2 ∧ torus.clockwisePairing 1 2 = 2 ∧
      torus.clockwisePairing 2 0 = 2 := by
  decide

/-- In the self-folded triangle of the once-punctured monogon the end of the folded side lies
between the two ends of the loop: one pair of ends counts `1`, another `-1`, and all the
pairings vanish. -/
theorem clockwisePairing_monogon (x y : Fin 2) : monogon.clockwisePairing x y = 0 := by
  revert x y
  decide

/-- The once-punctured digon with sides `0` and `1`, cut by the loop `2` around the puncture and
the edge `3` from its base point to the puncture; the triangle with sides `0, 2, 1` is read
counterclockwise and the second triangle is folded along `3`. -/
def digon :
    IdealTriangulation (IdealRealization (![![0, 2, 1], ![2, 3, 3]] : Fin 2 → Fin 3 → Fin 4))
      (Fin 2) (Fin 4) :=
  IdealTriangulation.ofSide _ (by decide) (by unfold SideLeTwo; decide)

/-- In the punctured digon, outside the setting of the source, the loop `2` pairs with the two
sides of the digon and the folded side `3`, whose pairs of ends cancel, pairs with nothing. -/
theorem clockwisePairing_digon :
    digon.clockwisePairing 2 0 = -1 ∧ digon.clockwisePairing 2 1 = 1 ∧
      digon.clockwisePairing 3 0 = 0 ∧ digon.clockwisePairing 3 1 = 0 ∧
        digon.clockwisePairing 3 2 = 0 := by
  decide

/-- The same in the second place: nothing pairs with the folded side `3`. -/
theorem clockwisePairing_digon_folded_second :
    digon.clockwisePairing 0 3 = 0 ∧ digon.clockwisePairing 1 3 = 0 ∧
      digon.clockwisePairing 2 3 = 0 := by
  decide

end ClockwisePairingSanity

end Surface

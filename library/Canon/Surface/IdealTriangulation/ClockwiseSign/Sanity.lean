/-
Tests for `Surface.IdealTriangulation.clockwiseSign`.
-/
import Canon.Surface.IdealTriangulation.ClockwiseSign
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Lemmas.Surface.HalfEdge
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Fin.Basic
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.IdealTriangulation.ClockwiseSign
import Canon.Lemmas.Cluster.SquareSeed
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the local clockwise sign

The local clockwise sign of two half-edges at a vertex vanishes unless both are incident to the
vertex, and it is antisymmetric.  At a vertex on the boundary two different half-edges incident
to the vertex have the sign `1` or `-1`: exactly one of them is clockwise to the other.  The
sum of the local signs over the vertices and over the half-edges of two edges is the entry at
these edges of the orientation matrix of Muller, a signed count of pairs of corners.  Every edge
has exactly two half-edges.

Values: at a vertex of the ideal triangle the half-edge of the side that starts there is
clockwise to the half-edge of the side that ends there; in the square cut by a diagonal the
half-edges at an end of the diagonal are, in counterclockwise order, those of a side of the
square, of the diagonal and of another side of the square, and the two sides have the sign
`1` although they lie on different triangles; in the annulus with one marked point on each
boundary circle the two arcs have the sign `1` at both marked points, and half-edges at
different marked points have the sign `0`; in the once-punctured torus, outside the source's
setting, every sign is `0`.
-/

namespace Surface

namespace ClockwiseSignSanity

open IdealTriangulation

/-! ### Properties -/

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- A half-edge that is clockwise to another one is incident to the same vertex. -/
theorem vertex_eq_of_isClockwiseTo {a b : T.HalfEdge} (h : T.IsClockwiseTo a b) :
    a.vertex = b.vertex := by
  obtain ⟨c, c', hcc, rfl, rfl⟩ := h
  rw [vertex_halfEdge_false, vertex_halfEdge_true, fin_three_add_two_add_one']
  exact T.vertex_eq_of_reflTransGen hcc

/-- The sign vanishes when the first half-edge is not incident to the vertex. -/
theorem clockwiseSign_of_vertex_ne_left {p : T.Vertex} {a b : T.HalfEdge} (h : a.vertex ≠ p) :
    T.clockwiseSign p a b = 0 := by
  rw [clockwiseSign, if_neg fun h' => h h'.1]

/-- The sign vanishes when the second half-edge is not incident to the vertex. -/
theorem clockwiseSign_of_vertex_ne_right {p : T.Vertex} {a b : T.HalfEdge} (h : b.vertex ≠ p) :
    T.clockwiseSign p a b = 0 := by
  rw [clockwiseSign, if_neg fun h' => h h'.2]

/-- The sign is antisymmetric: exchanging the two half-edges exchanges clockwise and
counterclockwise. -/
theorem clockwiseSign_swap (p : T.Vertex) (a b : T.HalfEdge) :
    T.clockwiseSign p b a = -T.clockwiseSign p a b := by
  rw [clockwiseSign, clockwiseSign]
  by_cases h : a.vertex = p ∧ b.vertex = p
  · rw [if_pos h, if_pos h.symm]
    ring
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    rfl

/-- The sign of a half-edge and itself is zero. -/
theorem clockwiseSign_self (p : T.Vertex) (a : T.HalfEdge) : T.clockwiseSign p a a = 0 := by
  have h := clockwiseSign_swap T p a a
  omega

/-- At a vertex on the boundary the corners form a chain and not a cycle: if a half-edge is
clockwise to another one, the second is not clockwise to the first. -/
theorem not_isClockwiseTo_symm {a b : T.HalfEdge} (hp : T.IsBoundaryVertex a.vertex)
    (h : T.IsClockwiseTo a b) : ¬ T.IsClockwiseTo b a := by
  rintro ⟨d, d', hdd, hd, hd'⟩
  obtain ⟨c, c', hcc, rfl, rfl⟩ := h
  have h1 : CornerGlued T.side d c' := T.halfEdge_false_eq_halfEdge_true_iff.1 hd
  have h2 : CornerGlued T.side c d' := T.halfEdge_false_eq_halfEdge_true_iff.1 hd'.symm
  have h3 : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c' d :=
    Relation.ReflTransGen.single h1
  exact T.not_transGen_cornerGlued_self (p := c) hp
    (Relation.TransGen.tail' (hcc.trans (h3.trans hdd)) h2)

/-- At a vertex on the boundary the sign of a half-edge and a half-edge to which it is
clockwise is `1`. -/
theorem clockwiseSign_eq_one {p : T.Vertex} {a b : T.HalfEdge} (hp : T.IsBoundaryVertex p)
    (ha : a.vertex = p) (h : T.IsClockwiseTo a b) : T.clockwiseSign p a b = 1 := by
  have hb : b.vertex = p := (vertex_eq_of_isClockwiseTo T h).symm.trans ha
  rw [clockwiseSign, if_pos ⟨ha, hb⟩, if_pos h,
    if_neg (not_isClockwiseTo_symm T (ha ▸ hp) h)]
  rfl

/-- A rule to compute the sign.  At a vertex on the boundary, the half-edge that starts at a
corner `c` of a face, along the side that starts there, and the half-edge that ends at a corner
`c'`, along the side that ends there, have the sign `1` when `c'` is reached from `c` by going
counterclockwise through zero or more corners. -/
theorem clockwiseSign_halfEdge_of_reflTransGen {c c' : F × Fin 3}
    (hp : T.IsBoundaryVertex (T.vertex c.1 c.2))
    (h : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c') :
    T.clockwiseSign (T.vertex c.1 c.2) (T.halfEdge c.1 c.2 false)
      (T.halfEdge c'.1 (c'.2 + 2) true) = 1 :=
  clockwiseSign_eq_one T hp rfl ⟨c, c', h, rfl, rfl⟩

/-- The half-edge that starts at a corner is clockwise to the half-edge that starts at a later
corner at the same vertex. -/
theorem isClockwiseTo_false_false {c d : F × Fin 3}
    (h : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c d) (hne : c ≠ d) :
    T.IsClockwiseTo (T.halfEdge c.1 c.2 false) (T.halfEdge d.1 d.2 false) := by
  rcases Relation.ReflTransGen.cases_tail h with h1 | ⟨d', h1, h2⟩
  · exact absurd h1.symm hne
  · exact ⟨c, d', h1, rfl, (T.halfEdge_false_eq_halfEdge_true_iff.2 h2).symm⟩

/-- The half-edge that ends at a corner is clockwise to the half-edge that ends at a later
corner at the same vertex. -/
theorem isClockwiseTo_true_true {c d : F × Fin 3}
    (h : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c d) (hne : c ≠ d) :
    T.IsClockwiseTo (T.halfEdge c.1 (c.2 + 2) true) (T.halfEdge d.1 (d.2 + 2) true) := by
  rcases Relation.ReflTransGen.cases_head h with h1 | ⟨c', h1, h2⟩
  · exact absurd h1 hne
  · exact ⟨c', d, h2, T.halfEdge_false_eq_halfEdge_true_iff.2 h1, rfl⟩

/-- The half-edge that starts at a corner and a different half-edge that ends at a corner at
the same vertex: one of them is clockwise to the other. -/
theorem isClockwiseTo_false_true_total {c c' : F × Fin 3}
    (hv : T.vertex c.1 c.2 = T.vertex c'.1 c'.2)
    (hne : T.halfEdge c.1 c.2 false ≠ T.halfEdge c'.1 (c'.2 + 2) true) :
    T.IsClockwiseTo (T.halfEdge c.1 c.2 false) (T.halfEdge c'.1 (c'.2 + 2) true) ∨
      T.IsClockwiseTo (T.halfEdge c'.1 (c'.2 + 2) true) (T.halfEdge c.1 c.2 false) := by
  rcases T.reflTransGen_cornerGlued_total hv with h | h
  · exact Or.inl ⟨c, c', h, rfl, rfl⟩
  · rcases Relation.ReflTransGen.cases_head h with h1 | ⟨c'', h1, h2⟩
    · exact Or.inl ⟨c, c', h1 ▸ Relation.ReflTransGen.refl, rfl, rfl⟩
    · have hb : T.halfEdge c''.1 c''.2 false = T.halfEdge c'.1 (c'.2 + 2) true :=
        T.halfEdge_false_eq_halfEdge_true_iff.2 h1
      rcases Relation.ReflTransGen.cases_tail h2 with h3 | ⟨d, h3, h4⟩
      · exact absurd (h3 ▸ hb) hne
      · exact Or.inr ⟨c'', d, h3, hb, (T.halfEdge_false_eq_halfEdge_true_iff.2 h4).symm⟩

/-- Two different half-edges incident to the same vertex are comparable: one of them is
clockwise to the other. -/
theorem isClockwiseTo_total {a b : T.HalfEdge} (hv : a.vertex = b.vertex) (hab : a ≠ b) :
    T.IsClockwiseTo a b ∨ T.IsClockwiseTo b a := by
  have e : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  obtain ⟨f, k, x, rfl⟩ := T.exists_halfEdge_eq a
  obtain ⟨g, m, y, rfl⟩ := T.exists_halfEdge_eq b
  cases x <;> cases y
  · rw [vertex_halfEdge_false, vertex_halfEdge_false] at hv
    have hne : ((f, k) : F × Fin 3) ≠ (g, m) := fun h => hab (by rw [(Prod.mk.inj h).1,
      (Prod.mk.inj h).2])
    rcases T.reflTransGen_cornerGlued_total (c := (f, k)) (d := (g, m)) hv with h | h
    · exact Or.inl (isClockwiseTo_false_false T h hne)
    · exact Or.inr (isClockwiseTo_false_false T h (Ne.symm hne))
  · rw [vertex_halfEdge_false, vertex_halfEdge_true] at hv
    have h := isClockwiseTo_false_true_total T (c := (f, k)) (c' := (g, m + 1)) hv
    simp only [e] at h
    exact h hab
  · rw [vertex_halfEdge_true, vertex_halfEdge_false] at hv
    have h := isClockwiseTo_false_true_total T (c := (g, m)) (c' := (f, k + 1)) hv.symm
    simp only [e] at h
    exact (h (Ne.symm hab)).symm
  · rw [vertex_halfEdge_true, vertex_halfEdge_true] at hv
    have hne : ((f, k + 1) : F × Fin 3) ≠ (g, m + 1) := fun h => hab (by
      rw [(Prod.mk.inj h).1, add_right_cancel (Prod.mk.inj h).2])
    rcases T.reflTransGen_cornerGlued_total (c := (f, k + 1)) (d := (g, m + 1)) hv with h | h
    · have h' := isClockwiseTo_true_true T h hne
      simp only [e] at h'
      exact Or.inl h'
    · have h' := isClockwiseTo_true_true T h (Ne.symm hne)
      simp only [e] at h'
      exact Or.inr h'

/-- At a vertex on the boundary two different half-edges incident to the vertex have the sign
`1` or `-1`: one of them is clockwise to the other. -/
theorem clockwiseSign_eq_one_or_neg_one {p : T.Vertex} {a b : T.HalfEdge}
    (hp : T.IsBoundaryVertex p) (ha : a.vertex = p) (hb : b.vertex = p) (hab : a ≠ b) :
    T.clockwiseSign p a b = 1 ∨ T.clockwiseSign p a b = -1 := by
  rcases isClockwiseTo_total T (ha.trans hb.symm) hab with h | h
  · exact Or.inl (clockwiseSign_eq_one T hp ha h)
  · refine Or.inr ?_
    rw [clockwiseSign_swap T p b a, clockwiseSign_eq_one T hp hb h]

/-- At a vertex on the boundary the sign of two half-edges incident to the vertex is `1`
exactly when the first is clockwise to the second, and `-1` exactly when the second is
clockwise to the first. -/
theorem clockwiseSign_eq_one_iff {p : T.Vertex} {a b : T.HalfEdge} (hp : T.IsBoundaryVertex p)
    (ha : a.vertex = p) (hb : b.vertex = p) :
    (T.clockwiseSign p a b = 1 ↔ T.IsClockwiseTo a b) ∧
      (T.clockwiseSign p a b = -1 ↔ T.IsClockwiseTo b a) := by
  refine ⟨⟨fun h => ?_, clockwiseSign_eq_one T hp ha⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    by_cases hba : T.IsClockwiseTo b a
    · rw [clockwiseSign_swap T p b a, clockwiseSign_eq_one T hp hb hba] at h
      omega
    · rw [clockwiseSign, if_pos ⟨ha, hb⟩, if_neg hn, if_neg hba] at h
      omega
  · by_contra hn
    by_cases hab : T.IsClockwiseTo a b
    · rw [clockwiseSign_eq_one T hp ha hab] at h
      omega
    · rw [clockwiseSign, if_pos ⟨ha, hb⟩, if_neg hab, if_neg hn] at h
      omega
  · rw [clockwiseSign_swap T p b a, clockwiseSign_eq_one T hp hb h]

/-- Around a vertex in the interior of the surface the corners form a cycle, and every
half-edge incident to the vertex is clockwise to every half-edge incident to it. -/
theorem isClockwiseTo_of_not_isBoundaryVertex {a b : T.HalfEdge}
    (hp : ¬ T.IsBoundaryVertex a.vertex) (hv : a.vertex = b.vertex) : T.IsClockwiseTo a b := by
  have e : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have e' : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have hs : ∃ c : F × Fin 3, T.halfEdge c.1 c.2 false = a := by
    obtain ⟨f, k, x, rfl⟩ := T.exists_halfEdge_eq a
    cases x
    · exact ⟨(f, k), rfl⟩
    · have hb : ¬ T.IsBoundaryEdge (T.side f k) := fun hb => hp ⟨f, k, hb, Or.inr rfl⟩
      obtain ⟨q, hq, hq'⟩ := T.exists_ne_and_side_eq_of_not_isBoundaryEdge hb
      exact ⟨q, T.halfEdge_eq_halfEdge_iff.2 (Or.inr ⟨hq, hq', by decide⟩)⟩
  have he : ∃ c : F × Fin 3, T.halfEdge c.1 (c.2 + 2) true = b := by
    obtain ⟨g, m, y, rfl⟩ := T.exists_halfEdge_eq b
    cases y
    · have hb : ¬ T.IsBoundaryEdge (T.side g m) :=
        fun hb => hp (hv ▸ ⟨g, m, hb, Or.inl rfl⟩)
      obtain ⟨q, hq, hq'⟩ := T.exists_ne_and_side_eq_of_not_isBoundaryEdge hb
      refine ⟨(q.1, q.2 + 1), ?_⟩
      simp only [e]
      exact T.halfEdge_eq_halfEdge_iff.2 (Or.inr ⟨hq, hq', by decide⟩)
    · refine ⟨(g, m + 1), ?_⟩
      simp only [e]
  obtain ⟨c, rfl⟩ := hs
  obtain ⟨c', rfl⟩ := he
  rw [vertex_halfEdge_false, vertex_halfEdge_true, e'] at hv
  rcases T.reflTransGen_cornerGlued_total hv with h | h
  · exact ⟨c, c', h, rfl, rfl⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h1 | h1
    · exact ⟨c, c', h1 ▸ Relation.ReflTransGen.refl, rfl, rfl⟩
    · have hcyc := T.transGen_cornerGlued_self_of_not_isBoundaryVertex (c := c') (hv ▸ hp)
      exact ⟨c, c', (T.transGen_cornerGlued_symm hcyc h1).to_reflTransGen, rfl, rfl⟩

/-- The default outside the source's setting: at a vertex in the interior of the surface, which
is not an end of a boundary edge, every sign is `0`. -/
theorem clockwiseSign_eq_zero_of_not_isBoundaryVertex {p : T.Vertex}
    (hp : ¬ T.IsBoundaryVertex p) (a b : T.HalfEdge) : T.clockwiseSign p a b = 0 := by
  rw [clockwiseSign]
  by_cases h : a.vertex = p ∧ b.vertex = p
  · rw [if_pos h,
      if_pos (isClockwiseTo_of_not_isBoundaryVertex T (h.1 ▸ hp) (h.1.trans h.2.symm)),
      if_pos (isClockwiseTo_of_not_isBoundaryVertex T (h.2 ▸ hp) (h.2.trans h.1.symm))]
    rfl
  · rw [if_neg h]

/-- Every edge has exactly two half-edges. -/
theorem exists_halfEdge_pair (e : E) :
    ∃ a b : T.HalfEdge, a ≠ b ∧ ∀ h : T.HalfEdge, h.edge = e ↔ h = a ∨ h = b := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  refine ⟨T.halfEdge f k false, T.halfEdge f k true, fun h => ?_, fun h => ?_⟩
  · rcases T.halfEdge_eq_halfEdge_iff.1 h with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd h1 (by decide)
    · exact h1 rfl
  · obtain ⟨g, m, x, rfl⟩ := T.exists_halfEdge_eq h
    rw [edge_halfEdge, halfEdge_eq_halfEdge_iff, halfEdge_eq_halfEdge_iff]
    constructor
    · intro hs
      by_cases hgm : ((g, m) : F × Fin 3) = (f, k)
      · cases x
        · exact Or.inl (Or.inl ⟨hgm, rfl⟩)
        · exact Or.inr (Or.inl ⟨hgm, rfl⟩)
      · cases x
        · exact Or.inr (Or.inr ⟨hgm, hs, by decide⟩)
        · exact Or.inl (Or.inr ⟨hgm, hs, by decide⟩)
    · rintro ((⟨h1, -⟩ | ⟨-, h1, -⟩) | (⟨h1, -⟩ | ⟨-, h1, -⟩))
      · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
      · exact h1
      · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]
      · exact h1

/-- The local signs add up to the orientation matrix of Muller, which counts pairs of corners:
its entry at the edges `a`, `b` is the sum of the signs `P_p(a', b')` over the vertices `p`, the
half-edges `a'` of `a` and the half-edges `b'` of `b`. -/
theorem orientationMatrix_eq_sum_clockwiseSign [Fintype F] [DecidableEq E] [Fintype T.Vertex]
    [Fintype T.HalfEdge] (a b : E) :
    T.orientationMatrix a b = ∑ p : T.Vertex, ∑ a' : T.HalfEdge, ∑ b' : T.HalfEdge,
      if a'.edge = a ∧ b'.edge = b then T.clockwiseSign p a' b' else 0 :=
  (T.sum_clockwiseSign_eq_orientationMatrix a b).symm

end

/-! ### Values -/

/-- The labelling of the ideal triangle: the side `k` lies on the edge `k`. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, triangulated by itself. -/
def tri : IdealTriangulation (IdealRealization triSide) Unit (Fin 3) :=
  ofSide triSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the square cut by the diagonal `0`: the sides of the square are
`1, 2, 3, 4` in counterclockwise order, and the diagonal joins the common vertex of `4` and `1`
to the common vertex of `2` and `3`. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square, glued from two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- The labelling of the annulus with one marked point on each boundary circle: two arcs `0`
and `1` join the two marked points, `2` is the outer and `3` the inner boundary edge. -/
def annSide : Fin 2 → Fin 3 → Fin 4 := ![![2, 0, 1], ![1, 3, 0]]

/-- The annulus, glued from two ideal triangles along two sides of each. -/
def ann : IdealTriangulation (IdealRealization annSide) (Fin 2) (Fin 4) :=
  ofSide annSide (by decide) (by unfold SideLeTwo; decide)

/-- The vertex of each corner of the annulus: `0` is the marked point of the outer circle and
`1` the marked point of the inner circle. -/
def annVertex : Fin 2 × Fin 3 → Fin 2 := fun c =>
  (![![0, 0, 1], ![0, 1, 1]] : Fin 2 → Fin 3 → Fin 2) c.1 c.2

/-- The rank of each corner of the annulus in the chain of corners at its vertex, counted
counterclockwise from the boundary. -/
def annRank : Fin 2 × Fin 3 → ℕ := fun c =>
  (![![0, 2, 1], ![1, 0, 2]] : Fin 2 → Fin 3 → ℕ) c.1 c.2

/-- The labelling of the once-punctured torus: two triangles with the same three edges. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles along all their sides. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- Every edge of the ideal triangle is a boundary edge. -/
theorem tri_isBoundaryEdge (e : Fin 3) : tri.IsBoundaryEdge e := by
  have key : ∀ e : Fin 3, ∃! p : Unit × Fin 3, triSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

/-- No two corners of the ideal triangle are glued. -/
theorem not_cornerGlued_triSide (p q : Unit × Fin 3) : ¬ CornerGlued triSide p q := by
  unfold CornerGlued
  revert p q
  decide

/-- The ideal triangle.  At the vertex `1` the side `1` starts and the side `0` ends, and the
triangle lies counterclockwise of the side `1` and clockwise of the side `0`: the half-edge of
`1` is clockwise to the half-edge of `0`, with the sign `1`, and the half-edge of `0` is
counterclockwise to the half-edge of `1`, with the sign `-1`. -/
theorem clockwiseSign_tri :
    tri.clockwiseSign (tri.vertex () 1) (tri.halfEdge () 1 false) (tri.halfEdge () 0 true) = 1 ∧
      tri.clockwiseSign (tri.vertex () 1) (tri.halfEdge () 0 true) (tri.halfEdge () 1 false) =
        -1 := by
  have h : tri.clockwiseSign (tri.vertex () 1) (tri.halfEdge () 1 false)
      (tri.halfEdge () 0 true) = 1 :=
    clockwiseSign_halfEdge_of_reflTransGen tri (c := ((), 1)) (c' := ((), 1))
      ⟨(), 1, tri_isBoundaryEdge 1, Or.inl rfl⟩ Relation.ReflTransGen.refl
  exact ⟨h, by rw [clockwiseSign_swap, h]⟩

/-- The same two half-edges of the ideal triangle have the sign `0` at the two other vertices,
to which they are not both incident. -/
theorem clockwiseSign_tri_of_ne :
    tri.clockwiseSign (tri.vertex () 0) (tri.halfEdge () 1 false) (tri.halfEdge () 0 true) = 0 ∧
      tri.clockwiseSign (tri.vertex () 2) (tri.halfEdge () 1 false) (tri.halfEdge () 0 true) =
        0 := by
  have h : ∀ p q : Unit × Fin 3, CornerGlued tri.side p q → p.2 = q.2 := fun p q hpq =>
    absurd hpq (not_cornerGlued_triSide p q)
  exact ⟨clockwiseSign_of_vertex_ne_left tri
      (vertex_ne_of_label tri (fun c => c.2) h (f := ()) (g := ()) (k := 1) (m := 0) (by decide)),
    clockwiseSign_of_vertex_ne_left tri
      (vertex_ne_of_label tri (fun c => c.2) h (f := ()) (g := ()) (k := 1) (m := 2) (by decide))⟩

/-- The sides `1`, `2`, `3`, `4` of the square are boundary edges. -/
theorem quad_isBoundaryEdge (e : Fin 5) (he : e ≠ 0) : quad.IsBoundaryEdge e := by
  have key : ∀ e : Fin 5, e ≠ 0 → ∃! p : Fin 2 × Fin 3, quadSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e he

/-- The corner `(1, 0)` of the square follows the corner `(0, 0)` counterclockwise around the
end of the diagonal at which they lie. -/
theorem cornerGlued_quadSide : CornerGlued quadSide (1, 0) (0, 0) := by
  unfold CornerGlued
  decide

/-- The square cut by the diagonal `0`.  At the end of the diagonal where the corners `(0, 0)`
and `(1, 0)` lie, the half-edges are, in counterclockwise order, those of the side `1`, of the
diagonal and of the side `4`.  The half-edge of the diagonal is the starting half of a side of
one triangle and the ending half of a side of the other.  The half-edge of `1` is clockwise to
the half-edge of `4`, with the sign `1`, although the two sides lie on different triangles;
the half-edge of `1` is clockwise to the half-edge of the diagonal, which is clockwise to the
half-edge of `4`. -/
theorem clockwiseSign_quad :
    (quad.halfEdge 0 0 false).edge = 1 ∧ (quad.halfEdge 1 2 true).edge = 4 ∧
      quad.halfEdge 1 0 false = quad.halfEdge 0 2 true ∧
      quad.clockwiseSign (quad.vertex 0 0) (quad.halfEdge 0 0 false) (quad.halfEdge 1 2 true) =
        1 ∧
      quad.clockwiseSign (quad.vertex 0 0) (quad.halfEdge 1 2 true) (quad.halfEdge 0 0 false) =
        -1 ∧
      quad.clockwiseSign (quad.vertex 0 0) (quad.halfEdge 0 0 false) (quad.halfEdge 0 2 true) =
        1 ∧
      quad.clockwiseSign (quad.vertex 0 0) (quad.halfEdge 1 0 false) (quad.halfEdge 1 2 true) =
        1 := by
  have hp : quad.IsBoundaryVertex (quad.vertex 0 0) :=
    ⟨0, 0, quad_isBoundaryEdge 1 (by decide), Or.inl rfl⟩
  have hv : quad.vertex 1 0 = quad.vertex 0 0 := Quot.sound cornerGlued_quadSide
  have hstep : Relation.ReflTransGen (fun p q => CornerGlued quad.side q p)
      ((0, 0) : Fin 2 × Fin 3) (1, 0) := Relation.ReflTransGen.single cornerGlued_quadSide
  have h1 : quad.clockwiseSign (quad.vertex 0 0) (quad.halfEdge 0 0 false)
      (quad.halfEdge 1 2 true) = 1 :=
    clockwiseSign_halfEdge_of_reflTransGen quad (c := (0, 0)) (c' := (1, 0)) hp hstep
  have h2 := clockwiseSign_halfEdge_of_reflTransGen quad (c := (0, 0)) (c' := (0, 0)) hp
    Relation.ReflTransGen.refl
  have h3 := clockwiseSign_halfEdge_of_reflTransGen quad (c := (1, 0)) (c' := (1, 0))
    (hv ▸ hp) Relation.ReflTransGen.refl
  rw [hv] at h3
  refine ⟨rfl, rfl, ?_, h1, by rw [clockwiseSign_swap, h1], h2, h3⟩
  exact (quad.halfEdge_false_eq_halfEdge_true_iff (c := (1, 0)) (d := (0, 0))).2
    cornerGlued_quadSide

/-- The outer edge `2` and the inner edge `3` of the annulus are boundary edges. -/
theorem ann_isBoundaryEdge : ann.IsBoundaryEdge 2 ∧ ann.IsBoundaryEdge 3 := by
  have key : (∃! p : Fin 2 × Fin 3, annSide p.1 p.2 = 2) ∧
      ∃! p : Fin 2 × Fin 3, annSide p.1 p.2 = 3 := by
    unfold ExistsUnique
    decide
  exact key

/-- The annulus with one marked point on each boundary circle.  Each of the arcs `0`, `1` has
one half-edge at the outer marked point and one at the inner marked point.  At each of the two
marked points the half-edge of `1` is clockwise to the half-edge of `0`, with the sign `1`; a
half-edge at the outer marked point and one at the inner marked point have the sign `0`.  The
four signs of the half-edges of `1` and of `0` at either marked point add up to `2`, the entry
of the orientation matrix. -/
theorem clockwiseSign_ann :
    (ann.halfEdge 1 0 false).edge = 1 ∧ (ann.halfEdge 0 2 false).edge = 1 ∧
      (ann.halfEdge 1 2 true).edge = 0 ∧ (ann.halfEdge 0 1 true).edge = 0 ∧
      ann.clockwiseSign (ann.vertex 1 0) (ann.halfEdge 1 0 false) (ann.halfEdge 1 2 true) = 1 ∧
      ann.clockwiseSign (ann.vertex 0 2) (ann.halfEdge 0 2 false) (ann.halfEdge 0 1 true) = 1 ∧
      ann.clockwiseSign (ann.vertex 1 0) (ann.halfEdge 1 0 false) (ann.halfEdge 0 1 true) = 0 ∧
      ann.clockwiseSign (ann.vertex 0 2) (ann.halfEdge 1 0 false) (ann.halfEdge 0 1 true) = 0 ∧
      ann.clockwiseSign (ann.vertex 1 0) (ann.halfEdge 0 2 false) (ann.halfEdge 1 2 true) = 0 ∧
      ann.clockwiseSign (ann.vertex 0 2) (ann.halfEdge 0 2 false) (ann.halfEdge 1 2 true) = 0 ∧
      ann.orientationMatrix 1 0 = 2 := by
  have hg : ∀ p q : Fin 2 × Fin 3, CornerGlued ann.side p q → annVertex p = annVertex q := by
    change ∀ p q : Fin 2 × Fin 3, CornerGlued annSide p q → annVertex p = annVertex q
    unfold CornerGlued
    decide
  have hne : ann.vertex 0 2 ≠ ann.vertex 1 0 :=
    vertex_ne_of_label ann annVertex hg (f := 0) (g := 1) (k := 2) (m := 0) (by decide)
  have hout : ann.vertex 1 0 = ann.vertex 0 0 :=
    Quot.sound (show CornerGlued annSide (1, 0) (0, 0) by unfold CornerGlued; decide)
  have hin : ann.vertex 0 2 = ann.vertex 1 1 :=
    Quot.sound (show CornerGlued annSide (0, 2) (1, 1) by unfold CornerGlued; decide)
  have hpo : ann.IsBoundaryVertex (ann.vertex 1 0) :=
    ⟨0, 0, ann_isBoundaryEdge.1, Or.inl hout.symm⟩
  have hpi : ann.IsBoundaryVertex (ann.vertex 0 2) :=
    ⟨1, 1, ann_isBoundaryEdge.2, Or.inl hin.symm⟩
  refine ⟨rfl, rfl, rfl, rfl,
    clockwiseSign_halfEdge_of_reflTransGen ann (c := (1, 0)) (c' := (1, 0)) hpo
      Relation.ReflTransGen.refl,
    clockwiseSign_halfEdge_of_reflTransGen ann (c := (0, 2)) (c' := (0, 2)) hpi
      Relation.ReflTransGen.refl,
    clockwiseSign_of_vertex_ne_right ann hne,
    clockwiseSign_of_vertex_ne_left ann hne.symm,
    clockwiseSign_of_vertex_ne_left ann hne,
    clockwiseSign_of_vertex_ne_right ann hne.symm, ?_⟩
  change Surface.orientationMatrix annSide 1 0 = 2
  rw [Surface.orientationMatrix_eq_of_rank annSide annVertex annRank
    (by unfold CornerGlued; decide) (by unfold CornerGlued; decide) (by decide)]
  decide

/-- The once-punctured torus, outside the source's setting.  It has no boundary edge, its only
vertex lies in the interior of the surface and the six corners form one cycle around it, so
every half-edge is clockwise to every half-edge, and every sign is `0`. -/
theorem clockwiseSign_torus (p : torus.Vertex) (a b : torus.HalfEdge) :
    torus.clockwiseSign p a b = 0 := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact clockwiseSign_eq_zero_of_not_isBoundaryVertex torus (fun ⟨_, _, hb, _⟩ => key _ hb) a b

end ClockwiseSignSanity

end Surface

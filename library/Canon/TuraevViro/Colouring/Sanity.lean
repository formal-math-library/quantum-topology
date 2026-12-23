/-
Tests of the admissible colourings.
-/
import Canon.TuraevViro.Colouring
import Canon.TuraevViro.GluedTetrahedra.Sanity
import Canon.Lemmas.TuraevViro.Colouring

/-!
# Tests of the admissible colourings

The set of admissible colourings of a triangulation by glued tetrahedra: the zero colouring, a
description by the triangles spanned by three vertices of a tetrahedron, the growth with the level,
and the admissible colourings of the two small triangulations declared in the tests of the
triangulations.  The rotated tetrahedron `rotated` has one tetrahedron and two edges, and
`rotatedColouring a b` is its colouring with the colour `a` on the four outer edges and `b` on the
two diagonals.  The doubled tetrahedron `doubled I` has two tetrahedra and six edges, and
`doubledColouring I g` is its colouring by the colours `g s` of the six edges of a tetrahedron;
without ideal vertices it triangulates the 3-sphere.
-/

namespace TuraevViro.ColouringSanity

open GluedTetrahedra rotatedTetrahedron GluedTetrahedraSanity

variable {M : Type*} [TopologicalSpace M]

/-- The colouring with all colours zero is admissible at every level `r ≥ 2`. -/
theorem zero_mem_admissibleColourings (T : GluedTetrahedra M) (r : ℕ) (hr : 2 ≤ r) :
    (fun _ => 0) ∈ T.admissibleColourings r := by
  classical
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun _ => by omega, fun x => ?_⟩
  simp only [sideColours, colour, Admissible]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨0, rfl⟩, by omega⟩

/-- A colouring is admissible at the level `r` exactly when its colours are at most `r - 2` and,
in every tetrahedron, the colours of the three edges joining any three distinct vertices form an
admissible triple: the sides of a tetrahedron are its triangles, and neither the order of the
vertices nor that of the edges matters. -/
theorem mem_admissibleColourings_iff (T : GluedTetrahedra M) (r : ℕ) (c : T.Edge → ℕ) :
    c ∈ T.admissibleColourings r ↔ (∀ e, c e + 2 ≤ r) ∧
      ∀ (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
        Admissible r (T.colour c t a b hab) (T.colour c t a d had) (T.colour c t b d hbd) := by
  classical
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => by have := h1 e; omega, fun t a b d hab had hbd => ?_⟩
    obtain ⟨x, hx⟩ := T.exists_sideMultiset_eq c t a b d hab had hbd
    exact (admissible_congr (hx.trans (T.sideColours_multiset c (t, x)).symm)).2 (h2 (t, x))
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => by have := h1 e; omega, fun x => h2 x.1 _ _ _ (succAbove_ne x.2 (by decide))
      (succAbove_ne x.2 (by decide)) (succAbove_ne x.2 (by decide))⟩

/-- A colouring that is admissible at a level is admissible at every higher level. -/
theorem admissibleColourings_mono (T : GluedTetrahedra M) {r r' : ℕ} (h : r ≤ r') :
    T.admissibleColourings r ⊆ T.admissibleColourings r' := by
  classical
  refine Finset.subset_iff.mpr fun c hc => ?_
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range] at hc ⊢
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun e => by have := h1 e; omega, fun x => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h2 x
  exact ⟨by omega, by omega, by omega, a4, a5, a6, a7, by omega⟩

/-! ### The rotated tetrahedron -/

/-- The colouring of the rotated tetrahedron with the colour `b` on the two diagonals `{0, 2}` and
`{1, 3}` of the tetrahedron and the colour `a` on its four other edges: the rotation of the
vertices, by which the sides are glued, exchanges the two diagonals, so that being a diagonal is a
property of the edges of the triangulation. -/
def rotatedColouring (a b : ℕ) : rotated.Edge → ℕ := fun e =>
  if Quot.lift (fun x : Unit × TetEdge => decide (x.2.1 = {0, 2} ∨ x.2.1 = {1, 3})) (by
    have key : ∀ s s' : TetEdge, s'.1 = s.1.image (Equiv.addRight (1 : Fin 4)) →
        decide (s.1 = {0, 2} ∨ s.1 = {1, 3}) = decide (s'.1 = {0, 2} ∨ s'.1 = {1, 3}) := by decide
    rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩ ⟨f, -, -, -, h⟩
    exact key s s' h) e then b else a

/-- The colourings of the rotated tetrahedron of these tests are those of the lemma library. -/
theorem rotatedColouring_eq (a b : ℕ) : rotatedColouring a b = colouring a b :=
  rfl

/-- In the rotated tetrahedron both faces have two edges in the class of the four outer edges and
one in the class of the two diagonals: the colouring with the colour `a` on the outer edges and
`b` on the diagonals is admissible exactly when `(a, a, b)` is an admissible triple. -/
theorem rotatedColouring_mem_admissibleColourings_iff (r a b : ℕ) :
    rotatedColouring a b ∈ rotated.admissibleColourings r ↔ Admissible r a a b :=
  colouring_mem_admissibleColourings r a b

/-- The colours `(1, 0)` give an admissible colouring of the rotated tetrahedron at the level
`3`. -/
theorem rotatedColouring_one_zero_mem : rotatedColouring 1 0 ∈ rotated.admissibleColourings 3 :=
  (rotatedColouring_mem_admissibleColourings_iff 3 1 0).2 (by decide)

/-- The colours `(0, 1)` do not: a face would carry `0, 0, 1`, against the triangle
inequality. -/
theorem rotatedColouring_zero_one_notMem :
    rotatedColouring 0 1 ∉ rotated.admissibleColourings 3 :=
  fun h => absurd ((rotatedColouring_mem_admissibleColourings_iff 3 0 1).1 h) (by decide)

/-- The colours `(1, 1)` do not: a face would carry `1, 1, 1`, of odd sum. -/
theorem rotatedColouring_one_one_notMem :
    rotatedColouring 1 1 ∉ rotated.admissibleColourings 3 :=
  fun h => absurd ((rotatedColouring_mem_admissibleColourings_iff 3 1 1).1 h) (by decide)

/-- The colours `(2, 0)` are not admissible at the level `3`, where the colours are `0` and `1`,
and are admissible at the level `4`. -/
theorem rotatedColouring_two_zero_mem_iff :
    rotatedColouring 2 0 ∉ rotated.admissibleColourings 3 ∧
      rotatedColouring 2 0 ∈ rotated.admissibleColourings 4 :=
  ⟨fun h => absurd ((rotatedColouring_mem_admissibleColourings_iff 3 2 0).1 h) (by decide),
    (rotatedColouring_mem_admissibleColourings_iff 4 2 0).2 (by decide)⟩

/-- Every colouring of the rotated tetrahedron is given by its colours on an outer edge and on a
diagonal, so the admissible ones at the level `r` correspond to the pairs `(a, b)` with
`(a, a, b)` admissible. -/
theorem eq_rotatedColouring (c : rotated.Edge → ℕ) :
    c = rotatedColouring (c (rotated.edge () ⟨{0, 1}, rfl⟩))
      (c (rotated.edge () ⟨{0, 2}, rfl⟩)) :=
  eq_colouring c

/-- The rotated tetrahedron has `2`, `4` and `6` admissible colourings at the levels `3`, `4`
and `5`. -/
theorem card_admissibleColourings_rotated :
    (rotated.admissibleColourings 3).card = 2 ∧ (rotated.admissibleColourings 4).card = 4 ∧
      (rotated.admissibleColourings 5).card = 6 := by
  show (rotatedTetrahedron.admissibleColourings 3).card = 2 ∧
    (rotatedTetrahedron.admissibleColourings 4).card = 4 ∧
      (rotatedTetrahedron.admissibleColourings 5).card = 6
  simp only [Finset.card_eq_sum_ones, sum_admissibleColourings]
  decide

/-! ### The doubled tetrahedron and the 3-sphere -/

/-- The colouring of the doubled tetrahedron that gives the colour `g s` to both copies of the
edge `s` of the tetrahedron: the gluings identify each edge of the first tetrahedron with the same
edge of the second, so that an edge of the triangulation is carried by one edge `s`. -/
def doubledColouring (I : Fin 4 → Prop) (g : TetEdge → ℕ) : (doubled I).Edge → ℕ := fun e =>
  g (Quot.lift (fun x : Bool × TetEdge => x.2) (by
    rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, -, -, -, h⟩
    exact Subtype.ext (by simpa using h.symm)) e)

/-- The colourings of the doubled tetrahedron of these tests are those of the lemma library. -/
theorem doubledColouring_eq (I : Fin 4 → Prop) (g : TetEdge → ℕ) :
    doubledColouring I g = doubledTetrahedron.colouring I g :=
  rfl

/-- In the doubled tetrahedron, the colouring with the colour `1` on the three edges at the
vertex `0` and the colour `0` on the other three is admissible at the level `3`: every side has
two edges of colour `1` or none. -/
theorem doubledColouring_mem_admissibleColourings (I : Fin 4 → Prop) :
    doubledColouring I (fun s => if (0 : Fin 4) ∈ s.1 then 1 else 0) ∈
      (doubled I).admissibleColourings 3 := by
  rw [doubledColouring_eq]
  refine (doubledTetrahedron.colouring_mem_admissibleColourings I 3 _).2 ⟨?_, ?_⟩
  · decide
  · decide

/-- In the doubled tetrahedron, the colouring with the colour `1` on the edge `{0, 1}` alone is
not admissible at any level: the side opposite to the vertex `3` has the colours `1, 0, 0`. -/
theorem doubledColouring_notMem_admissibleColourings (I : Fin 4 → Prop) (r : ℕ) :
    doubledColouring I (fun s => if s.1 = {0, 1} then 1 else 0) ∉
      (doubled I).admissibleColourings r := by
  rw [doubledColouring_eq]
  intro h
  obtain ⟨-, -, -, -, h⟩ := (doubledTetrahedron.colouring_mem_admissibleColourings I r _).1 h
  have := h.2.2.2.2.2.2.1
  revert this
  decide

/-- The colours `1, 1, 2, 1, 1, 0` of the six edges `{0, 1}`, `{0, 2}`, `{1, 2}`, `{2, 3}`,
`{1, 3}`, `{0, 3}` of a tetrahedron: the colour `2` on the edge `{1, 2}`, `0` on the opposite edge
`{0, 3}` and `1` on the four other edges. -/
def skewColours : TetEdge → ℕ := fun s =>
  if s.1 = {1, 2} then 2 else if s.1 = {0, 3} then 0 else 1

/-- The six colours of `skewColours`. -/
theorem skewColours_apply :
    skewColours (TetEdge.mk' 0 1 (by decide)) = 1 ∧ skewColours (TetEdge.mk' 0 2 (by decide)) = 1 ∧
      skewColours (TetEdge.mk' 1 2 (by decide)) = 2 ∧
      skewColours (TetEdge.mk' 2 3 (by decide)) = 1 ∧
      skewColours (TetEdge.mk' 1 3 (by decide)) = 1 ∧
      skewColours (TetEdge.mk' 0 3 (by decide)) = 0 := by
  decide

/-- In the doubled tetrahedron, the colouring with the colour `2` on the edge `{1, 2}`, `0` on the
opposite edge `{0, 3}` and `1` on the four other edges is admissible at the level `4`, its sides
carrying the colours `1, 1, 2` or `1, 1, 0`, and not at the level `3`, where the colours are `0`
and `1`. -/
theorem doubledColouring_skewColours_mem_iff (I : Fin 4 → Prop) :
    doubledColouring I skewColours ∈ (doubled I).admissibleColourings 4 ∧
      doubledColouring I skewColours ∉ (doubled I).admissibleColourings 3 := by
  rw [doubledColouring_eq]
  refine ⟨(doubledTetrahedron.colouring_mem_admissibleColourings I 4 _).2 ⟨?_, ?_⟩, fun h => ?_⟩
  · decide
  · decide
  · have := ((doubledTetrahedron.colouring_mem_admissibleColourings I 3 _).1 h).1
      (TetEdge.mk' 1 2 (by decide))
    revert this
    decide

/-- At the level `3` the doubled tetrahedron has eight admissible colourings, whatever its ideal
vertices: the edges of colour `1` are those that join the two parts of a partition of the four
vertices, and there are eight partitions into at most two parts. -/
theorem card_admissibleColourings_doubled (I : Fin 4 → Prop) :
    ((doubled I).admissibleColourings 3).card = 8 := by
  show ((doubledTetrahedron I).admissibleColourings 3).card = 8
  rw [Finset.card_eq_sum_ones, doubledTetrahedron.sum_admissibleColourings_three]
  rfl

/-- The 3-sphere has a triangulation by two tetrahedra, glued as in the doubled tetrahedron, with
exactly eight admissible colourings at the level `3`, as many as there are cocycles modulo `2` on
its edges. -/
theorem exists_triangulation_sphere_card_admissibleColourings :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ (T.admissibleColourings 3).card = 8 := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  exact ⟨{ doubled fun _ => False with homeo := e }, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    card_admissibleColourings_doubled fun _ => False⟩

end TuraevViro.ColouringSanity

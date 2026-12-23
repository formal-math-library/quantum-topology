/-
Tests for ideal triangulations of a punctured surface given on the closed surface.
-/
import Canon.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Surface.IdealTriangulation.Sanity
import Canon.Surface.PuncturedTriangulation.Witnesses.Tetrahedron

/-!
# Tests for ideal triangulations given on the closed surface

* The closed triangle: the coordinates of its corners, which are three different points, the
  ends of the sides.
* The glued space of closed triangles: sides with the same label are identified with opposite
  directions, and their ends with them; off the corners nothing else is identified; the interior
  of a triangle and the interior of a side map injectively; the glued space is compact.
* Ideal triangulations: only the corners go to punctures; the punctures are finitely many, form
  a closed set, and there is at least one on a non-empty surface; the triangles cover; the count
  of sides.
* The triangulation restricts to the punctured surface `S = S̄ \ P`, where it is an ideal
  triangulation by ideal triangles with the same labelling and the same characteristic maps; the
  boundary of `S` is the union of the sides that are glued to nothing; the triangulation has
  `-3 χ(S) + 2 d` edges and `-2 χ(S) + d` faces, and `χ(S) < d / 2`.
* Non-examples: a surface that is not compact; no puncture; every point a puncture; punctured
  surfaces that are a plane (the sphere with one puncture), an open annulus, a closed half-plane
  or a closed strip.
* Examples: the closed triangle with its three corners; the boundary of the tetrahedron with its
  four vertices, the tetrahedral triangulation of the sphere with four punctures; any gluing
  pattern on its glued space; a triangle with two sides glued to each other; the pattern of the
  torus with one puncture; the empty surface.
* The gluing, read on the surface: on a triangulated surface two sides with the same label are
  one arc, run in opposite directions, and their ends are the same punctures crosswise; when all
  labels are different, nothing is glued.
-/

namespace Surface

namespace PuncturedTriangulationSanity

open AlgebraicTopology

/-! ### The closed triangle -/

/-- The coordinates of the corners of the closed triangle. -/
theorem triangleCorner_eq :
    (triangleCorner 0 : Fin 3 → ℝ) = ![1, 0, 0] ∧ (triangleCorner 1 : Fin 3 → ℝ) = ![0, 1, 0] ∧
      (triangleCorner 2 : Fin 3 → ℝ) = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> rw [triangleCorner_apply] <;> fin_cases j <;> simp

/-- The three corners are different points. -/
theorem triangleCorner_injective : Function.Injective triangleCorner := by
  intro i j h
  have h1 := triangleCorner_apply i i
  rw [h, triangleCorner_apply, if_pos rfl] at h1
  by_contra hij
  rw [if_neg hij] at h1
  exact one_ne_zero h1.symm

/-- A point of the closed triangle is the corner `i` exactly when its coordinate `i` is `1`. -/
theorem eq_triangleCorner_iff {x : stdSimplex ℝ (Fin 3)} {i : Fin 3} :
    x = triangleCorner i ↔ (x : Fin 3 → ℝ) i = 1 :=
  ⟨fun h => by rw [h, triangleCorner_apply, if_pos rfl], eq_triangleCorner⟩

/-- The corners `k` and `k + 1` are the ends of the side `k`: both lie on it. -/
theorem triangleCorner_mem_side (k : Fin 3) :
    (triangleCorner k : Fin 3 → ℝ) (k + 2) = 0 ∧
      (triangleCorner (k + 1) : Fin 3 → ℝ) (k + 2) = 0 := by
  rw [triangleCorner_apply, triangleCorner_apply]
  fin_cases k <;> simp

/-! ### The glued space of closed triangles -/

section Glued

variable {F E : Type*} (side : F → Fin 3 → E)

/-- Sides with the same label are glued with opposite directions: the point at the distance `t`
from the first end of one side is identified with the point at the distance `t` from the last
end of the other side. -/
theorem mk_eq_mk_of_opposite {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : side f k = side f' l) {x y : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1)) :
    ClosedRealization.mk side f x = ClosedRealization.mk side f' y := by
  refine ClosedRealization.mk_eq_mk_of_glued ⟨k, l, hne, hs, hx, hy, h, ?_⟩
  obtain ⟨-, -, -, sx⟩ := stdSimplex_coords x
  obtain ⟨-, -, -, sy⟩ := stdSimplex_coords y
  fin_cases k <;> fin_cases l <;> simp at hx hy h ⊢ <;> linarith

/-- The ends of two glued sides are identified crosswise: the first corner of one side with the
last corner of the other. -/
theorem mk_triangleCorner_eq {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : side f k = side f' l) :
    ClosedRealization.mk side f (triangleCorner k) =
        ClosedRealization.mk side f' (triangleCorner (l + 1)) ∧
      ClosedRealization.mk side f (triangleCorner (k + 1)) =
        ClosedRealization.mk side f' (triangleCorner l) := by
  constructor
  · refine mk_eq_mk_of_opposite side hne hs (triangleCorner_mem_side k).1 ?_ ?_
    · rw [triangleCorner_apply]
      fin_cases l <;> simp
    · rw [triangleCorner_apply, triangleCorner_apply]
      fin_cases k <;> fin_cases l <;> simp
  · refine mk_eq_mk_of_opposite side hne hs (triangleCorner_mem_side k).2
      (triangleCorner_mem_side l).1 ?_
    rw [triangleCorner_apply, triangleCorner_apply, if_pos rfl, if_pos rfl]

/-- Points that are identified in the glued space are corners together. -/
theorem exists_eq_one_iff_of_mk_eq {f f' : F} {x y : stdSimplex ℝ (Fin 3)}
    (h : ClosedRealization.mk side f x = ClosedRealization.mk side f' y) :
    (∃ i, (x : Fin 3 → ℝ) i = 1) ↔ ∃ i, (y : Fin 3 → ℝ) i = 1 :=
  ClosedRealization.exists_eq_one_iff_of_mk_eq h

/-- Off the corners nothing else is identified: when no label is carried by three sides, two
points of the triangles that are not corners give the same point of the glued space only if they
are equal or lie on two different sides with the same label, at positions that correspond under
the reversal of direction. -/
theorem mk_eq_mk_iff (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r) {f f' : F}
    {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ i, (x : Fin 3 → ℝ) i ≠ 1)
    (hy : ∀ i, (y : Fin 3 → ℝ) i ≠ 1) :
    ClosedRealization.mk side f x = ClosedRealization.mk side f' y ↔
      (f = f' ∧ x = y) ∨ ∃ k l : Fin 3, (f, k) ≠ (f', l) ∧ side f k = side f' l ∧
        (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (y : Fin 3 → ℝ) (l + 2) = 0 ∧
        (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) := by
  constructor
  · intro h
    have h' := (ClosedRealization.mk_toSimplex_eq_iff
      (x := ofSimplex x fun ⟨i, hi⟩ => hx i hi) (y := ofSimplex y fun ⟨i, hi⟩ => hy i hi)).1 h
    rcases (IdealRealization.mk_eq_mk_iff hle).1 h' with ⟨hf, hxy⟩ | ⟨k, l, hne, hs, h0, h1, h2, -⟩
    · exact Or.inl ⟨hf, by simpa using congrArg toSimplex hxy⟩
    · exact Or.inr ⟨k, l, hne, hs, h0, h1, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨k, l, hne, hs, h0, h1, h2⟩)
    · rfl
    · exact mk_eq_mk_of_opposite side hne hs h0 h1 h2

/-- The interior of each triangle maps injectively: a point with positive coordinates is
identified with no other point. -/
theorem eq_of_mk_eq_mk_of_pos {f f' : F} {x y : stdSimplex ℝ (Fin 3)}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i)
    (h : ClosedRealization.mk side f x = ClosedRealization.mk side f' y) : f = f' ∧ x = y := by
  have key : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3),
      Relation.EqvGen (ClosedSideGlued side) p q →
      ((∀ i, 0 < (p.2 : Fin 3 → ℝ) i) ∨ ∀ i, 0 < (q.2 : Fin 3 → ℝ) i) → p = q := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      rintro (h | h)
      · obtain ⟨k, -, -, -, h0, -⟩ := hab
        exact absurd h0 (h (k + 2)).ne'
      · obtain ⟨-, l, -, -, -, h0, -⟩ := hab
        exact absurd h0 (h (l + 2)).ne'
    | refl a => exact fun _ => rfl
    | symm a b _ ih => exact fun h => (ih h.symm).symm
    | trans a b c _ _ ih1 ih2 =>
      rintro (h | h)
      · have e := ih1 (Or.inl h)
        subst e
        exact ih2 (Or.inl h)
      · have e := ih2 (Or.inr h)
        subst e
        exact ih1 (Or.inr h)
  have e := key ⟨f, x⟩ ⟨f', y⟩ (Quot.eqvGen_exact h) (Or.inl hx)
  rw [Sigma.mk.injEq] at e
  exact ⟨e.1, eq_of_heq e.2⟩

/-- The interior of each side maps injectively: two points of one side of a triangle that are
not corners are not identified, even when the side is glued to another side of the triangle. -/
theorem eq_of_mk_eq_mk_of_side (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r) {f : F} {k : Fin 3}
    {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ i, (x : Fin 3 → ℝ) i ≠ 1)
    (hy : ∀ i, (y : Fin 3 → ℝ) i ≠ 1) (hxk : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hyk : (y : Fin 3 → ℝ) (k + 2) = 0)
    (h : ClosedRealization.mk side f x = ClosedRealization.mk side f y) : x = y := by
  rcases (mk_eq_mk_iff side hle hx hy).1 h with h | ⟨k', l', hne, -, h0, h1, -⟩
  · exact h.2
  · exfalso
    obtain ⟨-, -, -, sx⟩ := stdSimplex_coords x
    obtain ⟨-, -, -, sy⟩ := stdSimplex_coords y
    have hk' : k' = k := by
      by_contra hkk
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      fin_cases k <;> fin_cases k' <;> simp at hkk hxk h0 hx0 hx1 hx2 <;>
        first | exact hx0 (by linarith) | exact hx1 (by linarith) | exact hx2 (by linarith)
    have hl' : l' = k := by
      by_contra hkk
      have hy0 := hy 0
      have hy1 := hy 1
      have hy2 := hy 2
      fin_cases k <;> fin_cases l' <;> simp at hkk hyk h1 hy0 hy1 hy2 <;>
        first | exact hy0 (by linarith) | exact hy1 (by linarith) | exact hy2 (by linarith)
    exact hne (by rw [hk', hl'])

/-- If all sides carry different labels, nothing is glued, not even the corners. -/
theorem mk_injective_of_injective (hside : Function.Injective fun p : F × Fin 3 => side p.1 p.2)
    {f f' : F} {x y : stdSimplex ℝ (Fin 3)}
    (h : ClosedRealization.mk side f x = ClosedRealization.mk side f' y) : f = f' ∧ x = y := by
  have key : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3),
      Relation.EqvGen (ClosedSideGlued side) p q → p = q := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      obtain ⟨k, l, hne, hs, -⟩ := hab
      exact absurd (hside (a₁ := (a.1, k)) (a₂ := (b.1, l)) hs) hne
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have e := key ⟨f, x⟩ ⟨f', y⟩ (Quot.eqvGen_exact h)
  rw [Sigma.mk.injEq] at e
  exact ⟨e.1, eq_of_heq e.2⟩

/-- Every point of the glued space comes from a point of a triangle, and the inclusions of the
triangles are continuous. -/
theorem exists_mk_and_continuous :
    (∀ z : ClosedRealization side, ∃ f x, ClosedRealization.mk side f x = z) ∧
      ∀ f, Continuous (ClosedRealization.mk side f) :=
  ⟨ClosedRealization.exists_rep, ClosedRealization.continuous_mk side⟩

/-- The glued space of finitely many closed triangles is compact. -/
theorem compactSpace_closedRealization [Finite F] : CompactSpace (ClosedRealization side) :=
  inferInstance

end Glued

/-! ### Ideal triangulations: general properties -/

section Triangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- The punctures are exactly the images of the corners of the triangles. -/
theorem mem_punctures_iff (T : PuncturedIdealTriangulation Sbar P F E) (s : Sbar) :
    s ∈ P ↔
      ∃ f k, T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k)) = s := by
  refine (Set.ext_iff.1 T.range_corner s).symm.trans ?_
  exact ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨f, k, h⟩ => ⟨(f, k), h⟩⟩

/-- Only the corners go to punctures: a point of a triangle is mapped to a puncture exactly when
it is a corner of the triangle. -/
theorem toHomeomorph_mk_mem_iff (T : PuncturedIdealTriangulation Sbar P F E) (f : F)
    (x : stdSimplex ℝ (Fin 3)) :
    T.toHomeomorph (ClosedRealization.mk T.side f x) ∈ P ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 :=
  T.faceMap_mem_iff f x

/-- The triangles cover the surface, and their characteristic maps are continuous. -/
theorem exists_toHomeomorph_mk_eq (T : PuncturedIdealTriangulation Sbar P F E) :
    (∀ s : Sbar, ∃ f x, T.toHomeomorph (ClosedRealization.mk T.side f x) = s) ∧
      ∀ f, Continuous fun x => T.toHomeomorph (ClosedRealization.mk T.side f x) := by
  refine ⟨fun s => ?_, T.continuous_faceMap⟩
  obtain ⟨f, x, h⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm s)
  exact ⟨f, x, by rw [h, Homeomorph.apply_symm_apply]⟩

/-- A triangulated surface is compact. -/
theorem compactSpace (T : PuncturedIdealTriangulation Sbar P F E) : CompactSpace Sbar :=
  T.compactSpace

/-- The punctures are finitely many. -/
theorem finite_punctures (T : PuncturedIdealTriangulation Sbar P F E) : P.Finite :=
  T.finite_punctures

/-- There are at most three punctures for each triangle. -/
theorem ncard_punctures_le (T : PuncturedIdealTriangulation Sbar P F E) :
    P.ncard ≤ 3 * Nat.card F := by
  have := T.finite_faces
  rw [← T.range_corner, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, mul_comm]

/-- The punctures form a closed subset of the surface. -/
theorem isClosed_punctures (T : PuncturedIdealTriangulation Sbar P F E) : IsClosed P :=
  T.isClosed_punctures

/-- A non-empty triangulated surface has at least one puncture: `p ≥ 1`. -/
theorem punctures_nonempty [Nonempty Sbar] (T : PuncturedIdealTriangulation Sbar P F E) :
    P.Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty Sbar›
  obtain ⟨f, -, -⟩ := (exists_toHomeomorph_mk_eq T).1 s
  exact ⟨_, (mem_punctures_iff T _).2 ⟨f, 0, rfl⟩⟩

/-- Not every point of a non-empty triangulated surface is a puncture: the barycentre of a
triangle is not. -/
theorem punctures_ne_univ [Nonempty Sbar] (T : PuncturedIdealTriangulation Sbar P F E) :
    P ≠ Set.univ := by
  obtain ⟨s⟩ := ‹Nonempty Sbar›
  obtain ⟨f, -, -⟩ := (exists_toHomeomorph_mk_eq T).1 s
  intro h
  have hb : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; simp; norm_num⟩
  have hmem : T.toHomeomorph (ClosedRealization.mk T.side f ⟨_, hb⟩) ∈ P :=
    (Set.ext_iff.1 h _).2 (Set.mem_univ _)
  obtain ⟨i, hi⟩ := (toHomeomorph_mk_mem_iff T f _).1 hmem
  have hi' : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i = 1 := hi
  fin_cases i <;> simp at hi'

/-- The edges are finitely many. -/
theorem finite_edges (T : PuncturedIdealTriangulation Sbar P F E) : Finite E :=
  T.toIdealTriangulation.finite_edges

/-- The count of the sides: every triangle has three sides and every edge is at most two of
them. -/
theorem three_mul_card_faces_le (T : PuncturedIdealTriangulation Sbar P F E) :
    3 * Nat.card F ≤ 2 * Nat.card E := by
  have h := T.toIdealTriangulation.three_mul_card_faces
  have h2 := T.toIdealTriangulation.card_edges_eq_add
  omega

end Triangulation

/-! ### The punctured surface -/

section Punctured

universe u

variable {Sbar : Type u} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- **The triangulation of the punctured surface.**  An ideal triangulation given on the closed
surface `S̄` restricts to the punctured surface `S = S̄ \ P`: there `S` is obtained by gluing
ideal triangles (the triangles without their corners) along their sides, with the same
labelling of the sides and the same characteristic maps. -/
theorem exists_idealTriangulation_compl (T : PuncturedIdealTriangulation Sbar P F E) :
    ∃ T' : IdealTriangulation (Pᶜ : Set Sbar) F E, T'.side = T.side ∧
      ∀ (f : F) (x : idealTriangle), ((T'.faceMap f x : (Pᶜ : Set Sbar)) : Sbar) =
        T.toHomeomorph (ClosedRealization.mk T.side f ⟨(x : Fin 3 → ℝ), x.2.1⟩) :=
  ⟨T.toIdealTriangulation, rfl, fun _ _ => rfl⟩

/-- An ideal triangulation of `S = S̄ \ P` has `-3 χ(S) + 2 d` edges, where `d` is the number of
the edges that are a side only once. -/
theorem card_edges_eq (T : PuncturedIdealTriangulation Sbar P F E) :
    (Nat.card E : ℤ) = -3 * eulerCharacteristic (Pᶜ : Set Sbar) +
      2 * Nat.card {e : E // ∃! p : F × Fin 3, T.side p.1 p.2 = e} :=
  T.toIdealTriangulation.card_edges_eq

/-- An ideal triangulation of `S = S̄ \ P` has `-2 χ(S) + d` faces, where `d` is the number of
the edges that are a side only once. -/
theorem card_faces_eq (T : PuncturedIdealTriangulation Sbar P F E) :
    (Nat.card F : ℤ) = -2 * eulerCharacteristic (Pᶜ : Set Sbar) +
      Nat.card {e : E // ∃! p : F × Fin 3, T.side p.1 p.2 = e} :=
  T.toIdealTriangulation.card_faces_eq

/-- The edges that are a side only once are as many as the components of the boundary of the
punctured surface `S`, the boundary being taken in the topological sense. -/
theorem card_connectedComponents_boundary (T : PuncturedIdealTriangulation Sbar P F E) :
    Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set Sbar))) =
      Nat.card {e : E // ∃! p : F × Fin 3, T.side p.1 p.2 = e} :=
  T.toIdealTriangulation.card_connectedComponents_boundary

/-- The boundary of the punctured surface `S`, in the topological sense, is the union of the
sides that are glued to nothing, without their ends. -/
theorem boundary_compl_eq (T : PuncturedIdealTriangulation Sbar P F E) :
    Subtype.val '' TopManifold.boundary 2 (Pᶜ : Set Sbar) =
      {s | ∃ (f : F) (k : Fin 3) (x : stdSimplex ℝ (Fin 3)),
        (∃! p : F × Fin 3, T.side p.1 p.2 = T.side f k) ∧ (x : Fin 3 → ℝ) (k + 2) = 0 ∧
        (∀ i, (x : Fin 3 → ℝ) i ≠ 1) ∧
        T.toHomeomorph (ClosedRealization.mk T.side f x) = s} := by
  rw [T.toIdealTriangulation.topBoundary_eq_iUnion_edgeSet]
  ext s
  constructor
  · rintro ⟨s', hmem, rfl⟩
    obtain ⟨⟨e, he⟩, f, k, x, hfk, hx, hfm⟩ := Set.mem_iUnion.1 hmem
    have hfk' : T.side f k = e := hfk
    exact ⟨f, k, toSimplex x, hfk' ▸ he, hx, x.2.2, congrArg Subtype.val hfm⟩
  · rintro ⟨f, k, x, huniq, hx, hne, rfl⟩
    refine ⟨T.toIdealTriangulation.faceMap f (ofSimplex x fun ⟨i, hi⟩ => hne i hi), ?_, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨T.side f k, huniq⟩, f, k, _, rfl, hx, rfl⟩

/-- An ideal triangulation of `S = S̄ \ P` has `n = -3 χ(S) + 2 d` edges and `m = -2 χ(S) + d`
faces, where `d` is the number of components of the boundary of `S`. -/
theorem card_eq_of_boundary_components (T : PuncturedIdealTriangulation Sbar P F E) :
    (Nat.card E : ℤ) = -3 * eulerCharacteristic (Pᶜ : Set Sbar)
        + 2 * Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set Sbar))) ∧
      (Nat.card F : ℤ) = -2 * eulerCharacteristic (Pᶜ : Set Sbar)
        + Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set Sbar))) :=
  IdealTriangulationSanity.card_eq_of_boundary_components T.toIdealTriangulation

/-- The numbers of edges and of faces depend only on the surface and its punctures. -/
theorem card_eq_card {F' E' : Type*} (T : PuncturedIdealTriangulation Sbar P F E)
    (T' : PuncturedIdealTriangulation Sbar P F' E') :
    Nat.card E = Nat.card E' ∧ Nat.card F = Nat.card F' :=
  IdealTriangulationSanity.card_eq_card T.toIdealTriangulation T'.toIdealTriangulation

/-- A non-empty surface `S = S̄ \ P` with an ideal triangulation has `χ(S) < d / 2`, where `d` is
the number of components of the boundary of `S`. -/
theorem two_mul_eulerCharacteristic_lt [Nonempty Sbar]
    (T : PuncturedIdealTriangulation Sbar P F E) :
    2 * eulerCharacteristic (Pᶜ : Set Sbar) <
      Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set Sbar))) := by
  obtain ⟨s, hs⟩ := Set.nonempty_compl.2 (punctures_ne_univ T)
  have : Nonempty (Pᶜ : Set Sbar) := ⟨⟨s, hs⟩⟩
  rw [T.toIdealTriangulation.card_connectedComponents_boundary]
  exact IdealTriangulationSanity.two_mul_eulerCharacteristic_lt T.toIdealTriangulation

/-! ### Surfaces without ideal triangulation -/

/-- A surface that is not compact has no triangulation by closed triangles. -/
theorem isEmpty_of_not_compactSpace (h : ¬ CompactSpace Sbar) :
    IsEmpty (PuncturedIdealTriangulation Sbar P F E) :=
  ⟨fun T => h T.compactSpace⟩

/-- The plane is not triangulated by closed triangles, whatever the punctures. -/
theorem isEmpty_plane {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsEmpty (PuncturedIdealTriangulation (EuclideanSpace ℝ (Fin 2)) P F E) :=
  isEmpty_of_not_compactSpace
    (not_compactSpace_iff.2 (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 2))))

/-- A non-empty surface without puncture has no ideal triangulation. -/
theorem isEmpty_of_punctures_eq_empty [Nonempty Sbar] :
    IsEmpty (PuncturedIdealTriangulation Sbar (∅ : Set Sbar) F E) :=
  ⟨fun T => (punctures_nonempty T).ne_empty rfl⟩

/-- If the punctured surface is a plane, it has no ideal triangulation. -/
theorem isEmpty_of_compl_homeomorph_plane (h : (Pᶜ : Set Sbar) ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    IsEmpty (PuncturedIdealTriangulation Sbar P F E) :=
  ⟨fun T => IdealTriangulationSanity.isEmpty_idealTriangulation_plane.false
    (T.toIdealTriangulation.congr h)⟩

/-- The sphere with one puncture has no ideal triangulation: `χ(S) = 1` and `d = 0`.  The sphere
is the plane with a point at infinity, which is the puncture. -/
theorem isEmpty_sphere_one_puncture :
    IsEmpty (PuncturedIdealTriangulation (OnePoint (EuclideanSpace ℝ (Fin 2))) {OnePoint.infty}
      F E) :=
  isEmpty_of_compl_homeomorph_plane
    ((Homeomorph.setCongr OnePoint.compl_infty).trans
      OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm)

/-- If the punctured surface is an open annulus, the sphere minus two points, it has no ideal
triangulation: `χ(S) = 0` and `d = 0`. -/
theorem isEmpty_of_compl_homeomorph_annulus (h : (Pᶜ : Set Sbar) ≃ₜ Circle × ℝ) :
    IsEmpty (PuncturedIdealTriangulation Sbar P F E) :=
  ⟨fun T => IdealTriangulationSanity.isEmpty_idealTriangulation_annulus.false
    (T.toIdealTriangulation.congr h)⟩

/-- If the punctured surface is a closed half-plane, the disc minus one point of its circle, it
has no ideal triangulation: `χ(S) = 1` and `d = 1`. -/
theorem isEmpty_of_compl_homeomorph_halfPlane (h : (Pᶜ : Set Sbar) ≃ₜ EuclideanHalfSpace 2) :
    IsEmpty (PuncturedIdealTriangulation Sbar P F E) :=
  ⟨fun T => IdealTriangulationSanity.isEmpty_idealTriangulation_halfPlane.false
    (T.toIdealTriangulation.congr h)⟩

/-- If the punctured surface is a closed strip, the disc minus two points of its circle, it has
no ideal triangulation: `χ(S) = 1` and `d = 2`. -/
theorem isEmpty_of_compl_homeomorph_strip (h : (Pᶜ : Set Sbar) ≃ₜ ℝ × unitInterval) :
    IsEmpty (PuncturedIdealTriangulation Sbar P F E) :=
  ⟨fun T => IdealTriangulationSanity.isEmpty_idealTriangulation_strip.false
    (T.toIdealTriangulation.congr h)⟩

end Punctured

/-! ### Examples -/

section Examples

open PuncturedIdealTriangulation

/-- The closed triangle, punctured at its three corners, is triangulated by itself: one triangle
with three different edges, mapped by the identity. -/
theorem triangle_spec :
    (∀ k, triangle.side () k = k) ∧
      ∀ x, triangle.toHomeomorph (ClosedRealization.mk triangle.side () x) = x :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The three edges of the triangle are a side only once: with `d = 3` the counts `3 = -3 χ + 6`
and `1 = -2 χ + 3` give the Euler characteristic `1` of the triangle without its corners. -/
theorem triangle_counts :
    Nat.card {e : Fin 3 // ∃! p : Unit × Fin 3, triangle.side p.1 p.2 = e} = 3 ∧
      eulerCharacteristic ((Set.range triangleCorner)ᶜ : Set (stdSimplex ℝ (Fin 3))) = 1 := by
  have h3 : Nat.card {e : Fin 3 // ∃! p : Unit × Fin 3, triangle.side p.1 p.2 = e} = 3 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun e =>
      ⟨((), e), rfl, fun p hp => Prod.ext rfl hp⟩), Nat.card_fin]
  refine ⟨h3, ?_⟩
  have h := card_edges_eq triangle
  rw [h3, Nat.card_fin] at h
  push_cast at h
  linarith

/-- Every gluing pattern of finitely many triangles in which each edge is one or two sides gives
an ideal triangulation of its glued space, punctured at the images of the corners. -/
theorem exists_of_pattern {F E : Type*} [Finite F] (side : F → Fin 3 → E)
    (hsurj : ∀ e, ∃ f k, side f k = e)
    (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) :
    ∃ T : PuncturedIdealTriangulation (ClosedRealization side)
        (Set.range fun c : F × Fin 3 => ClosedRealization.mk side c.1 (triangleCorner c.2)) F E,
      T.side = side ∧ ∀ f x, T.toHomeomorph (ClosedRealization.mk T.side f x) =
        ClosedRealization.mk side f x :=
  ⟨PuncturedIdealTriangulation.ofSide side hsurj hle, rfl, fun _ _ => rfl⟩

/-- Two sides of one triangle may be glued to each other: when the sides `0` and `1` of a
triangle carry the same label, its corners `0` and `2` give the same vertex, so that its third
side is an edge that runs from this vertex to itself. -/
theorem foldedPattern_corner_eq :
    ClosedRealization.mk (![![0, 0, 1]] : Fin 1 → Fin 3 → Fin 2) 0 (triangleCorner 0) =
      ClosedRealization.mk (![![0, 0, 1]] : Fin 1 → Fin 3 → Fin 2) 0 (triangleCorner 2) :=
  (mk_triangleCorner_eq _ (f := 0) (f' := 0) (k := 0) (l := 1) (by decide) rfl).1

/-- Without any triangle the surface is empty. -/
theorem isEmpty_of_isEmpty_faces {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar}
    {F E : Type*} [IsEmpty F] (T : PuncturedIdealTriangulation Sbar P F E) : IsEmpty Sbar :=
  ⟨fun s => (exists_toHomeomorph_mk_eq T).1 s |>.elim fun f _ => isEmptyElim f⟩

/-- The empty surface is triangulated by no triangle at all. -/
theorem nonempty_empty :
    Nonempty (PuncturedIdealTriangulation Empty (∅ : Set Empty) Empty Empty) := by
  have hq : IsEmpty (ClosedRealization (fun (f : Empty) (_ : Fin 3) => f)) :=
    ⟨fun z => (ClosedRealization.exists_rep z).elim fun f _ => f.elim⟩
  exact ⟨{
    side := fun f _ => f
    finite_faces := inferInstance
    side_surjective := fun e => e.elim
    side_le_two := fun p => p.1.elim
    toHomeomorph := Homeomorph.empty
    range_corner := Set.eq_empty_of_isEmpty _ }⟩

/-- In the pattern of two triangles whose sides `0, 1, 2` are glued in pairs, all six corners
give the same point: the glued space has a single vertex. -/
theorem torusPattern_corner_eq (c : Fin 2 × Fin 3) :
    ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) c.1
        (triangleCorner c.2) =
      ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0
        (triangleCorner 0) := by
  have key : ∀ k : Fin 3,
      ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0
          (triangleCorner k) =
        ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 1
          (triangleCorner (k + 1)) ∧
      ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0
          (triangleCorner (k + 1)) =
        ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 1
          (triangleCorner k) := fun k =>
    mk_triangleCorner_eq _ (f := 0) (f' := 1) (k := k) (l := k)
      (fun h => absurd (congrArg Prod.fst h) (show (0 : Fin 2) ≠ 1 by decide)) rfl
  have a := (key 0).1
  have b := (key 0).2
  have c' := (key 1).1
  have d := (key 1).2
  have e := (key 2).1
  have g := (key 2).2
  simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
    at a b c' d e g
  obtain ⟨f, k⟩ := c
  fin_cases f <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact c'.trans g.symm
  · exact d.trans a.symm
  · exact b.symm.trans (c'.trans g.symm)
  · exact a.symm
  · exact g.symm

/-- The pattern of the torus with one puncture: two triangles whose sides `0, 1, 2` are glued in
pairs triangulate their glued space punctured at its single vertex, with two faces and three
edges, none of them a side only once, so that the punctured surface has Euler characteristic
`-1`. -/
theorem exists_torusPattern :
    ∃ _ : PuncturedIdealTriangulation
        (ClosedRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3))
        {ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0
          (triangleCorner 0)} (Fin 2) (Fin 3),
      eulerCharacteristic (({ClosedRealization.mk
        (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0 (triangleCorner 0)}ᶜ :
          Set (ClosedRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)))) = -1 := by
  have hle : SideLeTwo (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) := by
    unfold SideLeTwo
    decide
  have T := (PuncturedIdealTriangulation.ofSide
    (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) (by decide) hle).copy
      {ClosedRealization.mk (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) 0
        (triangleCorner 0)} (by
      ext z
      constructor
      · rintro rfl
        exact ⟨(0, 0), rfl⟩
      · rintro ⟨c, rfl⟩
        exact torusPattern_corner_eq c)
  refine ⟨T, ?_⟩
  rw [T.toIdealTriangulation.eulerCharacteristic_eq]
  simp

/-- The tetrahedral triangulation of the sphere with four punctures: the four faces of the
tetrahedron triangulate its boundary punctured at the vertices.  The triangle `f` is mapped onto
the face opposite to the vertex `f`, its corner `i` going to the vertex `tetraVertex f i`. -/
theorem tetrahedron_spec :
    tetrahedron.side = tetraSide ∧
      (∀ f x, ((tetrahedron.toHomeomorph (ClosedRealization.mk tetrahedron.side f x) :
        stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) f = 0) ∧
      ∀ f i, ((tetrahedron.toHomeomorph (ClosedRealization.mk tetrahedron.side f
        (triangleCorner i)) : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) (tetraVertex f i) = 1 := by
  refine ⟨rfl, fun f x => tetraFun_self f x, fun f i => ?_⟩
  change tetraFun f (triangleCorner i) (tetraVertex f i) = 1
  rw [tetraFun_tetraVertex, triangleCorner_apply, if_pos rfl]

/-- The tetrahedron has four vertices: there are four punctures. -/
theorem ncard_tetraVertices : tetraVertices.ncard = 4 := by
  have hmem : ∀ v : Fin 4, (⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩ : stdSimplex ℝ (Fin 4)) ∈
      tetraBoundary := fun v => ⟨v + 1, Pi.single_eq_of_ne (by revert v; decide) _⟩
  have hinj : Function.Injective fun v : Fin 4 =>
      (⟨⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩, hmem v⟩ : tetraBoundary) := by
    intro v w h
    have h1 : (Pi.single v (1 : ℝ) : Fin 4 → ℝ) v = (Pi.single w (1 : ℝ) : Fin 4 → ℝ) v :=
      congrArg (fun a : tetraBoundary => ((a : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) v) h
    rw [Pi.single_eq_same] at h1
    by_contra hvw
    rw [Pi.single_eq_of_ne hvw] at h1
    exact one_ne_zero h1
  have hrange : tetraVertices = (fun v : Fin 4 =>
      (⟨⟨Pi.single v 1, single_mem_stdSimplex ℝ v⟩, hmem v⟩ : tetraBoundary)) '' Set.univ := by
    ext y
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, Set.mem_univ _, tetraMap_ext fun w => ?_⟩
      by_cases hw : w = v
      · rw [hw, hv]
        exact Pi.single_eq_same v 1
      · rw [apply_eq_zero_of_apply_eq_one hv hw]
        exact Pi.single_eq_of_ne hw 1
    · rintro ⟨v, -, rfl⟩
      exact ⟨v, Pi.single_eq_same v 1⟩
  rw [hrange, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- Every edge of the tetrahedron is a side of two faces: no edge is a side only once. -/
theorem tetrahedron_not_existsUnique (e : Fin 6) :
    ¬ ∃! p : Fin 4 × Fin 3, tetrahedron.side p.1 p.2 = e := by
  have h : ∀ e : Fin 6, ∃ p q : Fin 4 × Fin 3, p ≠ q ∧ tetraSide p.1 p.2 = e ∧
      tetraSide q.1 q.2 = e := by
    decide
  obtain ⟨p, q, hpq, hp, hq⟩ := h e
  rintro ⟨r, -, hr⟩
  exact hpq ((hr p hp).trans (hr q hq).symm)

/-- The sphere minus four points has Euler characteristic `-2`, and its tetrahedral
triangulation has `6 = -3 χ(S)` arcs and `4 = -2 χ(S)` triangles. -/
theorem eulerCharacteristic_tetrahedron :
    eulerCharacteristic (tetraVertices.compl : Set tetraBoundary) = -2 := by
  have : IsEmpty {e : Fin 6 // ∃! p : Fin 4 × Fin 3, tetrahedron.side p.1 p.2 = e} :=
    ⟨fun e => tetrahedron_not_existsUnique e.1 e.2⟩
  have h0 : Nat.card {e : Fin 6 // ∃! p : Fin 4 × Fin 3, tetrahedron.side p.1 p.2 = e} = 0 :=
    Nat.card_of_isEmpty
  have h := card_edges_eq tetrahedron
  rw [h0, Nat.card_fin] at h
  push_cast at h
  change eulerCharacteristic (tetraVerticesᶜ : Set tetraBoundary) = -2
  linarith

end Examples

/-! ### The gluing, read on the surface -/

section Surface

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-- On a triangulated surface two sides with the same label are one arc, run in opposite
directions: the point at the distance `t` from the first end of one side and the point at the
distance `t` from the last end of the other side are the same point of the surface. -/
theorem toHomeomorph_mk_eq_of_opposite (T : PuncturedIdealTriangulation Sbar P F E) {f f' : F}
    {k l : Fin 3} (hne : (f, k) ≠ (f', l)) (hs : T.side f k = T.side f' l)
    {x y : stdSimplex ℝ (Fin 3)} (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1)) :
    T.toHomeomorph (ClosedRealization.mk T.side f x) =
      T.toHomeomorph (ClosedRealization.mk T.side f' y) :=
  congrArg T.toHomeomorph (mk_eq_mk_of_opposite T.side hne hs hx hy h)

/-- The ends of two sides with the same label are the same punctures, crosswise: the first
corner of one side and the last corner of the other go to one puncture. -/
theorem toHomeomorph_mk_triangleCorner_eq (T : PuncturedIdealTriangulation Sbar P F E)
    {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l)) (hs : T.side f k = T.side f' l) :
    T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k)) =
        T.toHomeomorph (ClosedRealization.mk T.side f' (triangleCorner (l + 1))) ∧
      T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner (k + 1))) =
        T.toHomeomorph (ClosedRealization.mk T.side f' (triangleCorner l)) :=
  ⟨congrArg T.toHomeomorph (mk_triangleCorner_eq T.side hne hs).1,
    congrArg T.toHomeomorph (mk_triangleCorner_eq T.side hne hs).2⟩

/-- A triangulation in which all sides carry different labels glues nothing: the surface is the
disjoint union of its triangles, two points of which are never the same point of the surface. -/
theorem toHomeomorph_mk_injective_of_injective (T : PuncturedIdealTriangulation Sbar P F E)
    (hside : Function.Injective fun p : F × Fin 3 => T.side p.1 p.2) {f f' : F}
    {x y : stdSimplex ℝ (Fin 3)}
    (h : T.toHomeomorph (ClosedRealization.mk T.side f x) =
      T.toHomeomorph (ClosedRealization.mk T.side f' y)) : f = f' ∧ x = y :=
  mk_injective_of_injective T.side hside (T.toHomeomorph.injective h)

end Surface

end PuncturedTriangulationSanity

end Surface

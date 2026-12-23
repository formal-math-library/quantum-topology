/-
Tests for flips of ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.ArcFlip
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Surface.IdealTriangulation.Witnesses.SquareArcs

/-!
# Tests for `Surface.IdealTriangulation.IsFlip`

* The example of the source: the square, a disc with four marked points on its boundary, has
  two ideal triangulations, one for each diagonal, and each is the flip of the other at its
  diagonal.  This flip is the diagonal exchange of the two triangles.
* What is not a flip: a triangulation is not a flip of itself; the square cut by a curved arc
  isotopic to the diagonal is not a flip of the square cut by the diagonal, although its edge
  `0` is another subset; the square cut by the other diagonal with the labels of that diagonal
  and of the bottom side exchanged is not isotopic to the cut square and is not a flip of it,
  since the bottom side is lost; the sides of the square, and the three edges of a single
  triangle, are boundary edges and have no flip.
* First properties: the new arc is a subset different from the old one; a flip of `T` stays a
  flip when its new arc is moved by an isotopy that keeps the other edges; a diagonal exchange
  is a flip exactly when the two triangulations are not isotopic, and the exchange at an edge
  whose two sides lie in one face (the folded side of a self-folded triangle) is not a flip.
-/

namespace Surface

namespace IdealTriangulationArcFlipSanity

open IdealTriangulation IdealTriangulationMovesSanity

section General

variable {F F' F'' E : Type*} {S : Type*} [TopologicalSpace S]

/-- A triangulation is not a flip of itself: the arc put in must be a different one. -/
theorem not_isFlip_self (T : IdealTriangulation S F E) (e : E) : ¬ T.IsFlip T e :=
  fun h => h.2.2 (isIsotopic_refl T)

/-- The arc put in by a flip is, as a subset of the surface, different from the arc taken
away. -/
theorem edgeSet_ne_of_isFlip {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E}
    {e : E} (h : T.IsFlip T' e) : T'.edgeSet e ≠ T.edgeSet e := by
  intro he
  refine h.2.2 ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e' => ?_⟩
  by_cases h' : e' = e
  · subst h'
    simpa using he.symm
  · simpa using (h.2.1 e' h').symm

/-- The flip is a notion up to isotopy of the new arc: a triangulation that has the edges of
`T` other than `e` and is isotopic, label by label, to a flip of `T` at `e` is a flip of `T` at
`e`. -/
theorem isFlip_of_isIsotopic {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E}
    {T'' : IdealTriangulation S F'' E} {e : E} (h : T.IsFlip T' e)
    (hi : T'.IsIsotopic T'' (Equiv.refl E)) (he : ∀ e', e' ≠ e → T''.edgeSet e' = T.edgeSet e') :
    T.IsFlip T'' e := by
  refine ⟨h.1, he, fun hc => h.2.2 ?_⟩
  obtain ⟨g, hg, hge⟩ := isIsotopic_trans hc (isIsotopic_symm hi)
  exact ⟨g, hg, hge⟩

/-- A diagonal exchange of `T` at an edge is a flip of `T` at this edge exactly when it is not
isotopic to `T`: the exchange takes place at an edge that is not a boundary edge and keeps all
the other edges. -/
theorem isFlip_iff_of_isDiagonalExchange [DecidableEq F] {T T' : IdealTriangulation S F E}
    {f₁ f₂ : F} {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    T.IsFlip T' (T.side f₁ k₁) ↔ ¬ T.IsIsotopic T' (Equiv.refl E) :=
  ⟨fun hf => hf.2.2, fun hn => ⟨not_isBoundaryEdge_of_isDiagonalExchange h, h.2.2.2.1, hn⟩⟩

/-- The folded side of a self-folded triangle: at an edge whose two sides lie in the same face,
the diagonal exchange gives back the edges of `T`, and this is not a flip. -/
theorem not_isFlip_of_isDiagonalExchange_same_face [DecidableEq F]
    {T T' : IdealTriangulation S F E} {f : F} {k₁ k₂ : Fin 3}
    (h : T.IsDiagonalExchange T' f k₁ f k₂) : ¬ T.IsFlip T' (T.side f k₁) := by
  obtain ⟨-, -, -, he⟩ := isDiagonalExchange_same_face_iff.1 h
  exact fun hf => hf.2.2
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simpa using (he e).symm⟩

end General

/-! ### The square -/

/-- The square cut by a diagonal and the square cut by the other diagonal are flips of each
other at their diagonals, and the flip is the diagonal exchange of the two faces. -/
theorem isFlip_square_squareFlip :
    square.IsFlip squareFlip 0 ∧ squareFlip.IsFlip square 0 ∧
      square.IsDiagonalExchange squareFlip 0 2 1 0 := by
  refine ⟨⟨square_not_isBoundaryEdge_zero, fun e he => squareFlip_edgeSet_of_ne he,
    not_isIsotopic_square_squareFlip.2⟩, ⟨?_, fun e he => (squareFlip_edgeSet_of_ne he).symm,
    fun h => not_isIsotopic_square_squareFlip.2 ?_⟩, isDiagonalExchange_square.1⟩
  · rintro ⟨p, -, hp⟩
    have h0 : ((0 : Fin 2), (2 : Fin 3)) = p := hp (0, 2) (by rw [squareFlip_side]; rfl)
    have h1 : ((1 : Fin 2), (0 : Fin 3)) = p := hp (1, 0) (by rw [squareFlip_side]; rfl)
    exact absurd (h0.trans h1.symm) (by decide)
  · obtain ⟨g, hg, hge⟩ := isIsotopic_symm h
    exact ⟨g, hg, hge⟩

/-- Moving the diagonal by an isotopy is not a flip.  The square cut by the arc
`v (2 - u) = u` has the four sides of the square cut by the diagonal and another edge `0`, but
it is not a flip of it: the arc is isotopic to the diagonal. -/
theorem not_isFlip_square_squareCurved :
    ¬ square.IsFlip squareCurved 0 ∧ (∀ e, e ≠ 0 → squareCurved.edgeSet e = square.edgeSet e) ∧
      squareCurved.edgeSet 0 ≠ square.edgeSet 0 :=
  ⟨fun h => h.2.2 isIsotopic_square_squareCurved.1, fun _ he => squareCurved_edgeSet_of_ne he,
    squareCurved_edgeSet_zero_ne⟩

/-- Changing two edges is not a flip.  The square cut by the other diagonal, with the labels of
that diagonal and of the bottom side exchanged, is not isotopic to the square cut by the first
diagonal, and it is not a flip of it at the diagonal: its edge `1` is not the bottom side. -/
theorem not_isFlip_square_relabel :
    ¬ square.IsFlip (squareFlip.relabel (Equiv.swap 0 1)) 0 ∧
      ¬ square.IsIsotopic (squareFlip.relabel (Equiv.swap 0 1)) (Equiv.refl _) := by
  have hrel : ∀ e, (squareFlip.relabel (Equiv.swap 0 1)).edgeSet (Equiv.swap 0 1 e) =
      squareFlip.edgeSet e := fun e => relabel_edgeSet squareFlip (Equiv.swap 0 1) e
  have h1 : (squareFlip.relabel (Equiv.swap 0 1)).edgeSet 1 = squareFlip.edgeSet 0 := hrel 0
  have h3 : (squareFlip.relabel (Equiv.swap 0 1)).edgeSet 3 = square.edgeSet 3 :=
    (hrel 3).trans (squareFlip_edgeSet_of_ne (by decide))
  have h4 : (squareFlip.relabel (Equiv.swap 0 1)).edgeSet 4 = square.edgeSet 4 :=
    (hrel 4).trans (squareFlip_edgeSet_of_ne (by decide))
  have hiso : ¬ square.IsIsotopic (squareFlip.relabel (Equiv.swap 0 1)) (Equiv.refl _) := by
    rintro ⟨g, -, hg⟩
    refine not_exists_homeomorph_square_bottom_diagonal ⟨g, ?_, ?_, ?_⟩
    · rw [hg 1, Equiv.refl_apply, h1]
    · rw [hg 4, Equiv.refl_apply, h4]
    · rw [hg 3, Equiv.refl_apply, h3]
  refine ⟨fun h => hiso ⟨Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun e => ?_⟩, hiso⟩
  -- a flip at `0` would keep the bottom side, which the other diagonal is not
  have hb := h.2.1 1 (by decide)
  rw [h1] at hb
  exfalso
  have hI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have hc : ((⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩) : unitInterval × unitInterval) ∈ squareCornersᶜ := by
    rintro ⟨h1 | h1, -⟩
    · change (1 / 2 : ℝ) = 0 at h1
      norm_num at h1
    · change (1 / 2 : ℝ) = 1 at h1
      norm_num at h1
  have hm : (⟨(⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩), hc⟩ :
      (squareCornersᶜ : Set (unitInterval × unitInterval))) ∈ squareFlip.edgeSet 0 := by
    rw [squareFlip_edgeSet]
    change (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  rw [hb, square_edgeSet] at hm
  have hm' : (1 / 2 : ℝ) = 0 := hm
  norm_num at hm'

/-- A triangulation that is not isotopic to `T` need not be a flip of `T` at an arc of `T`:
the other edges must stay. -/
theorem exists_not_isIsotopic_and_not_isFlip :
    ∃ (S : Type) (_ : TopologicalSpace S) (F F' E : Type) (T : IdealTriangulation S F E)
      (T' : IdealTriangulation S F' E) (e : E),
      ¬ T.IsBoundaryEdge e ∧ ¬ T.IsIsotopic T' (Equiv.refl E) ∧ ¬ T.IsFlip T' e :=
  ⟨_, inferInstance, _, _, _, square, squareFlip.relabel (Equiv.swap 0 1), 0,
    square_not_isBoundaryEdge_zero, not_isFlip_square_relabel.2, not_isFlip_square_relabel.1⟩

/-- A triangulation with the edges of `T` other than an arc `e`, and with another subset of the
surface for its edge `e`, need not be a flip of `T`: the new arc must differ from the old one up
to isotopy. -/
theorem exists_edgeSet_ne_and_not_isFlip :
    ∃ (S : Type) (_ : TopologicalSpace S) (F F' E : Type) (T : IdealTriangulation S F E)
      (T' : IdealTriangulation S F' E) (e : E),
      ¬ T.IsBoundaryEdge e ∧ (∀ e', e' ≠ e → T'.edgeSet e' = T.edgeSet e') ∧
        T'.edgeSet e ≠ T.edgeSet e ∧ ¬ T.IsFlip T' e :=
  ⟨_, inferInstance, _, _, _, square, squareCurved, 0, square_not_isBoundaryEdge_zero,
    not_isFlip_square_squareCurved.2.1, not_isFlip_square_squareCurved.2.2,
    not_isFlip_square_squareCurved.1⟩

/-- The sides of the square are boundary edges: no triangulation is a flip of the cut square at
one of them. -/
theorem not_isFlip_square_of_ne {F' : Type*}
    (T' : IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval)) F' (Fin 5))
    {e : Fin 5} (he : e ≠ 0) : ¬ square.IsFlip T' e := by
  intro h
  refine h.1 ?_
  have hs : ∀ p : Fin 2 × Fin 3, square.side p.1 p.2 = squareSide p.1 p.2 := fun _ => rfl
  fin_cases e
  · exact absurd rfl he
  · exact ⟨(0, 0), rfl, by rintro ⟨f, k⟩ hp; rw [hs] at hp; revert hp; revert f k; decide⟩
  · exact ⟨(0, 1), rfl, by rintro ⟨f, k⟩ hp; rw [hs] at hp; revert hp; revert f k; decide⟩
  · exact ⟨(1, 1), rfl, by rintro ⟨f, k⟩ hp; rw [hs] at hp; revert hp; revert f k; decide⟩
  · exact ⟨(1, 2), rfl, by rintro ⟨f, k⟩ hp; rw [hs] at hp; revert hp; revert f k; decide⟩

/-- The single triangle has no flip: its three edges are boundary edges. -/
theorem not_isFlip_triangle {F' : Type*} (T' : IdealTriangulation idealTriangle F' (Fin 3))
    (e : Fin 3) :
    ¬ triangle.IsFlip T' e := by
  intro h
  refine h.1 ⟨((), e), triangle_side e, ?_⟩
  rintro ⟨⟨⟩, k⟩ hk
  rw [triangle_side] at hk
  exact Prod.ext rfl hk

end IdealTriangulationArcFlipSanity

end Surface

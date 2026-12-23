/-
Tests for the vertical projection of polygonal links.
-/
import Canon.Published3.Knot.PolygonProjection
import Canon.Lemmas.Links3.IrregularPolygons
import Canon.Lemmas.Links3.PolygonProjection
import Canon.Skein.Surface.SimpleDiagram

/-!
# Tests for `Published3.PolygonLink`

* A polygonal link that has a link diagram in the sense of `Diagram.PD.IsDiagramOfPolygons` has a
  regular projection; so the trefoil with six edges and the Hopf link made of two triangles do.
* The projection is regular exactly if no edge is vertical, the shadows of two different edges are
  in general position, and no three edges cross over one point.
* Polygons without a regular projection: one with a vertex over another edge, one with a vertical
  edge, and one with three edges that cross over one point.
* The twisted quadrilateral: which edge passes over, and the sign of its crossing.
-/

namespace Published3.PolygonLink

open Diagram Diagram.PolygonWitness Diagram.PolygonExamples

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-! ### Regular projections -/

/-- **A polygonal link with a link diagram has a regular projection.** -/
theorem isRegular_of_isDiagramOfPolygons {D : PD} (h : D.IsDiagramOfPolygons v) : IsRegular v := by
  obtain ⟨-, a, b, -, hab, hc, hsh, -, -⟩ := h
  have key : ∀ x, ∀ p ∈ placesOver v x, ∀ q ∈ placesOver v x, p ≠ q →
      ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c) := fun x p hp q hq hne =>
    hsh p ⟨trivial, hp.1⟩ q ⟨trivial, hq.1⟩ hne (hp.2.trans hq.2.symm)
  have hne : ∀ c c', a c ≠ b c' := fun c c' h => Sum.inl_ne_inr (hab (a₁ := .inl c) (a₂ := .inr c') h)
  have ha : ∀ c c', a c = a c' → c = c' := fun c c' h =>
    Sum.inl_injective (hab (a₁ := .inl c) (a₂ := .inl c') h)
  have hb : ∀ c c', b c = b c' → c = c' := fun c c' h =>
    Sum.inr_injective (hab (a₁ := .inr c) (a₂ := .inr c') h)
  constructor
  · refine Set.Finite.subset (Set.finite_range fun c => polygonShadow (polygonPoint v (a c))) ?_
    rintro x ⟨p, hp, q, hq, hpq⟩
    obtain ⟨c, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := key x p hp q hq hpq
    · exact ⟨c, (congrArg (fun r => polygonShadow (polygonPoint v r)) h1).symm.trans hp.2⟩
    · exact ⟨c, (congrArg (fun r => polygonShadow (polygonPoint v r)) h1).symm.trans hq.2⟩
  · rintro x ⟨p, hp, q, hq, hpq⟩
    obtain ⟨c, hpc⟩ := key x p hp q hq hpq
    have hx : a c ∈ placesOver v x ∧ b c ∈ placesOver v x := by
      rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp, hq⟩
      · exact ⟨hq, hp⟩
    refine ⟨a c, b c, ?_, (hc c).1.1.ne', (hc c).2.1.1.ne', (hc c).2.2.2.1⟩
    ext r
    constructor
    · intro hr
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.1 hcon
      obtain ⟨c', ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := key x r hr (a c) hx.1 h1
      · exact hne c c' h4
      · rw [ha c c' h4] at h2
        exact h2 h3
    · rintro (rfl | rfl)
      · exact hx.1
      · exact hx.2

/-- The projection of polygons is regular exactly if no edge is vertical, the shadows of two
different edges are in general position, and no three edges cross over one point. -/
theorem isRegular_iff_edges :
    IsRegular v ↔
      (∀ e : Σ j : Fin k, Fin (m j + 1), polygonShadow (v e.1 e.2) ≠ polygonShadow (v e.1 (e.2 + 1))) ∧
      (∀ e f : Σ j : Fin k, Fin (m j + 1), e ≠ f → InGeneralPosition v e f) ∧
      ∀ e f g : Σ j : Fin k, Fin (m j + 1), e ≠ f → e ≠ g → f ≠ g →
        ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t)) →
            polygonShadow (polygonPoint v (e, s)) ≠ polygonShadow (polygonPoint v (g, u)) :=
  isRegular_iff

/-- The trefoil with six edges has a regular projection. -/
theorem isRegular_trefoilHexagon : IsRegular (single trefoilHexagon) :=
  isRegular_of_isDiagramOfPolygons trefoilHexagon_isDiagramOfPolygons

/-- The Hopf link made of two triangles has a regular projection. -/
theorem isRegular_hopfPair : IsRegular hopfPair :=
  isRegular_of_isDiagramOfPolygons hopfPair_isDiagramOfPolygons

/-- A pentagon with a vertex over the middle of another edge has no regular projection. -/
theorem not_isRegular_vertexOver : ¬ IsRegular (single vertexOver) := fun h =>
  (h.crossing (x := (1, 0)) (p := (⟨0, (3 : Fin 5)⟩, 0)) (q := (⟨0, (0 : Fin 5)⟩, 1 / 2))
    ⟨by norm_num, Prod.ext (vertexOver_passages 0).1 (vertexOver_passages 1).1⟩
    ⟨by norm_num, Prod.ext (vertexOver_passages 0).2 (vertexOver_passages 1).2⟩ (by simp)).1 rfl

/-- A quadrilateral with a vertical edge has no regular projection. -/
theorem not_isRegular_verticalEdge : ¬ IsRegular (single verticalEdge) := fun h =>
  h.not_vertical ⟨0, (0 : Fin 4)⟩ (by simp [polygonShadow, verticalEdge])

/-- The projection of a hexagon with three edges that cross over one point is not regular. -/
theorem not_isRegular_tripleHexagon : ¬ IsRegular (single tripleHexagon) := by
  intro h
  have hi : ∀ i : Fin 6, i = 0 ∨ i = 2 ∨ i = 4 →
      ((⟨0, i⟩, 1 / 2) : (Σ _ : Fin 1, Fin (5 + 1)) × ℝ) ∈ placesOver (single tripleHexagon) (0, 0) :=
    fun i h => ⟨by norm_num, tripleHexagon_shadow h⟩
  rcases (h.crossing (hi 0 (by simp)) (hi 2 (by simp)) (by simp)).2.2.2 _ (hi 4 (by simp)) with h5 | h5
  · simp at h5
  · simp at h5

/-! ### Pairs of edges -/

/-- Being in general position is symmetric in the two edges. -/
theorem InGeneralPosition.symm {e f : Σ j : Fin k, Fin (m j + 1)} (h : InGeneralPosition v e f) :
    InGeneralPosition v f e := by
  intro s hs t ht hst
  rcases h t ht s hs hst.symm with ⟨h1, h2, h3⟩ | h1 | h1
  · refine Or.inl ⟨h2, h1, ?_⟩
    rw [polygonTurn_swap]
    exact neg_ne_zero.2 h3
  · exact Or.inr (Or.inr ⟨h1.2.1, h1.1, h1.2.2⟩)
  · exact Or.inr (Or.inl ⟨h1.2.1, h1.1, h1.2.2⟩)

/-- Two sides of the triangle are in general position: they have only a vertex in common. -/
theorem inGeneralPosition_triangle :
    InGeneralPosition (single triangle) ⟨0, (0 : Fin 3)⟩ ⟨0, (1 : Fin 3)⟩ := by
  intro s hs t ht h
  have h1 : s = 1 - t := by
    simpa [polygonShadow, polygonPoint_apply, triangle] using congrArg Prod.fst h
  have h2 : t = 0 := by
    simpa [polygonShadow, polygonPoint_apply, triangle] using (congrArg Prod.snd h).symm
  exact Or.inr (Or.inl ⟨by rw [h1, h2, sub_zero], h2, rfl⟩)

/-- The crossing edges of the twisted quadrilateral are in general position. -/
theorem inGeneralPosition_skewQuad :
    InGeneralPosition (single skewQuad) ⟨0, (0 : Fin 4)⟩ ⟨0, (2 : Fin 4)⟩ :=
  (isRegular_of_isDiagramOfPolygons skewQuad_isDiagramOfPolygons).inGeneralPosition (by simp)

/-- An edge that ends over the middle of another edge is not in general position to it. -/
theorem not_inGeneralPosition_vertexOver :
    ¬ InGeneralPosition (single vertexOver) ⟨0, (0 : Fin 5)⟩ ⟨0, (3 : Fin 5)⟩ := by
  intro h
  rcases h (1 / 2) (by norm_num) 0 (by norm_num)
    (Prod.ext ((vertexOver_passages 0).2.trans (vertexOver_passages 0).1.symm)
      ((vertexOver_passages 1).2.trans (vertexOver_passages 1).1.symm)) with h1 | h1 | h1
  · exact lt_irrefl _ h1.2.1.1
  · exact absurd h1.1 (by norm_num)
  · exact absurd h1.1 (by norm_num)

/-! ### Over and under -/

/-- No edge passes over itself, not even a vertical one. -/
theorem not_passesOver_self (e : Σ j : Fin k, Fin (m j + 1)) : ¬ PassesOver v e e := fun h =>
  h.1 (polygonTurn_self e)

/-- Of two edges at most one passes over the other. -/
theorem PassesOver.not_passesOver {e f : Σ j : Fin k, Fin (m j + 1)} (h : PassesOver v e f) :
    ¬ PassesOver v f e := by
  rintro ⟨-, t', -, s', -, h1, h2⟩
  obtain ⟨h3, s, -, t, -, h4, h5⟩ := h
  obtain ⟨rfl, rfl⟩ := eq_of_shadow_eq h3 h4 h1.symm
  exact lt_asymm h2 h5

/-- In the twisted quadrilateral the edge `2` passes over the edge `0`. -/
theorem passesOver_skewQuad :
    PassesOver (single skewQuad) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩ := by
  refine ⟨by rw [skewQuad_turn]; norm_num, 1 / 2, by norm_num, 1 / 2, by norm_num, ?_, ?_⟩
  · exact Prod.ext ((skewQuad_over 0).trans (skewQuad_under 0).symm)
      ((skewQuad_over 1).trans (skewQuad_under 1).symm)
  · rw [skewQuad_height_over, skewQuad_height_under]
    exact zero_lt_one

/-- Two edges in a row do not pass over each other: in the triangle no edge passes over another. -/
theorem not_passesOver_triangle (i i' : Fin 3) :
    ¬ PassesOver (single triangle) ⟨0, i⟩ ⟨0, i'⟩ := by
  rintro ⟨h, s, hs, t, ht, h1, -⟩
  obtain ⟨rfl, -⟩ := triangle_shadow i i' s t ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
    (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  exact h (polygonTurn_self _)

/-! ### The sign of a crossing -/

/-- The twisted quadrilateral, the unknot with one negative crossing: the sign of the crossing is
`-1`, read with the edge that passes over in the first place; in the other order there is no
crossing. -/
theorem crossingSign_skewQuad :
    crossingSign (single skewQuad) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩ = -1 ∧
      crossingSign (single skewQuad) ⟨0, (0 : Fin 4)⟩ ⟨0, (2 : Fin 4)⟩ = 0 := by
  constructor
  · rw [crossingSign, if_pos passesOver_skewQuad, skewQuad_turn, sign_neg (by norm_num)]
    rfl
  · rw [crossingSign, if_neg passesOver_skewQuad.not_passesOver]

/-- The mirror image of the twisted quadrilateral, the unknot with one positive crossing: now the
edge `0` passes over the edge `2`, and the sign is `1`. -/
theorem crossingSign_mirrorQuad :
    crossingSign (single mirrorQuad) ⟨0, (0 : Fin 4)⟩ ⟨0, (2 : Fin 4)⟩ = 1 := by
  have h1 : polygonTurn (single mirrorQuad) ⟨0, (0 : Fin 4)⟩ ⟨0, (2 : Fin 4)⟩ = 8 := by
    rw [polygonTurn_swap, mirrorQuad_turn, neg_neg]
  have h2 : PassesOver (single mirrorQuad) ⟨0, (0 : Fin 4)⟩ ⟨0, (2 : Fin 4)⟩ := by
    refine ⟨by rw [h1]; norm_num, 1 / 2, by norm_num, 1 / 2, by norm_num, ?_, ?_⟩
    · exact Prod.ext ((mirrorQuad_over 0).trans (mirrorQuad_under 0).symm)
        ((mirrorQuad_over 1).trans (mirrorQuad_under 1).symm)
    · rw [mirrorQuad_height_over, mirrorQuad_height_under]
      norm_num
  rw [crossingSign, if_pos h2, h1, sign_pos (by norm_num)]
  rfl

/-- Reflecting the polygons in the plane of the drawing exchanges over and under at every crossing
and changes its sign. -/
theorem crossingSign_of_mirror {w : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ j i, w j i 0 = v j i 0 ∧ w j i 1 = v j i 1 ∧ w j i 2 = -v j i 2)
    (e f : Σ j : Fin k, Fin (m j + 1)) : crossingSign w f e = -crossingSign v e f := by
  have ht : polygonTurn w f e = -polygonTurn v e f := by
    rw [← polygonTurn_swap]
    simp only [polygonTurn, (h _ _).1, (h _ _).2.1]
  have hz : ∀ e : Σ j : Fin k, Fin (m j + 1), ∀ s,
      polygonPoint w (e, s) 2 = -polygonPoint v (e, s) 2 := by
    intro e s
    rw [polygonPoint_apply, polygonPoint_apply, (h _ _).2.2, (h _ _).2.2]
    ring
  have hp : PassesOver w f e ↔ PassesOver v e f := by
    rw [PassesOver, PassesOver, ht, neg_ne_zero]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨t, h1, s, h2, h3, h4⟩
      rw [shadow_eq_iff] at h3
      simp only [(h _ _).1, (h _ _).2.1] at h3
      rw [hz, hz, neg_lt_neg_iff] at h4
      exact ⟨s, h2, t, h1, (shadow_eq_iff.2 h3).symm, h4⟩
    · rintro ⟨s, h2, t, h1, h3, h4⟩
      refine ⟨t, h1, s, h2, ?_, ?_⟩
      · rw [shadow_eq_iff]
        simp only [(h _ _).1, (h _ _).2.1]
        exact shadow_eq_iff.1 h3.symm
      · rw [hz, hz, neg_lt_neg_iff]
        exact h4
  unfold crossingSign
  by_cases hv : PassesOver v e f
  · rw [if_pos hv, if_pos (hp.2 hv), ht, Left.sign_neg]
    simp
  · rw [if_neg hv, if_neg fun h => hv (hp.1 h), neg_zero]

/-- The sign of a crossing is that of a crossing of curves in the plane with the directions of the
edges as tangent vectors. -/
theorem crossingSign_eq {e f : Σ j : Fin k, Fin (m j + 1)} (h : PassesOver v e f) :
    crossingSign v e f = FiniteTypeSurface.crossingSign
      ⟨v e.1 (e.2 + 1) 0 - v e.1 e.2 0, v e.1 (e.2 + 1) 1 - v e.1 e.2 1⟩
      ⟨v f.1 (f.2 + 1) 0 - v f.1 f.2 0, v f.1 (f.2 + 1) 1 - v f.1 f.2 1⟩ := by
  rw [crossingSign, if_pos h]
  rfl

end Published3.PolygonLink

import Canon.Published2.SideLabelling.Flippable
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# Tests of flippable edges

* The flippable edges of an ideal triangulation are those at which it has a diagonal exchange in a
  quadrilateral.
* An edge on the boundary is not flippable; an interior edge is flippable or it is the folded edge
  of a self-folded triangle.
* The diagonal exchange keeps the edge flippable.
* Values: the square, the once-punctured torus, and a triangulation with two self-folded triangles.
-/

namespace Published2.SideLabelling.FlippableSanity

open Surface

variable {F E : Type*}

/-- The flippable edges of an ideal triangulation are those at which it can be flipped: there is an
ideal triangulation of the same surface in which the edge is exchanged for the other diagonal of the
quadrilateral formed by two different faces. -/
theorem isFlippable_iff_exists_isDiagonalExchange [DecidableEq F] {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) (e : E) :
    IsFlippable T.side e ↔ ∃ (T' : IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3),
      f₁ ≠ f₂ ∧ T.side f₁ k₁ = e ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ := by
  constructor
  · rintro ⟨f₁, f₂, hf, ⟨k₁, h₁⟩, k₂, h₂⟩
    have hd : T.side f₁ k₁ = T.side f₂ k₂ := h₁.trans h₂.symm
    exact ⟨T.diagonalExchange hf hd, f₁, f₂, k₁, k₂, hf, h₁,
      T.isDiagonalExchange_diagonalExchange hf hd⟩
  · rintro ⟨T', f₁, f₂, k₁, k₂, hf, h₁, h⟩
    exact ⟨f₁, f₂, hf, ⟨k₁, h₁⟩, k₂, h.2.1 ▸ h₁⟩

/-- An edge on the boundary of the surface is not flippable. -/
theorem not_isFlippable_of_isBoundaryEdge {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {e : E} (h : T.IsBoundaryEdge e) : ¬ IsFlippable T.side e := by
  rintro ⟨f, f', hf, ⟨k, hk⟩, k', hk'⟩
  exact hf (congrArg Prod.fst (h.unique (y₁ := (f, k)) (y₂ := (f', k')) hk hk'))

/-- An interior edge of an ideal triangulation is not flippable exactly when it is folded: it is two
different sides of one face. -/
theorem not_isFlippable_iff_of_isInteriorEdge {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {e : E} (h : T.IsInteriorEdge e) :
    ¬ IsFlippable T.side e ↔ ∃ (f : F) (k l : Fin 3), k ≠ l ∧ T.side f k = e ∧ T.side f l = e := by
  obtain ⟨f, k, hk⟩ := T.side_surjective e
  constructor
  · intro hn
    obtain ⟨⟨f', l⟩, hl, hne⟩ : ∃ p : F × Fin 3, T.side p.1 p.2 = e ∧ p ≠ (f, k) := by
      by_contra hc
      push Not at hc
      exact h ⟨(f, k), hk, fun p hp => hc p hp⟩
    have hf : f' = f := by
      by_contra hf
      exact hn ⟨f', f, hf, ⟨l, hl⟩, k, hk⟩
    subst hf
    exact ⟨f', l, k, fun hlk => hne (by rw [hlk]), hl, hk⟩
  · rintro ⟨f₀, k₀, l₀, hkl, hk₀, hl₀⟩ ⟨f₁, f₂, hf, ⟨k₁, h₁⟩, k₂, h₂⟩
    have h3 := fun p q r : F × Fin 3 => T.side_le_two p q r
    by_cases hf₁ : f₁ = f₀
    · subst hf₁
      rcases h3 (f₁, k₀) (f₁, l₀) (f₂, k₂) (hk₀.trans hl₀.symm) (hl₀.trans h₂.symm) with h | h | h
      · exact hkl (congrArg Prod.snd h)
      · exact hf (congrArg Prod.fst h)
      · exact hf (congrArg Prod.fst h)
    · rcases h3 (f₀, k₀) (f₀, l₀) (f₁, k₁) (hk₀.trans hl₀.symm) (hl₀.trans h₁.symm) with h | h | h
      · exact hkl (congrArg Prod.snd h)
      · exact hf₁ (congrArg Prod.fst h).symm
      · exact hf₁ (congrArg Prod.fst h).symm

/-- After the diagonal exchange the new edge is flippable again: the flip can be undone. -/
theorem isFlippable_flipSide [DecidableEq F] (side : F → Fin 3 → E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) :
    IsFlippable (flipSide side f₁ k₁ f₂ k₂) (side f₁ k₁) := by
  refine ⟨f₁, f₂, hf, ⟨k₁, flipSide_fst side f₁ k₁ f₂ k₂ hf⟩, k₂, ?_⟩
  rw [flipSide_snd side f₁ k₁ f₂ k₂ hf, hd]

/-! ### Values -/

/-- A quadrilateral with the diagonal `0` and the sides `1, 2, 3, 4`. -/
def square : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

/-- The diagonal is the only flippable edge of a triangulated quadrilateral. -/
theorem isFlippable_square_iff (e : Fin 5) : IsFlippable square e ↔ e = 0 := by
  simp only [IsFlippable, Set.mem_range]
  revert e
  decide

/-- The once-punctured torus: two triangles with the same three sides. -/
def torus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- All edges of a triangulation of the once-punctured torus are flippable. -/
theorem isFlippable_torus (e : Fin 3) : IsFlippable torus e := by
  simp only [IsFlippable, Set.mem_range]
  revert e
  decide

/-- Two self-folded triangles, folded along the edges `0` and `2`, glued to two sides of the
triangle with the sides `1, 3, 4`: a monogon with two punctures, whose boundary is the edge `4`. -/
def folded : Fin 3 → Fin 3 → Fin 5 := ![![0, 0, 1], ![2, 2, 3], ![1, 3, 4]]

/-- The loops `1` and `3` around the folded edges are flippable; the folded edges `0` and `2` and
the edge `4` on the boundary are not. -/
theorem isFlippable_folded_iff (e : Fin 5) : IsFlippable folded e ↔ e = 1 ∨ e = 3 := by
  simp only [IsFlippable, Set.mem_range]
  revert e
  decide

end Published2.SideLabelling.FlippableSanity

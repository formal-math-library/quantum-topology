/-
Tests for flips of ideal triangulations.
-/
import Canon.Published3.Surface.Flip
import Canon.Surface.IdealTriangulation.Moves.Sanity

/-!
# Tests for flips of ideal triangulations

* The square cut by one diagonal and the square cut by the other diagonal are flips of each other.
* An edge can be flipped exactly when two different faces meet at it.  A flip moves exactly one
  edge, so that no triangulation is a flip of itself, and a flip back leads to the first
  triangulation up to isotopy.
* A triangle folded around a puncture has no flip, and the mirror image of a triangulation of the
  once-punctured torus is none of its flips.
* A flip can produce a self-folded triangle.
-/

namespace Published3.FlipSanity

open Surface Surface.IdealTriangulation Surface.IdealTriangulationMovesSanity

variable {S F E : Type*} [TopologicalSpace S] [DecidableEq F]

/-- The square cut by the diagonal `x = y` has the square cut by the diagonal `x + y = 1` as a flip.
-/
theorem isFlip_square : IsFlip square squareFlip ∧
    square.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      ((p : unitInterval × unitInterval).1 : ℝ) = ((p : unitInterval × unitInterval).2 : ℝ)} ∧
    squareFlip.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      ((p : unitInterval × unitInterval).1 : ℝ) + ((p : unitInterval × unitInterval).2 : ℝ) = 1} :=
  ⟨⟨0, 2, 1, 0, zero_ne_one, isDiagonalExchange_square.1⟩, isDiagonalExchange_square.2.2⟩

/-- A flip moves exactly one edge. -/
theorem existsUnique_edgeSet_ne {T T' : IdealTriangulation S F E} (h : IsFlip T T') :
    ∃! e, T'.edgeSet e ≠ T.edgeSet e := by
  obtain ⟨f₁, k₁, f₂, k₂, hf, h⟩ := h
  refine ⟨T.side f₁ k₁, edgeSet_ne_of_isDiagonalExchange h hf, fun e he => ?_⟩
  by_contra hne
  exact he (h.2.2.2.1 e hne)

/-- No ideal triangulation is a flip of itself. -/
theorem not_isFlip_self (T : IdealTriangulation S F E) : ¬ IsFlip T T := fun h => by
  obtain ⟨e, he, -⟩ := existsUnique_edgeSet_ne h
  exact he rfl

/-- An edge can be flipped exactly when two different faces meet at it. -/
theorem exists_isFlip_iff (T : IdealTriangulation S F E) (e : E) :
    (∃ T', IsFlip T T' ∧ T'.edgeSet e ≠ T.edgeSet e) ↔
      ∃ f₁ f₂, f₁ ≠ f₂ ∧ e ∈ Set.range (T.side f₁) ∧ e ∈ Set.range (T.side f₂) := by
  constructor
  · rintro ⟨T', ⟨f₁, k₁, f₂, k₂, hf, h⟩, he⟩
    have h1 : e = T.side f₁ k₁ := by
      by_contra hne
      exact he (h.2.2.2.1 e hne)
    exact ⟨f₁, f₂, hf, ⟨k₁, h1.symm⟩, ⟨k₂, h.2.1.symm.trans h1.symm⟩⟩
  · rintro ⟨f₁, f₂, hf, ⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
    obtain ⟨T', -, h, -⟩ := exists_isDiagonalExchange T hf (h1.trans h2.symm)
    exact ⟨T', ⟨f₁, k₁, f₂, k₂, hf, h⟩, h1 ▸ edgeSet_ne_of_isDiagonalExchange h hf⟩

/-- A flip can be undone: it has a flip that is isotopic to the first triangulation. -/
theorem exists_isFlip_isIsotopic {T T' : IdealTriangulation S F E} (h : IsFlip T T') :
    ∃ T'', IsFlip T' T'' ∧ T.IsIsotopic T'' (Equiv.refl E) := by
  obtain ⟨f₁, k₁, f₂, k₂, hf, h⟩ := h
  have hs := side_of_isDiagonalExchange h hf
  obtain ⟨T'', -, h', -⟩ := exists_isDiagonalExchange T' hf (hs.1.trans hs.2.2.2.1.symm)
  exact ⟨T'', ⟨f₁, k₁, f₂, k₂, hf, h'⟩, isIsotopic_of_isDiagonalExchange_twice h h'⟩

/-- A triangle folded around a puncture, two of whose sides are glued to each other, has no flip. -/
theorem not_isFlip_folded
    (T T' : IdealTriangulation (IdealRealization fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2))
      Unit (Fin 2)) : ¬ IsFlip T T' := by
  rintro ⟨f₁, k₁, f₂, k₂, hf, -⟩
  exact hf rfl

/-- The new edge of a flip is the other diagonal.  The once-punctured torus is glued from two
triangles with the same side labels.  Its mirror image has the side labels of a flip and the same
three edges, but it is no flip. -/
theorem exists_not_isFlip_torus :
    ∃ T T' : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      (T.side = fun _ k => k) ∧ T'.side = flipSide T.side 0 0 1 0 ∧
        (∀ e, T'.edgeSet e = T.edgeSet e) ∧ ¬ IsFlip T T' := by
  let T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
    ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)
  refine ⟨T, T.mirrored, rfl, ?_, T.mirrored_edgeSet, fun h => ?_⟩
  · funext f k
    change -k = flipSide (fun (_ : Fin 2) (k : Fin 3) => k) 0 0 1 0 f k
    revert f k
    decide
  · obtain ⟨e, he, -⟩ := existsUnique_edgeSet_ne h
    exact he (T.mirrored_edgeSet e)

/-- A flip can produce a self-folded triangle.  The disc with one puncture and two marked points on
its boundary is cut by two arcs that join the marked points to the puncture; after a flip at one of
them both sides of the other arc belong to one face. -/
theorem exists_isFlip_selfFolded :
    ∃ (S : Type) (_ : TopologicalSpace S) (T T' : IdealTriangulation S (Fin 2) (Fin 4)),
      T.side = ![![0, 2, 3], ![1, 3, 2]] ∧ IsFlip T T' ∧ T'.side = ![![1, 2, 0], ![3, 3, 2]] := by
  let T : IdealTriangulation (IdealRealization (![![0, 2, 3], ![1, 3, 2]] : Fin 2 → Fin 3 → Fin 4))
      (Fin 2) (Fin 4) := ofSide _ (by decide) (by unfold SideLeTwo; decide)
  obtain ⟨T', -, h, -⟩ := exists_isDiagonalExchange T (f₁ := 0) (f₂ := 1) (k₁ := 1) (k₂ := 2)
    zero_ne_one rfl
  refine ⟨_, inferInstance, T, T', rfl, ⟨0, 1, 1, 2, zero_ne_one, h⟩, ?_⟩
  rw [h.2.2.1]
  change flipSide (![![0, 2, 3], ![1, 3, 2]] : Fin 2 → Fin 3 → Fin 4) 0 1 1 2 = _
  funext f k
  revert f k
  decide

end Published3.FlipSanity

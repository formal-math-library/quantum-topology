import Canon.Skein.Teichmuller.Bonahon.Triangulation

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace TriangulationWideningRealization

variable {X : Type*} [TopologicalSpace X]

/-- One face whose sides `0, 1, 2` carry the edges `0, 0, 1`: the edge `0` is carried by two sides
of the one face, the edge `1` by one side only. -/
abbrev foldedTriangle : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Unit
  side _ := ![0, 0, 1]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The gluing relation of the closed faces of `Δ`. -/
def closedRel (Δ : CombinatorialTriangulation) (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2 = triangleEdge i t ∧
    y.1 = g ∧ y.2 = triangleEdge j (σ t)

/-- The closed faces of `Δ` glued: a realization of every `Δ`. -/
def closedRealization (Δ : CombinatorialTriangulation) : Δ.Realization (Quot (closedRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The folded triangle realised: its one closed face with side `0` glued to side `1`. -/
def foldedRealization : foldedTriangle.Realization (Quot (closedRel foldedTriangle)) :=
  closedRealization foldedTriangle

/-- The realization of the folded triangle glues two sides of its one face to each other: the
point `e₁(t)` of side `0` is the point `e₂(1 - t)` of side `1`.
Catalogue: qt-def-triangulation. -/
theorem foldedRealization_glue (t : I) :
    foldedRealization.toFun ⟨(), triangleEdge 0 t⟩ =
      foldedRealization.toFun ⟨(), triangleEdge 1 (σ t)⟩ :=
  (foldedRealization.apply_eq_iff _ _).2
    (.rel _ _ ⟨(), (), 0, 1, t, by decide, rfl, rfl, rfl, rfl, rfl⟩)

/-- The two assumptions that `Realization` drops both fail at the folded triangle: its edge `1` is
carried by one side only (a boundary edge: the surface is not closed), and the sides `0` and `1` of
its face carry one edge (the sides of the face are not three distinct edges).
Catalogue: qt-def-triangulation. -/
theorem foldedTriangle_not_closed :
    ¬foldedTriangle.IsInteriorEdge 1 ∧ ¬Function.Injective (foldedTriangle.side ()) := by
  refine ⟨?_, fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)⟩
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  decide

/-- The source's triangulation excludes the folded triangle: it is the combinatorics of no
`ClosedSurfaceTriangulation`.
Catalogue: qt-def-triangulation. -/
theorem not_exists_comb_eq_foldedTriangle :
    ¬∃ L : ClosedSurfaceTriangulation X, L.comb = foldedTriangle := by
  rintro ⟨L, hL⟩
  have h := L.side_injective
  rw [hL] at h
  exact absurd (h () (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- The printed notion is recovered: the realization of a `ClosedSurfaceTriangulation` has every
edge interior and the three sides of each face on three distinct edges.
Catalogue: qt-def-triangulation. -/
theorem closedSurfaceTriangulation_printed (L : ClosedSurfaceTriangulation X) :
    (∀ e, L.comb.IsInteriorEdge e) ∧ ∀ f, Function.Injective (L.comb.side f) :=
  ⟨L.isInteriorEdge, L.side_injective⟩

end TriangulationWideningRealization

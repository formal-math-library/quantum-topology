import Canon.Skein.Triangulation.Realization

namespace AdmissibleColoringBoundaryWidening

open CombinatorialTriangulation

/-- A single triangle whose three sides are three distinct edges, each carried by one side only:
a disc with three boundary arcs, not an ideal triangulation of a punctured surface.

See more: frohman-kb-structure, §2, p.5, prose (the sides of the ideal triangles identified in pairs).
Catalogue: qt-def-admissible-edge-coloring. -/
def openTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The once-punctured torus: two faces, each with sides `a, b, c = 0, 1, 2`, every edge carried
by two sides: an ideal triangulation in the printed sense.

See more: frohman-kb-structure, §2, p.5, prose (the sides of the ideal triangles identified in pairs).
Catalogue: qt-def-admissible-edge-coloring. -/
def twoFaceTorus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The definition evaluated on the single triangle with three boundary edges: `(1, 1, 0)` is
admissible (the arc joining two sides), `(2, 0, 0)` is not (`2 > 0 + 0`) and `(1, 1, 1)` is not
(odd sum). Not degenerate: the triangle inequalities and the parity each exclude a coloring.
See more: frohman-kb-structure, §2, p.5, prose (the two clauses of admissibility).
Catalogue: qt-def-admissible-edge-coloring. -/
theorem admissibleColorings_openTriangle :
    (fun e : Fin 3 => ![1, 1, 0] e) ∈ openTriangle.admissibleColorings ∧
      (fun e : Fin 3 => ![2, 0, 0] e) ∉ openTriangle.admissibleColorings ∧
      (fun e : Fin 3 => ![1, 1, 1] e) ∉ openTriangle.admissibleColorings := by
  refine ⟨fun _ => ⟨by decide +revert, by decide +revert⟩, fun h => absurd ((h ()).2 0) (by decide),
    fun h => absurd (h ()).1 (by decide)⟩

/-- The printed standing assumption fails on the single triangle: its sides are not identified
in pairs (each of its edges is carried by one side only, not two), and the count of an ideal
triangulation, `-2χ` triangles and `-3χ` edges (so `3 · #faces = 2 · #edges`), fails: `3 ≠ 6`.
See more: frohman-kb-structure, §2, p.5, prose (sides identified in pairs; the counts of faces and
edges).
Catalogue: qt-def-admissible-edge-coloring. -/
theorem not_sides_in_pairs_openTriangle :
    (∀ e : openTriangle.Edge,
        Nat.card {p : openTriangle.Face × Fin 3 // openTriangle.side p.1 p.2 = e} = 1) ∧
      ¬ (∀ e : openTriangle.Edge,
        Nat.card {p : openTriangle.Face × Fin 3 // openTriangle.side p.1 p.2 = e} = 2) ∧
      3 * Nat.card openTriangle.Face ≠ 2 * Nat.card openTriangle.Edge := by
  have h : ∀ e : openTriangle.Edge,
      Nat.card {p : openTriangle.Face × Fin 3 // openTriangle.side p.1 p.2 = e} = 1 := by
    intro e
    rw [Nat.card_eq_fintype_card]
    revert e
    decide
  refine ⟨h, fun h2 => absurd ((h (0 : Fin 3)).symm.trans (h2 (0 : Fin 3))) (by decide), ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The printed case given back: on the once-punctured torus every edge is carried by two sides
and `3 · #faces = 2 · #edges`; there `(0, 1, 1)` (the curve meeting `b` and `c` once) is
admissible and `(2, 0, 0)` is not.
See more: frohman-kb-structure, §2, p.5, prose (the two clauses of admissibility).
Catalogue: qt-def-admissible-edge-coloring. -/
theorem admissibleColorings_twoFaceTorus :
    (∀ e : twoFaceTorus.Edge,
        Nat.card {p : twoFaceTorus.Face × Fin 3 // twoFaceTorus.side p.1 p.2 = e} = 2) ∧
      3 * Nat.card twoFaceTorus.Face = 2 * Nat.card twoFaceTorus.Edge ∧
      (fun e : Fin 3 => ![0, 1, 1] e) ∈ twoFaceTorus.admissibleColorings ∧
      (fun e : Fin 3 => ![2, 0, 0] e) ∉ twoFaceTorus.admissibleColorings := by
  refine ⟨fun e => ?_, ?_, fun _ => ⟨by decide +revert, by decide +revert⟩,
    fun h => absurd ((h (0 : Fin 2)).2 0) (by decide)⟩
  · rw [Nat.card_eq_fintype_card]
    revert e
    decide
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

end AdmissibleColoringBoundaryWidening

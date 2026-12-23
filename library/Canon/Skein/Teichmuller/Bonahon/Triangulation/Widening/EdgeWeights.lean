import Canon.Skein.Teichmuller.Bonahon.Triangulation

namespace TriangulationWideningEdgeWeights

open CombinatorialTriangulation

/-- One triangle with sides `0, 1, 2`: each of its three edges is carried by one side only. -/
abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- `H(λ; ℤ)` at the one triangle: integer weights on its three (boundary) edges, of rank `3`.
Catalogue: qt-con-group-of-integer-edge-weight-assignments-h-z. -/
theorem finrank_edgeWeights_oneTriangle : Module.finrank ℤ oneTriangle.EdgeWeights = 3 :=
  (Module.finrank_fintype_fun_eq_card ℤ).trans (Fintype.card_fin 3)

/-- The dropped assumption fails at the same instance: the edge `0` of the one triangle is carried
by one side only, so it is not interior (the source's `λ` has every edge interior).
Catalogue: qt-con-group-of-integer-edge-weight-assignments-h-z. -/
theorem not_isInteriorEdge_oneTriangle : ¬oneTriangle.IsInteriorEdge 0 := by
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  decide

/-- The printed case is kept: for every `Δ` (every edge interior or not) the rank of `H(λ; ℤ)` is
the number of edges, `H(λ; ℤ) ≅ ℤⁿ`.
Catalogue: qt-con-group-of-integer-edge-weight-assignments-h-z. -/
theorem finrank_edgeWeights (Δ : CombinatorialTriangulation) :
    Module.finrank ℤ Δ.EdgeWeights = Fintype.card Δ.Edge :=
  Module.finrank_fintype_fun_eq_card ℤ

end TriangulationWideningEdgeWeights

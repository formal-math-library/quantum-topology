import Canon.Skein.Surface.Triangulation.Ideal

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

/-- An edge is interior iff the count of sides carrying it is not one, by `card_side`.
Agreement with Lê's not a boundary edge of `S` rests also on invariance of
domain, unproved here. -/
theorem isInteriorEdge_iff_card_ne_one (e : Δ.Edge) :
    Δ.IsInteriorEdge e ↔ Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} ≠ 1 := by
  unfold IsInteriorEdge
  rcases List.mem_pair.1 (Δ.card_side e) with h | h <;> omega

end CombinatorialTriangulation

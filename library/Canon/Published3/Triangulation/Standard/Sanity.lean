import Canon.Published3.Triangulation.Standard

/-!
# The standard triangulation of a finite simplicial complex: tests

The complex of the triangulation is the given one, and the closed simplex on a set of vertices is
the closed face of the standard simplex that these vertices span.
-/

namespace Published3.StandardSanity

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- The complex of the standard triangulation is the given complex. -/
theorem complex_standardTriangulation : (standardTriangulation K).complex = K :=
  rfl

/-- The closed simplex on a set `s` of vertices consists of the points of the realisation whose
coordinates vanish outside `s`. -/
theorem mem_simplex_iff (s : Finset (Fin n)) (x : K.stdRealization) :
    x ∈ (standardTriangulation K).simplex s ↔ ∀ i, i ∉ s → (x : Fin n → ℝ) i = 0 := by
  have hx : (x : Fin n → ℝ) ∈ stdSimplex ℝ (Fin n) := by
    obtain ⟨t, -, ht⟩ := Set.mem_iUnion₂.1 x.2
    exact ht.1
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy.2
  · exact fun h => ⟨x, ⟨hx, h⟩, rfl⟩

end Published3.StandardSanity

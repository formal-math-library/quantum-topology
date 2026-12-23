import Canon.Topology.ThreeManifold.TuraevViro.Coloring

namespace TuraevViro

open QuantumGroup

/-- A colouring `c` of the edges of a tetrahedron is admissible at level `r` exactly when the
four face triples `(c₀₁, c₀₂, c₁₂)`, `(c₀₂, c₂₃, c₀₃)`, `(c₀₁, c₁₃, c₀₃)`, `(c₁₂, c₂₃, c₁₃)` are
admissible, where `c_{kl}` is the colour of the edge `tetrahedronEdge k l`.
Catalogue: qt-def-admissible-6-tuple-quantum-6j-symbol-theory. -/
theorem isAdmissibleTetrahedronColoring_iff (r : ℕ) (c : TetrahedronEdge → ℕ) :
    IsAdmissibleTetrahedronColoring r c ↔
      IsAdmissibleColorTriple r (c (tetrahedronEdge 0 1)) (c (tetrahedronEdge 0 2))
          (c (tetrahedronEdge 1 2)) ∧
        IsAdmissibleColorTriple r (c (tetrahedronEdge 0 2)) (c (tetrahedronEdge 2 3))
          (c (tetrahedronEdge 0 3)) ∧
        IsAdmissibleColorTriple r (c (tetrahedronEdge 0 1)) (c (tetrahedronEdge 1 3))
          (c (tetrahedronEdge 0 3)) ∧
        IsAdmissibleColorTriple r (c (tetrahedronEdge 1 2)) (c (tetrahedronEdge 2 3))
          (c (tetrahedronEdge 1 3)) := by
  have swap : ∀ i j k : ℕ, IsAdmissibleColorTriple r i j k → IsAdmissibleColorTriple r i k j := by
    intro i j k h
    obtain ⟨hi, hj, hk, h₁, h₂, h₃, he, hs⟩ := h
    have hsum : i + k + j = i + j + k := by omega
    exact ⟨hi, hk, hj, by omega, by omega, by omega, hsum ▸ he, by omega⟩
  unfold IsAdmissibleTetrahedronColoring
  constructor
  · intro h
    exact ⟨swap _ _ _ (h 3), h 1, h 2, h 0⟩
  · rintro ⟨h₃, h₁, h₂, h₀⟩ a
    fin_cases a
    · exact h₀
    · exact h₁
    · exact h₂
    · exact swap _ _ _ h₃

end TuraevViro

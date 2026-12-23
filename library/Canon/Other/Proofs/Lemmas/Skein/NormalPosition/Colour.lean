import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic

/-!
# Normal diagrams with a colouring

The colouring of a diagram in normal position gives at each corner the number of its segments
there; along the side of a face the two numbers add up to the crossings with the edge, so the
crossing numbers determine it.

## Main declarations

* `Canon.IdealTriangulation.IsNormalWithColour`: in normal position with a given colouring.
* `Canon.IdealTriangulation.IsNormalWithColour.unique`: the colouring is unique.
-/

noncomputable section

namespace Canon.IdealTriangulation

open Skein TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The diagram is in normal position for some cutting of the surface into the faces, and along
each side of each face the colouring adds up to the crossings with the edge. -/
structure IsNormalWithColour (α : Tangle S.punctured)
    (c : Fin T.numFaces × Fin 3 → ℕ) : Prop where
  /-- Some cutting into ideal triangles shows the diagram in normal position. -/
  exists_isNormal : ∃ (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges) (β : ∀ k, Tangle (G.piece k).punctured),
    (∀ k, (G.piece k).IsIdealTriangle) ∧ G.IsCompatible T Tp π ∧ G.IsNormal Tp α β
  /-- Along each side the colouring gives the crossings with its edge. -/
  crossingCount_side : ∀ h : Fin T.numFaces × Fin 3,
    (T.crossingCount α (T.gluing.side h.1 h.2) : ℤ) = sideTotal c h

variable {T}

namespace IsNormalWithColour

variable {α : Tangle S.punctured} {c c' : Fin T.numFaces × Fin 3 → ℕ}

/-- A normal diagram is embedded. -/
theorem isEmbeddedDiagram (h : T.IsNormalWithColour α c) : α.IsEmbeddedDiagram := by
  obtain ⟨G, Tp, π, β, -, -, hn⟩ := h.exists_isNormal
  exact hn.isEmbeddedDiagram

/-- The colouring of a normal diagram is a corner datum. -/
theorem isCornerData (h : T.IsNormalWithColour α c) :
    T.gluing.IsCornerData fun k => (c k : ℤ) := fun a b e => by
  have ha := h.crossingCount_side a
  rw [e, h.crossingCount_side b] at ha
  exact ha.symm

/-- The colouring is the corner datum of the crossing numbers. -/
theorem eq_corner (h : T.IsNormalWithColour α c) (k : Fin T.numFaces × Fin 3) :
    (c k : ℤ) = T.gluing.corner (fun e => (T.crossingCount α e : ℤ)) k := by
  have hx : (fun e => (T.crossingCount α e : ℤ)) = T.gluing.edgeSum fun k => (c k : ℤ) :=
    funext fun e => by
      obtain ⟨a, rfl⟩ := T.gluing.exists_side_eq e
      rw [edgeSum_side h.isCornerData a, h.crossingCount_side a]
      rfl
  rw [hx, corner_edgeSum h.isCornerData k]

/-- A normal diagram has one colouring. -/
theorem unique (h : T.IsNormalWithColour α c) (h' : T.IsNormalWithColour α c') : c = c' :=
  funext fun k => by exact_mod_cast (h.eq_corner k).trans (h'.eq_corner k).symm

/-- Diagrams with the same colouring cross each edge equally often. -/
theorem crossingCount_eq {α' : Tangle S.punctured} (h : T.IsNormalWithColour α c)
    (h' : T.IsNormalWithColour α' c) (e : Fin T.numEdges) :
    T.crossingCount α e = T.crossingCount α' e := by
  obtain ⟨a, rfl⟩ := T.gluing.exists_side_eq e
  exact_mod_cast (h.crossingCount_side a).trans (h'.crossingCount_side a).symm

end IsNormalWithColour

end Canon.IdealTriangulation

end

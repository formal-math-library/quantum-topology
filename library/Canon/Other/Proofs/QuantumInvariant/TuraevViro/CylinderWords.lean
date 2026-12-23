import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.SurfaceStateSpace

/-!
# The words of sides in a decomposed cylinder

The sides of the polygons at the two ends of a cylinder as oriented edges of the whole cylinder,
and the words of its oriented 2-cells as seen from the 3-cells.
-/

noncomputable section

namespace Canon.TuraevViro

variable {G : PolygonGluing}

/-- A glued surface has exactly one marking with no embedded disc. -/
instance DiscMarking.instUniqueEmpty (G : PolygonGluing) : Unique (DiscMarking G Empty) where
  default := ⟨Empty.elim, fun x => x.1.elim, fun x => x.1.elim⟩
  uniq D := by
    obtain ⟨start, h, h'⟩ := D
    obtain rfl : start = Empty.elim := funext fun a => a.elim
    rfl

variable (G) (G' : PolygonGluing)

/-- The sides of a polygon from the side numbered `0`, counterclockwise. -/
abbrev polygonSides (p : G.Face) : List (TangleEnd G.Edge) :=
  (default : DiscMarking G Empty).sides p

/-- The sides of a bottom polygon as oriented edges of a decomposed cylinder with interior edges
`E`. -/
abbrev bottomSides (E : Type) (p : G.Face) : List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge)) :=
  (polygonSides G p).map fun a => (Sum.inl (Sum.inr a.1), a.2)

/-- The sides of a top polygon as oriented edges of a decomposed cylinder with interior edges
`E`. -/
abbrev topSides (E : Type) (p : G'.Face) : List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge)) :=
  (polygonSides G' p).map fun a => (Sum.inr a.1, a.2)

/-- The word of an oriented 2-cell of a decomposed cylinder as seen from the 3-cell inside of it:
a bottom polygon or an interior 2-cell with its orientation, or an interior 2-cell or a top
polygon reversed. -/
abbrev boundaryWord {E F : Type} (inner : F → List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge))) :
    (G.Face ⊕ F) ⊕ (F ⊕ G'.Face) → List (TangleEnd ((E ⊕ G.Edge) ⊕ G'.Edge)) :=
  Sum.elim (Sum.elim (bottomSides G G' E) inner)
    (Sum.elim (fun f => reverseEnds (inner f)) fun p => reverseEnds (topSides G G' E p))

end Canon.TuraevViro

import Canon.Other.Proofs.Lemmas.Skein.Finiteness.FanArc
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StatePorts

/-!
# Drawings of diagrams on a graph model

A diagram is drawn on the upper or lower side of a pillow of thickness `c`, scaled towards height
zero: in each slab lines parallel to the axis on one side of it, and at each vertex arcs over
shadows between lines parallel to the rays. Meridians of a slab are circles in planes across it
that go round the pillow and the axis, framed outwards in their planes.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) {a : Γ.Edge → ℕ}

/-- The leg of the end of a strand. -/
def endLeg (c : ℝ) (x : Γ.StrandEnd a) : ℝ × ℝ :=
  (Γ.portAngle x.1, strandOffset c x.1.2 x.2)

/-- The framed piece of a strand along its slab, leaving from the given end, on the side `ν` of
the pillow scaled by `r`. -/
def strandPiece (c ν r : ℝ) (x : Γ.StrandEnd a) (t : ℝ) : TangentBundle I M :=
  tangentMap (𝓡 3) I (Γ.tube x.1.1)
    ⟨!₂[-(endSign x.1.2 * slabProgress t),
        -(endSign x.1.2 * strandOffset c x.1.2 x.2 / Γ.width),
        pillowHeight c ν r (strandOffset c x.1.2 x.2) 1 / Γ.width],
      !₂[0, 1 / Γ.width, 0]⟩

/-- The framed arc over the shadow between two legs at a vertex. -/
def vertexArc (c ν r : ℝ) (v : Γ.Vertex) (P Q : ℝ × ℝ) (D ε t : ℝ) : TangentBundle I M :=
  tangentMap (𝓡 3) I (Γ.ball v)
    ⟨pillowArc c ν r P Q D ε t, pillowArcFraming ν P Q D ε t⟩

/-- The arc of a diagram that leaves from a place of the row of a vertex. -/
def arcPiece (c ν r : ℝ) (D : Γ.Diagram a) (p : Σ v, Fin (∑ j, Γ.portSizes a v j)) :
    ℝ → TangentBundle I M :=
  Γ.vertexArc c ν r p.1 (Γ.endLeg c (Γ.endAt p.1 p.2))
    (Γ.endLeg c (Γ.endAt p.1 ((D p.1).rowMap p.2)))
    (rowDepth p.2 ((D p.1).rowMap p.2)) (rowGap (∑ j, Γ.portSizes a p.1 j))

/-- The framed points of a diagram drawn on the side `ν` of the pillow scaled by `r`. -/
def diagramSupport (c ν r : ℝ) (D : Γ.Diagram a) : Set (TangentBundle I M) :=
  (⋃ x : Γ.StrandEnd a, Γ.strandPiece c ν r x '' Icc 0 1) ∪
    ⋃ p, Γ.arcPiece c ν r D p '' Icc 0 1

/-- The place along the axis of one of `n` meridians, near `3/4`. -/
def meridianLevel {n : ℕ} (j : Fin n) : ℝ :=
  3 / 4 + (((j : ℝ) + 1) / (n + 1) - 1 / 2) / 32

/-- A meridian of a slab, run through in unit time: the circle of radius `3/4` times `s = 8c/w`
about the point at height `c/2` above the axis, framed outwards in its plane. -/
def meridianPiece (c : ℝ) (m : Γ.Edge → ℕ) (x : Σ e, Fin (m e)) (t : ℝ) : TangentBundle I M :=
  tangentMap (𝓡 3) I (Γ.tube x.1)
    ⟨!₂[meridianLevel x.2, -(3 / 4 * (8 * c / Γ.width) * Real.sin (2 * π * t)),
        c / (2 * Γ.width) + 3 / 4 * (8 * c / Γ.width) * Real.cos (2 * π * t)],
      !₂[0, -(8 * c / Γ.width * Real.sin (2 * π * t)), 8 * c / Γ.width * Real.cos (2 * π * t)]⟩

/-- The framed points of `m e` meridians around each edge `e`. -/
def meridianSupport (c : ℝ) (m : Γ.Edge → ℕ) : Set (TangentBundle I M) :=
  ⋃ x, Γ.meridianPiece c m x '' Icc 0 1

/-- The framed points of a probe: a diagram on the upper side of the pillow and meridians. -/
def probeSupport (c : ℝ) (m : Γ.Edge → ℕ) (D : Γ.Diagram a) : Set (TangentBundle I M) :=
  Γ.diagramSupport c 1 1 D ∪ Γ.meridianSupport c m

end GraphModel

end Canon.Skein

import Canon.Topology.Knot.BottomTangle.Hopf
import Canon.Topology.Knot.Tangle.Category
import Canon.Topology.ThreeManifold.HomologySphere.Surgery


open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace DiagramPiece

variable {m : ℕ}

def toGenerator : DiagramPiece m → TangleGenerator
  | .inl .vertical => .id
  | .inl .positive => .pos
  | .inl .negative => .neg
  | .inl .localMax => .max
  | .inl .localMin => .min
  | .inr _ => .id

def rampPoint (a b z₀ s : ℝ) : ℝ × ℝ × ℝ :=
  (a + (b - a) * Real.smoothTransition (2 * s - 1 / 2), 0, z₀ + s / 3)

def rowModel (r : List (DiagramPiece m)) (z₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ (j : ℕ) (_ : j < r.length),
    let g := toGenerator (r.getD j (.inl .vertical))
    let c : ℝ := ((r.take j).map fun t => (toGenerator t).width).sum
    let t : ℕ := ((r.take j).map fun t => t.arity.1).sum
    let b : ℕ := ((r.take j).map fun t => t.arity.2).sum
    (⋃ (e : ℕ) (_ : e < g.bottom),
        rampPoint ((b + e : ℕ) + 1 / 2) (c + e + 1 / 2) z₀ '' Icc 0 1) ∪
      (⋃ f ∈ g.arcs, (fun s => (c + f s 0, f s 1, z₀ + 1 / 3 + f s 2 / 3)) '' Icc 0 1) ∪
      ⋃ (e : ℕ) (_ : e < g.top),
        rampPoint (c + e + 1 / 2) ((t + e : ℕ) + 1 / 2) (z₀ + 2 / 3) '' Icc 0 1

def diagramModel (ls : List (List (DiagramPiece m))) : Set (ℝ × ℝ × ℝ) :=
  ⋃ (ℓ : ℕ) (_ : ℓ < ls.length), rowModel (ls.getD ℓ []) (-((ℓ : ℝ) + 1))

end DiagramPiece

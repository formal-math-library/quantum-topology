import Canon.Topology.Knot.Khovanov.DisorientedSmoothing

namespace Khovanov

/-- The homological height of a term of a crossing of sign `ε`: `0` for the oriented smoothing (`b` is
`false`), `ε` for the disoriented one (`b` is `true`). -/
def disorientedHeight (ε : SignType) (b : Bool) : ℤ :=
  if b then (ε : ℤ) else 0

/-- The exponent of `q` that shifts this term: `ε` for the oriented smoothing, `2 ε` for the
disoriented one. -/
def disorientedQShift (ε : SignType) (b : Bool) : ℤ :=
  if b then 2 * (ε : ℤ) else (ε : ℤ)

/-- The sign with which the terms of two crossings change places: `-1` when both are disoriented. -/
def crossingReorderingSign (b₁ b₂ : Bool) : ℤ :=
  if b₁ && b₂ then -1 else 1

open Classical in
/-- `C` is the resolution of the diagram `D` that smooths the crossings of `S` in the disoriented way,
with the seams `m` and the fringe bits `f`, and the other crossings in the oriented way.  Off
disjoint discs about the crossings it is the picture of `D`. -/
def PlaneDiagram.IsDisorientedResolution (D : PlaneDiagram) (S : Finset (ℝ × ℝ))
    (C : Set (ℝ × ℝ)) (m : ℝ × ℝ → SignType → ℝ × ℝ) (f : ℝ × ℝ → SignType → Bool) : Prop :=
  ↑S ⊆ D.crossings ∧ ∃ K : ℝ × ℝ → Set (ℝ × ℝ), D.crossings.PairwiseDisjoint K ∧
    C \ ⋃ x ∈ D.crossings, interior (K x) = D.image \ ⋃ x ∈ D.crossings, interior (K x) ∧
    (∀ x ∈ D.crossings, x ∈ S → D.IsDisorientedSmoothingAt x (K x) C (m x) (f x)) ∧
    ∀ x ∈ D.crossings, x ∉ S → D.IsSmoothingAt x (decide (D.HasSign x (-1))) (K x) C

end Khovanov

import Canon.Topology.VectorBundle.OrientationLineBundle
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The orientation double cover of a real vector bundle

* `Bundle.IsLinearChart.orientationSheet he`: the two sheets of orientations over the base set
  of a linear chart, the orientation of the frame of the chart and its opposite.
* `Bundle.orientationDoubleCover hV`: the orientation double cover of a real vector bundle of
  locally constant rank, with its projection, its deck transformation and its degree, the rank.
-/

open Module Bundle Topology

noncomputable section

namespace Bundle

universe u v w

/-- The two sheets of orientations over the base set of a linear chart `e` of the family `V`:
the point `(x, true)` goes to the orientation of `V x` given by the frame of `e` at `x`, and
`(x, false)` to the opposite orientation. -/
def IsLinearChart.orientationSheet {B : Type u} [TopologicalSpace B] {F : Type w} {V : B → Type v}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] {n : ℕ}
    {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e) (p : e.baseSet × Bool) :
    Σ x : B, Orientation ℝ (V x) (Fin (finrank ℝ (V x))) :=
  ⟨p.1, cond p.2 (he.frameAt p.1.2).orientation (-(he.frameAt p.1.2).orientation)⟩

/-- The orientation double cover `o(V) → B` of a real vector bundle `V → B` over a topological
space, whose rank is locally constant and need not be constant: the space of pairs `(x, o)` of a
point `x` of `B` and an orientation `o` of the fibre `V x`, with the topology in which the
orientations of the frames of a linear chart, and their opposites, form two sheets over the base
set of the chart; the projection `(x, o) ↦ x`; the deck transformation `(x, o) ↦ (x, -o)`, which
exchanges the two orientations of each fibre; and the degree, the rank `x ↦ dim V x` of `V`.

See more: fht-consistent-orientation-moduli p.7
Convention: the result is the quadruple of total space (a `TopCat`), projection, deck map and degree on the base; that the projection is a covering map with two-point fibres exchanged by the deck involution is proved, not stored. A fibre of rank `0` has two orientations. `F` only labels `TotalSpace F V`. -/
def orientationDoubleCover {B : Type u} [TopologicalSpace B] {F : Type w} {V : B → Type v}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    (hV : IsRealVectorBundle F V) :
    (E : TopCat.{max u v}) × (E → B) × (E → E) × LocallyConstant B ℤ :=
  ⟨@TopCat.of (Σ x : B, Orientation ℝ (V x) (Fin (finrank ℝ (V x))))
      (⨆ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
        TopologicalSpace.coinduced he.orientationSheet inferInstance),
    Sigma.fst, fun p => ⟨p.1, -p.2⟩, ⟨fun x => finrank ℝ (V x), hV.isLocallyConstant_finrank⟩⟩

end Bundle

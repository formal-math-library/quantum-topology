/-
Slice charts of an oriented Seifert surface.
-/
import Canon.Published2.Submanifold.BoundarySliceChart
import Canon.Published3.Knot.SeifertSurface

/-!
# Slice charts of an oriented Seifert surface

Near each of its points an oriented surface with boundary in `ℝ³` can be flattened onto a piece of a
half-plane.  The charts of `ℝ³` that do this can be chosen to preserve the orientation of `ℝ³` and
to carry the positive normal to the positive side of the half-plane.

## Main definition

* `Published3.SeifertSurface.IsSliceChart S φ`: such a chart `φ` of the Seifert surface `S`.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The chart `φ` of `ℝ³` is an oriented **slice chart** of the Seifert surface `S`: it carries the
part of `S` in its domain onto the part of its range in the half-plane where the first coordinate is
zero and the second one is not negative, it preserves the orientation of `ℝ³`, and along `S` the
first coordinate increases in the direction of the positive normal.

See more: standard notion (Friedl, Algebraic topology I-VI, Definition of submanifold before Lemma 6.11, chart
type (γ), submanifolds with boundary)
Convention: of the three coordinates the first one vanishes on the half-plane and the second one is not negative. -/
def SeifertSurface.IsSliceChart {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (S : SeifertSurface L)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Published2.Submanifold.IsBoundarySliceChart φ S.carrier 1 {0} ∧
    (∀ p ∈ φ.source, 0 < (fderiv ℝ φ p).det) ∧
    ∀ p : S.carrier, (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source → 0 < fderiv ℝ φ p (S.normal p) 0

end Published3

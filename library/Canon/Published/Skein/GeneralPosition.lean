/-
Tangles of a thickened surface in general position with respect to the projection.
-/
import Canon.Skein.TangleDiagram

/-!
# Tangles in general position

A tangle in the thickened surface `S × ℝ` is drawn on `S` after it has been moved into general
position: its projection to `S` is then an immersed system of curves, and where the curves meet,
two of them cross transversally at an interior point of `S`.

The tangle is given by its bands, as in `Skein.IsTangleParam`. Only the middle lines of the bands
matter here, so general position is a condition on the curves `Skein.coreShadow` below them; the
framing plays no part.

* `Published.Skein.HasTransverseDoublePoints` says that any two curves cross transversally, away
  from the boundary.
* `Published.Skein.IsInGeneralPosition` says that the tangle is in general position.
-/

namespace Published.Skein

open _root_.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- Wherever two different points of the tangle with the bands `c i` and `a j` lie over the same
point of the surface `S`, this point is not on the boundary of `S` and the projections of the two
branches have linearly independent velocities there. -/
def HasTransverseDoublePoints (I : ModelWithCorners ℝ E H) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ κ κ', ∀ t ∈ coreDomain n m κ, ∀ t' ∈ coreDomain n m κ', (κ, t) ≠ (κ', t') →
    coreShadow c a κ t = coreShadow c a κ' t' →
      coreShadow c a κ t ∉ I.boundary S ∧
        LinearIndependent ℝ ![coreVelocity I c a κ t, coreVelocity I c a κ' t']

/-- The tangle with the bands `c i` (closed components) and `a j` (components with two ends) in
the thickened surface `S × ℝ` is in *general position* with respect to the projection to `S`: the
restriction of the projection to the tangle is an immersion, its only singularities are
transverse double points, and no double point lies on the boundary of `S`.

See more: le-triangular p.5
Convention: the tangle is given by parametrisations of its bands, whose middle lines are projected; heights are any real numbers instead of numbers between 0 and 1. -/
structure IsInGeneralPosition (I : ModelWithCorners ℝ E H) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The projection of the tangle is an immersion: its velocity vanishes nowhere. -/
  immersion : ∀ κ, ∀ t ∈ coreDomain n m κ, coreVelocity I c a κ t ≠ 0
  /-- Two branches over the same point cross transversally, and not on the boundary. -/
  transverse : HasTransverseDoublePoints I c a
  /-- Among three points of the tangle over the same point of `S` two are equal. -/
  double : ∀ κ κ' κ'', ∀ t ∈ coreDomain n m κ, ∀ t' ∈ coreDomain n m κ', ∀ t'' ∈ coreDomain n m κ'',
    coreShadow c a κ t = coreShadow c a κ' t' → coreShadow c a κ t = coreShadow c a κ'' t'' →
      (κ, t) = (κ', t') ∨ (κ, t) = (κ'', t'') ∨ (κ', t') = (κ'', t'')

end Published.Skein

/-
Compact piecewise-linear manifolds.
-/
import Canon.Lemmas.StatementNotions.PLManifold.Cube

/-!
# Compact piecewise-linear manifolds

A compact piecewise-linear manifold is a compact subset of some `ℝᴺ` in which every point has a
neighbourhood piecewise linearly homeomorphic to a cube.

## Main definitions

* `PLBlob.Manifold k`: the compact piecewise-linear `k`-manifolds.
-/

namespace PLBlob

/-- A **compact piecewise-linear `k`-manifold**, possibly with boundary: a compact subset of some
`ℝᴺ` in which every point has a neighbourhood piecewise linearly homeomorphic to the cube
`[0, 1]ᵏ`.

See more: morrison-walker-blob-complex p.14 -/
structure Manifold (k : ℕ) : Type where
  /-- The dimension of the ambient space. -/
  ambientDim : ℕ
  /-- The points. -/
  carrier : Set (Fin ambientDim → ℝ)
  isCompact : IsCompact carrier
  isLocallyCube : ∀ x ∈ carrier, IsLocallyCube k carrier x

namespace Manifold

variable {k : ℕ}

instance : CoeSort (Manifold k) Type := ⟨fun X => X.carrier⟩

instance (X : Manifold k) : CompactSpace X := isCompact_iff_compactSpace.1 X.isCompact

end Manifold

end PLBlob

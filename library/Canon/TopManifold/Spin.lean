/-
Spin topological 4-manifolds.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation

/-!
# Spin topological 4-manifolds

For a compact orientable 4-manifold `W` the second Stiefel–Whitney class is the second Wu class:
by Poincaré–Lefschetz duality it is the class `v` of `H²(W; ℤ/2)` with `v ∪ y = y ∪ y` for all
`y` in `H²(W, ∂W; ℤ/2)`.  So `W` is spin exactly when all these squares vanish.  This makes sense
without a smooth structure.

## Main definitions

* `TopManifold.IsSpinFourManifold W`: the space `W` is a compact spin topological 4-manifold.
-/

open AlgebraicTopology

noncomputable section

namespace TopManifold

/-- The space `W` is a compact **spin** topological 4-manifold, possibly with boundary: it is a
compact manifold of dimension 4 that is orientable, and its second Wu class, which is then its
second Stiefel–Whitney class, is zero.  In full: the cup square of every relative 2-cocycle of
`(W, ∂W)` with coefficients in `ℤ/2` is a relative coboundary.

That this is the condition `w₁ = 0` and `w₂ = 0` is proved for every compact topological 4-manifold,
with boundary or without: `TopManifold.isSpinFourManifold_iff_stiefelWhitney` (in
`Canon.Lemmas.TopManifold.SpinStiefelWhitney`) shows that `W` is spin exactly when it is orientable
and the second Stiefel–Whitney class of its interior `M` is zero.  This is the class of the tangent
microbundle of `M`, the class `w₂` with `Φ w₂ = Sq² (Φ 1)` for the Thom isomorphism `Φ` of `M × M`
relative to the pairs of different points; there is exactly one such class
(`TopManifold.existsUnique_isSecondStiefelWhitneyClass`).  For a closed smooth `W` it is the class
`w₂` of the tangent bundle (`TopManifold.isSpinFourManifold_iff_tangentBundle`).

For a closed connected smooth `W` whose first homology has no elements of order two,
`TopManifold.SpinSanity.isSpinFourManifold_iff_exists_spinStructure` proves that this is the
existence of a spin structure: of lifts of the changes of orthonormal frames to
`Spin(4) = SU(2) × SU(2)` that form a cocycle.

An orientable topological manifold has a spin structure exactly when `w₂ = 0`, and the Wu formulae,
which hold without a smooth structure, say that `w₂` is the second Wu class when the manifold is
compact and orientable: Friedl, Nagel, Orson and Powell, *A survey of the foundations of
four-manifold theory in the topological category*, Propositions 7.14 and 7.16 and the proof of
Proposition 8.4 (fnop-foundations-four-manifolds p.58, p.59 and p.65).

See more: standard textbooks
Convention: compact `W` only; spin means that a spin structure exists, none chosen: `w₁ = 0` and `w₂ = 0`, with `w₂` the second Wu class, which pairs perfectly with `H²(W, ∂W; ℤ/2)` by Poincaré–Lefschetz duality. -/
def IsSpinFourManifold (W : Type) [TopologicalSpace W] : Prop :=
  IsTopologicalManifold 4 W ∧ CompactSpace W ∧ Nonempty (Orientation 4 W) ∧
    ∀ φ ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2,
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
        relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary 4 W) 4

end TopManifold

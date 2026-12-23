/-
Orientability of piecewise-linear manifolds.
-/
import Canon.PL.Groupoid
import Mathlib.LinearAlgebra.Determinant

/-!
# Orientable piecewise-linear manifolds

A coordinate change of a piecewise-linear manifold is, near each point, a selection among
finitely many affine maps.  It keeps the orientation near a point when all these affine maps can
be taken with positive determinant, and reverses it when they can all be taken with negative
determinant.  A piecewise-linear manifold is orientable when every chart of its piecewise-linear
structure can be given a sign near every point of its domain, locally constant along the domain,
such that two charts have equal signs at a common point exactly when their coordinate change
keeps the orientation there.  This is the atlas form of orientability: the signs of the charts at
a point are a local orientation there, and local constancy makes the local orientations coherent.

## Main definitions

* `PL.IsSignedAffineSelectionAt ε ι f x`: near `x` the map `f` is a selection among finitely many
  affine maps of the coordinate `ι` whose determinants have the sign `ε`.
* `PL.IsOrientableB I M`: the piecewise-linear manifold `M` admits a coherent choice of signs for
  the charts of its maximal piecewise-linear atlas.
-/

open Set Filter Topology
open scoped Manifold

namespace PL

section Selection

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]

/-- `f : X → V` is, near `x`, a selection among finitely many affine self-maps of `V` applied to
the coordinate `ι : X → V`, and the linear part of each of these affine maps has a determinant
whose sign is the unit `ε` of `ℤ`: positive for `ε = 1`, negative for `ε = -1`. -/
def IsSignedAffineSelectionAt (ε : ℤˣ) (ι : X → V) (f : X → V) (x : X) : Prop :=
  ∃ u ∈ 𝓝 x, ∃ A : Finset (V →ᵃ[ℝ] V),
    (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, f y = a (ι y)

end Selection

section Orientable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A piecewise-linear manifold `M` modelled on `I : H → E`, that is a charted space whose
coordinate changes belong to `PL.plGroupoid I`, is *orientable* when the charts of its
piecewise-linear structure can be signed coherently. This is orientability in the sense of both
sources. If a finite simplicial complex triangulates `M`, then `M` is orientable exactly when the
simplices of top dimension can be oriented so that any two of them induce opposite orientations on a
common facet: `PL.isOrientableB_iff_exists_orientation_of_simplices`. And if `M` is Hausdorff, it is
orientable exactly when the groups `H_n(M, M ∖ {x}; ℤ)` at its interior points have generators that
are locally the images of one class: `PL.isOrientableB_iff_exists_homologyAlong`.

Charts with equal signs at a point differ there by an orientation-preserving coordinate change,
charts with opposite signs by an orientation-reversing one. The manifold may have boundary: on the
unit interval, with its two charts into the half-line, the two charts get opposite signs.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 ; fnop-foundations-four-manifolds p.9
Convention: for a piecewise-linear manifold, orientability is stated in atlas form: a locally constant sign for every chart of the piecewise-linear structure at every point of its domain, each coordinate change being locally a selection among affine maps whose determinants have the product sign. -/
def IsOrientableB [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M (plGroupoid I)] : Prop :=
  ∃ σ : OpenPartialHomeomorph M H → M → ℤˣ,
    (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x) ∧
    ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
      ∀ x ∈ e.source ∩ e'.source,
        IsSignedAffineSelectionAt (σ e x * σ e' x) I (I ∘ (e.symm ≫ₕ e')) (e x)

end Orientable

end PL

/-
Regular level sets of a real function on an oriented manifold, with their orientation.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Oriented level sets

A level set `f⁻¹(c)` of a Morse function `f` on an oriented manifold `W`, at a regular value `c`,
is oriented by putting the gradient of `f` first: a basis of its tangent space is positive when
the gradient followed by the basis is positive in `W`.  Since `f` increases along the gradient,
this is the orientation of the level set as the boundary of the side where `f ≤ c`, outward normal
first.

## Main definition

* `Published3.IsOrientedLevelSet oN j oW f c`: the oriented manifold `(N, oN)` is, by the embedding
  `j`, the oriented level set `f⁻¹(c)` in the oriented manifold `(W, oW)`.
-/

namespace Published3

open scoped Manifold ContDiff
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J ∞ W]

/-- The manifold `N` with the orientation `oN` is, by the map `j : N → W`, the **oriented level
set** `f⁻¹(c)` of the smooth function `f` on the manifold `W` with the orientation `oW`:

* `c` is a regular value of `f`, and `j` is a smooth embedding of `N` in `W`, of one dimension
  less, with image `f⁻¹(c)`;
* the gradient of `f` comes first: a basis `e₁, …, eₙ` of the tangent space of `N` at `x` is
  positive for `oN` exactly when `ν, dj e₁, …, dj eₙ` is a positive basis for `oW`, where `ν` is any
  tangent vector of `W` at `j x` in whose direction `f` increases.

See more: hutchings-lee-circle-valued-morse-sw p.8
Convention: `f` may be any smooth function with regular value `c`, Morse or not; a vector `ν` with `df(ν) > 0` replaces the gradient, so no metric is chosen; `W` may have a boundary. -/
structure IsOrientedLevelSet (oN : Manifold.Orientation I N) (j : N → W)
    (oW : Manifold.Orientation J W) (f : W → ℝ) (c : ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff_fun : ContMDiff J 𝓘(ℝ, ℝ) ∞ f
  /-- The level is a regular value of the function. -/
  isRegularValueOn : Manifold.IsRegularValueOn J 𝓘(ℝ, ℝ) f c Set.univ
  /-- The map is smooth. -/
  contMDiff : ContMDiff I J ∞ j
  /-- The map is a homeomorphism onto its image. -/
  isEmbedding : Topology.IsEmbedding j
  /-- The map is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv I J j x)
  /-- The image of the map is the level set. -/
  range_eq : Set.range j = f ⁻¹' {c}
  /-- The level set has codimension one. -/
  finrank_eq : finrank ℝ E + 1 = finrank ℝ E'
  /-- The level set is oriented with a vector first along which the function increases. -/
  orientation_iff : ∀ (x : N) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
    (b' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
    0 < mvfderiv J f (j x) (b' (Fin.cast finrank_eq 0)) →
      (∀ i : Fin (finrank ℝ E), b' (Fin.cast finrank_eq i.succ) = mfderiv I J j x (b i)) →
        (b.orientation = oN.toFun x ↔ b'.orientation = oW.toFun (j x))

end Published3

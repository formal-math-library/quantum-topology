import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.MappingTorusQuotient

/-!
# Bicollars of the level sets of a function

Near a compact regular level a function is the height of a product: the flow of its gradient carries
the level through the neighbouring levels.

## Main definitions

* `Published3.IsLevelBicollar oS o g ε C`: the map `C` is a bicollar of the level `g = 0` on which
  the function `g` is the height.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S]
  [ChartedSpace G S] [IsManifold J 1 S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X]

/-- The map `C` from `ℝ × S` to the oriented manifold `X` is an **oriented bicollar of the level
`g = 0` with the function `g` as its height**: for the number `ε > 0` it is a diffeomorphism of
`(-ε, ε) × S` onto the part `|g| < ε` of `X`, it preserves orientation there, and its value at
`(t, p)` has the height `g = t`. So the level `g = 0` is a copy of the oriented manifold `S`, and so
are the neighbouring levels.

See more: standard notion (Licht, Constructing collars in paracompact Hausdorff spaces and Lipschitz estimates,
arXiv:2308.12365; Cohen, A general theory of relative regular neighborhoods)
Convention: the height comes first, so that the level is oriented as the boundary of the region `g ≤ 0`, outward normal first; the map is free at the heights beyond `ε`. -/
def IsLevelBicollar (oS : Manifold.Orientation J S) (o : Manifold.Orientation I X) (g : X → ℝ)
    (ε : ℝ) (C : ℝ × S → X) : Prop :=
  0 < ε ∧ BijOn C (Ioo (-ε) ε ×ˢ univ) (g ⁻¹' Ioo (-ε) ε) ∧
    ∀ q ∈ Ioo (-ε) ε ×ˢ univ, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ C q ∧
      (Manifold3.realLineOrientation.prod oS).PreservesAt o C q ∧ g (C q) = q.1

end Published3

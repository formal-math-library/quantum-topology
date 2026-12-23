import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Fibre sums

The fibre sum of two manifolds which contain the same manifold `K` with trivialised normal bundles
is their connected sum along `K`: a tube around each copy of `K` is removed and the boundaries of
the tubes are glued, fibre by fibre. For a point `K` this is the connected sum, and for a circle `K`
in two 3-manifolds it is the circle sum along two framed knots.

## Main definition

* `Published2.FibreSum.IsFibreSum oM oN ν₁ ν₂ oP`: the oriented manifold `(P, oP)` is the fibre sum
  of `(M, oM)` and `(N, oN)` along the tubes `ν₁` and `ν₂`.
-/

open scoped Manifold ContDiff

namespace Published2.FibreSum

variable {E₁ H₁ E₂ H₂ E₃ H₃ E H F M N P K : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ ∞ N]
  [TopologicalSpace P] [ChartedSpace H₃ P] [IsManifold I₃ ∞ P]
  [TopologicalSpace K] [ChartedSpace H K]

/-- The oriented manifold `(P, oP)` is the **fibre sum** of the oriented manifolds `(M, oM)` and
`(N, oN)` along the tubes `ν₁ : K × F → M` and `ν₂ : K × F → N`, smooth open embeddings whose cores
`ν₁ (K × 0)` and `ν₂ (K × 0)` are copies of the manifold `K` with trivialised normal bundles.

In full, there are maps `j₁ : M → P` and `j₂ : N → P` such that

* away from the cores `j₁` and `j₂` are injective local diffeomorphisms that preserve orientation;
* the images of `M` and of `N` without their cores cover `P`, and they meet exactly in the image of
  the tube without its core;
* on this punctured tube `j₁ (ν₁ (k, x)) = j₂ (ν₂ (k, x / ‖x‖²))`.

So `P` is the union of the exteriors of the two tubes of radius `1`, whose boundaries are identified
by `ν₁ (k, x) ↦ ν₂ (k, x)`. As both exteriors keep their orientation, the two tubes induce opposite
orientations on `K × F`. For two framed knots in 3-manifolds this means that the longitudes are
identified and that the meridian of one knot is the meridian of the other, traversed backwards.

See more: standard textbooks
Convention: the normal bundles are trivial, and their identification, which reverses the orientation of the fibres, is part of `ν₂`; for rank zero the copies of `K` are removed and nothing is glued; in the construction of Gompf the rank is two and `K` is closed. -/
def IsFibreSum (oM : Manifold.Orientation I₁ M) (oN : Manifold.Orientation I₂ N) (ν₁ : K × F → M)
    (ν₂ : K × F → N) (oP : Manifold.Orientation I₃ P) : Prop :=
  IsLocalDiffeomorph (J.prod 𝓘(ℝ, F)) I₁ ∞ ν₁ ∧ Function.Injective ν₁ ∧
  IsLocalDiffeomorph (J.prod 𝓘(ℝ, F)) I₂ ∞ ν₂ ∧ Function.Injective ν₂ ∧
  ∃ (j₁ : M → P) (j₂ : N → P),
    IsLocalDiffeomorphOn I₁ I₃ ∞ j₁ (ν₁ '' {p | p.2 = 0})ᶜ ∧ Set.InjOn j₁ (ν₁ '' {p | p.2 = 0})ᶜ ∧
    IsLocalDiffeomorphOn I₂ I₃ ∞ j₂ (ν₂ '' {p | p.2 = 0})ᶜ ∧ Set.InjOn j₂ (ν₂ '' {p | p.2 = 0})ᶜ ∧
    (∀ x ∉ ν₁ '' {p | p.2 = 0}, oM.PreservesAt oP j₁ x) ∧
    (∀ y ∉ ν₂ '' {p | p.2 = 0}, oN.PreservesAt oP j₂ y) ∧
    j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∪ j₂ '' (ν₂ '' {p | p.2 = 0})ᶜ = Set.univ ∧
    j₁ '' (ν₁ '' {p | p.2 = 0})ᶜ ∩ j₂ '' (ν₂ '' {p | p.2 = 0})ᶜ = j₁ '' (ν₁ '' {p | p.2 ≠ 0}) ∧
    ∀ (k : K) (x : F), x ≠ 0 → j₁ (ν₁ (k, x)) = j₂ (ν₂ (k, EuclideanGeometry.inversion 0 1 x))

end Published2.FibreSum

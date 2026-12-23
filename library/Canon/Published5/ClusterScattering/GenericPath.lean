import Canon.Cluster.Scattering.Wall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Generic paths for path-ordered products

The path-ordered product of a scattering diagram is defined along the smooth immersed paths that end
off the walls, avoid the singular locus and are transversal to the walls that they meet.  These
conditions depend on the supports of the walls alone.  The paths that satisfy them for all rational
hyperplanes of `M_ℝ` satisfy them for the walls of every scattering diagram.

## Main definitions

* `Published5.Scattering.rationalHyperplanes`: the rational hyperplanes of `M_ℝ`.
* `Published5.Scattering.IsGeneral`: the general points of `M_ℝ`.
* `Published5.Scattering.IsGenericPath`: the generic paths for walls with given supports.
-/

open scoped ContDiff

namespace Published5.Scattering

open Cluster

variable {ι : Type*} [Fintype ι]

/-- The **rational hyperplanes** of `M_ℝ`: the hyperplanes `n ^⊥` for the non-zero `n` in `N`. -/
def rationalHyperplanes (ι : Type*) [Fintype ι] : Set (Set (ι → ℝ)) :=
  (fun n : ι → ℤ => {x | intPairing n x = 0}) '' {0}ᶜ

/-- A point `x` of `M_ℝ` is **general** when it lies on at most one rational hyperplane.

See more: ghkk-canonical-bases-cluster p.21
Convention: the coordinates of `Cluster.Wall`, so that `N = ℤ ^ ι` and `n ^⊥` is the set of the `y` with `∑ i, n i * y i = 0`; a rational hyperplane is `n ^⊥` for any non-zero `n` in `N`, in `N⁺` or not. -/
def IsGeneral (x : ι → ℝ) : Prop :=
  {𝔡 ∈ rationalHyperplanes ι | x ∈ 𝔡}.Subsingleton

/-- Let `𝒲` be the set of the supports of the walls of a scattering diagram, which are cones of
codimension one in `M_ℝ`.  A **generic path** for `𝒲` is a path along which the path-ordered product
of the diagram is defined: a smooth immersion `γ` of the interval from `0` to `1` whose end points
lie on no wall, which avoids the singular locus, that is, the relative boundaries of the walls and
the intersections of two walls that have codimension two, and which is transversal to every wall
that it meets.

See more: ghkk-canonical-bases-cluster p.20
See more: ghkk-canonical-bases-cluster p.21
Convention: the walls enter through their supports alone, so that `𝒲` may also be the set of all rational hyperplanes, for the products of every scattering diagram at once; `γ` is smooth on the whole line, and its values outside the interval from `0` to `1` do not matter; for sets other than cones of codimension one the same clauses are the default. -/
structure IsGenericPath (𝒲 : Set (Set (ι → ℝ))) (γ : ℝ → ι → ℝ) : Prop where
  /-- The path is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- The path is an immersion. -/
  deriv_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0
  /-- The initial point lies on no wall. -/
  source_notMem : ∀ 𝔡 ∈ 𝒲, γ 0 ∉ 𝔡
  /-- The final point lies on no wall. -/
  target_notMem : ∀ 𝔡 ∈ 𝒲, γ 1 ∉ 𝔡
  /-- The path avoids the relative boundaries of the walls. -/
  notMem_intrinsicFrontier : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ 𝔡 ∈ 𝒲, γ t ∉ intrinsicFrontier ℝ 𝔡
  /-- The path avoids the intersections of two walls that have codimension two. -/
  notMem_inter : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ 𝔡 ∈ 𝒲, ∀ 𝔡' ∈ 𝒲,
    Module.finrank ℝ (Submodule.span ℝ (𝔡 ∩ 𝔡')) + 2 = Fintype.card ι → γ t ∉ 𝔡 ∩ 𝔡'
  /-- The path is transversal to every wall that it meets. -/
  transversal : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ 𝔡 ∈ 𝒲, γ t ∈ 𝔡 → deriv γ t ∉ Submodule.span ℝ 𝔡

end Published5.Scattering

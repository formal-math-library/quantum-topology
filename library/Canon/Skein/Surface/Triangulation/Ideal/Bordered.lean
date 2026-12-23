import Canon.Skein.Stated.MarkedSurface
import Canon.Manifold.Orientation
import Canon.Surface.Basic

/-!
# Punctured surfaces with boundary

An oriented compact connected surface, with or without boundary, minus a finite set of punctures
that meets every boundary component, subject to the inequality `2 χ(S) < d` between the Euler
characteristic of the punctured surface `S` and the number `d` of components of its boundary.

## Main definitions

* `PuncturedSurface.carrier`: the surface with the punctures removed.
* `PuncturedBorderedSurface`: a punctured surface with boundary, oriented and connected, with
  `2 χ(S) < d`.
-/

noncomputable section

open Set unitInterval
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The set of points of a punctured surface: the compact surface `F` without its punctures, as a
subspace.

See more: bonahon-wong-quantum-traces p.4
See more: bonahon-wong-representations-I p.15
Convention: this is the point set `S` of the page alone, for every `PuncturedSurface`. The orientation that `S` inherits, and the conditions of the page (connected, `p ≥ 1`, `χ(S) < d/2`), are left out here; the oriented punctured surface with these conditions is `PuncturedBorderedSurface`. -/
def PuncturedSurface.carrier (S : PuncturedSurface 𝓝 F) : Set F := (↑S.punctures)ᶜ

variable (𝓝 F) in
/-- A punctured surface with boundary: a compact connected oriented surface `F`, whose boundary
may be empty, with a finite non-empty set of punctures that meets every boundary component, such
that `2 χ(S) < d`. Here `S` is `F` minus the punctures, so for `F` of genus `g` with `b` boundary
circles and `k` punctures in the interior `χ(S) = 2 - 2g - b - k`, and `d` is the number of
connected components of the boundary of `F` minus the punctures.

See more: bonahon-wong-quantum-traces p.4
See more: bonahon-wong-representations-I p.15
Convention: the compact surface is Hausdorff and differentiable, its orientation restricts to that of the punctured surface, and the Euler characteristic is written by the genus, the boundary circles and the interior punctures. -/
structure PuncturedBorderedSurface [IsManifold 𝓝 1 F] where
  /-- The punctures. -/
  punctures : Finset F
  /-- There is at least one puncture. -/
  punctures_nonempty : punctures.Nonempty
  /-- Every component of the boundary contains a puncture. -/
  meets_boundary : ∀ x ∈ 𝓝.boundary F, ∃ p ∈ punctures, p ∈ connectedComponentIn (𝓝.boundary F) x
  /-- `F` is a surface. -/
  finrank_eq : Module.finrank ℝ E = 2
  compactSpace : CompactSpace F
  t2Space : T2Space F
  connectedSpace : ConnectedSpace F
  /-- The orientation of the compact surface. -/
  orientation : Manifold.Orientation 𝓝 F
  /-- The inequality `2 χ(S) < d`. -/
  euler_lt : ∀ g b : ℕ, Surface.IsOfType F g b 0 →
    2 * (2 - 2 * (g : ℤ) - b - Nat.card ↥((punctures : Set F) \ 𝓝.boundary F)) <
      Nat.card (ConnectedComponents ↥(𝓝.boundary F \ (punctures : Set F)))

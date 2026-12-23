/-
The graphs and curves that the trajectories of a gradient-like field draw.
-/
import Canon.Manifold.Morse
import Canon.Published2.Morse.StableManifold

/-!
# Graphs and curves of a gradient-like field

On a three-manifold the stable manifolds of the critical points of index at most one form a graph,
around which the lower handlebody of the Heegaard splitting lies, and so do the unstable manifolds
of the critical points of index at least two for the upper handlebody. The unstable manifolds of the
points of index one and the stable manifolds of the points of index two meet the Heegaard surface in
its attaching circles. The definitions make sense in every dimension.

## Main definitions

* `Published2.Morse.lowerGraph f ξ k`: the union of the stable manifolds of the critical points of
  index at most `k`;
* `Published2.Morse.upperGraph f ξ k`: the union of the unstable manifolds of those of index at
  least `k`;
* `Published2.Morse.alphaCurve ξ S p`, `Published2.Morse.betaCurve ξ S p`: the points of the surface
  `S` that come from `p`, and those that go to `p`.
-/

open Manifold
open scoped Manifold

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **lower graph** of the function `f` and its gradient-like field `ξ`: the union of the stable
manifolds of the critical points of index at most `k`. On a three-manifold and for `k = 1` this is
the graph `Γ₀₁` with the critical points of index zero and one as vertices, the core of the lower
handlebody.

See more: jtz-naturality-mapping-class p.41
Convention: any dimension and any bound `k`; only non-degenerate critical points are meant, which the index splits into `C₀₁` and `C₂₃`. -/
def lowerGraph (f : M → ℝ) (ξ : ∀ x : M, TangentSpace I x) (k : ℕ) : Set M :=
  {x | ∃ p, IsCriticalPoint I f p ∧ morseIndexB I f p ≤ k ∧ x ∈ stableManifold ξ p}

/-- The **upper graph** of the function `f` and its gradient-like field `ξ`: the union of the
unstable manifolds of the critical points of index at least `k`. On a three-manifold and for `k = 2`
this is the graph `Γ₂₃` with the critical points of index two and three as vertices, the core of the
upper handlebody.

See more: jtz-naturality-mapping-class p.41
Convention: any dimension and any bound `k`; only non-degenerate critical points are meant, which the index splits into `C₀₁` and `C₂₃`. -/
def upperGraph (f : M → ℝ) (ξ : ∀ x : M, TangentSpace I x) (k : ℕ) : Set M :=
  {x | ∃ p, IsCriticalPoint I f p ∧ k ≤ morseIndexB I f p ∧ x ∈ unstableManifold ξ p}

/-- The **`α`-curve** on the surface `S` of the critical point `p` of index one: the points of `S`
at which trajectories of the gradient-like field `ξ` that come from `p` cross the surface.

See more: jtz-naturality-mapping-class p.45 ; ozsvath-szabo-holomorphic-disks p.5
Convention: `S` and `p` may be any; a circle for a surface that separates the critical points of index at most one from the others. -/
def alphaCurve (ξ : ∀ x : M, TangentSpace I x) (S : Set M) (p : M) : Set M :=
  unstableManifold ξ p ∩ S

/-- The **`β`-curve** on the surface `S` of the critical point `p` of index two: the points of `S`
at which trajectories of the gradient-like field `ξ` that go to `p` cross the surface.

See more: jtz-naturality-mapping-class p.45 ; ozsvath-szabo-holomorphic-disks p.5
Convention: `S` and `p` may be any; a circle for a surface that separates the critical points of index at most one from the others. -/
def betaCurve (ξ : ∀ x : M, TangentSpace I x) (S : Set M) (p : M) : Set M :=
  stableManifold ξ p ∩ S

end Published2.Morse

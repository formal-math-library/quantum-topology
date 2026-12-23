/-
Small Hamiltonian translates of circles on a surface.
-/
import Canon.Published2.DehnTwist.Band

/-!
# Hamiltonian translates

A circle on a surface with an area form has an annular neighbourhood with an angle `θ` and a height
`τ` as coordinates in which the area form is `dθ ∧ dτ`.  The Hamiltonian flow of a function `f` of
the angle moves the point `(θ, τ)` to `(θ, τ + t f'(θ))`.  So the circles near the given one that
are images of it under a Hamiltonian isotopy are the graphs of derivatives of functions on the
circle.

## Main definitions

* `Published2.IsHamiltonianTranslate avoid c c'`: the circle `c'` is a small Hamiltonian translate
  of the circle `c` off the set `avoid`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The circle `c'` on the surface `S` is a *small Hamiltonian translate* of the circle `c`, off the
set `avoid`: some annular neighbourhood of `c`, which misses `avoid`, has an angle `θ` and a height
`τ` between `0` and `1` as coordinates such that `c` is the circle `τ = 1/2` and `c'` is the graph
`τ = 1/2 + f'(θ)`, where `f` is a smooth function on the circle.

See more: standard notion (in a Weinstein neighbourhood of a Lagrangian submanifold its small Hamiltonian translates are the graphs of the differentials of functions)
Convention: the area form may be any that is `dθ ∧ dτ` in the coordinates; the circles are compared as sets of points. -/
def IsHamiltonianTranslate (avoid : Set S) (c c' : Circle → S) : Prop :=
  ∃ (B : DehnTwist.AnnularBand 𝓘(ℝ, ℂ) S) (f : Circle → ℝ)
    (h : ∀ θ : ℝ, 1 / 2 + deriv (f ∘ Circle.exp) θ ∈ Icc (0 : ℝ) 1),
    Disjoint (range B) avoid ∧ range B.core = range c ∧ ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f ∧
      range c' = range fun θ : ℝ => B (Circle.exp θ, ⟨1 / 2 + deriv (f ∘ Circle.exp) θ, h θ⟩)

end Published2

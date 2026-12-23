/-
Strip-like ends of a surface with boundary, and families of structures that approach a path there.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Strip-like ends

In Floer theory one counts holomorphic maps from a surface with boundary that is punctured at some
points of its boundary, for example from a disk without three points of the circle.  Near a
puncture the surface looks like half of the strip `[0, 1] × ℝ`.  A *strip-like end* is a choice of
holomorphic coordinates `s + i t` of this kind.  The structures on the target that enter the
equation vary over the surface, and along the end they are to approach a path that depends on `s`
alone.

## Main definitions

* `Published2.StripLikeEnd.IsStripLikeEnd σ D ζ ε`: the map `ε` of a half strip is a strip-like
  end of the surface `D` at the puncture `ζ`.
* `Published2.StripLikeEnd.IsAsymptoticTo σ ε J J₀`: along the end `ε` the family `J` over the
  surface approaches the path `J₀`.
-/

open Filter Set Topology

open scoped Manifold ContDiff

namespace Published2.StripLikeEnd

/-- The half strip `[0, 1] × [0, ∞)` if `σ = 1`, and `[0, 1] × (-∞, 0]` if `σ = -1`, as a set of
complex numbers `s + i t`. -/
def halfStrip (σ : ℤˣ) : Set ℂ :=
  {z | z.re ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ ((σ : ℤ) : ℝ) * z.im}

variable {M : Type*}

/-- Let `D` be a surface with boundary in a Riemann surface `M`, and `ζ` a puncture of `D`, a point
of `M` that is missing from it, for example a point of the unit circle and the closed unit disk
without some points of the circle.  The map `ε` of the half strip `[0, 1] × [0, ∞)`, or
`[0, 1] × (-∞, 0]` if `σ = -1`, is a *strip-like end* of `D` at `ζ`: it is a proper holomorphic
embedding into `D` for which the lines `s = 0` and `s = 1`, and nothing else, go to the boundary of
`D`, and `ε (s + i t)` tends to `ζ` as `t` goes to `∞` or `-∞`.

See more: abouzaid-smith-khovanov-homology-floer p.16
Convention: the strip has width one in the direction of `s`, and time is `t`; an embedding is an injective map, proper because its end goes to the puncture; the values of `ε` off the half strip do not count, and `D` may be any subset. -/
structure IsStripLikeEnd [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] (σ : ℤˣ)
    (D : Set M) (ζ : M) (ε : ℂ → M) : Prop where
  /-- The puncture is missing from the surface. -/
  notMem : ζ ∉ D
  /-- The map is holomorphic, up to the edges of the half strip. -/
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ε (halfStrip σ)
  /-- It is injective. -/
  injOn : InjOn ε (halfStrip σ)
  /-- Its values lie in the surface. -/
  mapsTo : MapsTo ε (halfStrip σ) D
  /-- Exactly the lines `s = 0` and `s = 1` go to the boundary. -/
  mem_frontier_iff : ∀ z ∈ halfStrip σ, ε z ∈ frontier D ↔ z.re = 0 ∨ z.re = 1
  /-- The end of the half strip goes to the puncture. -/
  tendsto : Tendsto ε (comap (fun z => ((σ : ℤ) : ℝ) * z.im) atTop ⊓ 𝓟 (halfStrip σ)) (𝓝 ζ)

/-- The family `J` of structures, one for each point of the surface, is *asymptotic to the path*
`J₀` along the end `ε`: the structure at `ε (s + i t)` tends to `J₀ s`, uniformly in `s`, as `t`
goes to `∞`, or to `-∞` if `σ = -1`.

See more: standard textbooks
Convention: the structures are the points of any topological space, for example almost complex structures with the smooth topology; uniform means that `s` may vary in the limit, as for uniform convergence on `[0, 1]` to a continuous path. -/
def IsAsymptoticTo {𝒥 : Type*} [TopologicalSpace 𝒥] (σ : ℤˣ) (ε : ℂ → M) (J : M → 𝒥)
    (J₀ : ℝ → 𝒥) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℝ × ℝ => J (ε (p.1 + ((σ : ℤ) : ℝ) * p.2 * Complex.I)))
    (𝓝[Icc 0 1] s ×ˢ atTop) (𝓝 (J₀ s))

end Published2.StripLikeEnd

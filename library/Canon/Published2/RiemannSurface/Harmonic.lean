import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Harmonic and subharmonic functions on a Riemann surface

A real function on a Riemann surface is harmonic where it is so in the charts.  A continuous
function is subharmonic if it stays below every harmonic function that is at least as large on the
boundary.

## Main definitions

* `Published2.RiemannSurface.IsHarmonicOn u S`: the function `u` is harmonic on `S`.
* `Published2.RiemannSurface.IsSubharmonicOn u U`: the function `u` is subharmonic on `U`.
-/

open Set InnerProductSpace TopologicalSpace

namespace Published2.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The real function `u` on a Riemann surface is **harmonic on** the set `S`: at each point `x` of
`S` it is, read in the chart at `x`, harmonic near the image of `x`, that is, twice continuously
differentiable with `u_xx + u_yy = 0`.

See more: Carne, Complex analysis / Riemann surfaces notes (2007), Chapter 7: Constructing harmonic
functions, Section 7.1, Propositions 7.1.1-7.1.3; Wilton, Riemann Surfaces, Definition 5.8 -/
def IsHarmonicOn [RiemannSurface X] (u : X → ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- The real function `u` is **subharmonic** on the open subset `U` of a Riemann surface: it is
continuous on `U`, and it lies below harmonic functions in the sense of Perron.  In detail, let `V`
be a subdomain whose closure is compact and contained in `U`, with a non-empty boundary, and let `h`
be continuous on the closure of `V` and harmonic on `V`.  If `u ≤ h` on the boundary of `V`, then
`u ≤ h` on `V`.

See more: Carne, Complex analysis / Riemann surfaces notes (2007), Chapter 7: Constructing harmonic
functions, Section 7.1, Propositions 7.1.1-7.1.3; Wilton, Riemann Surfaces, Definition 5.8
Convention: subharmonic functions are real-valued and continuous here; other authors allow upper semicontinuous functions that may take the value `-∞`. -/
def IsSubharmonicOn [RiemannSurface X] (u : X → ℝ) (U : Opens X) : Prop :=
  ContinuousOn u U ∧
    ∀ V : Set X, IsOpen V → IsConnected V → IsCompact (closure V) → closure V ⊆ U →
      (frontier V).Nonempty → ∀ h : X → ℝ, ContinuousOn h (closure V) → IsHarmonicOn h V →
        (∀ x ∈ frontier V, u x ≤ h x) → ∀ x ∈ V, u x ≤ h x

end Published2.RiemannSurface

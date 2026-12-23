/-
Twists of the representations of a surface group along a simple loop.
-/
import Canon.SU2Rep.TraceCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Twists of representations along a simple loop

A flat bundle on a surface can be cut open along a simple loop `α` and glued again with an
automorphism that commutes with the holonomy along `α`.  For the representations of the fundamental
group this is a change that leaves them as they are on the pieces of the cut surface.  With a
one-parameter group of automorphisms one gets Goldman's twist flows.  For the group `SU(2)` there is
one with a period that is the same for all representations, a circle action, and it goes with the
angle of the holonomy along `α`.

## Main definitions

* `Published2.GoldmanTwist.IsTwist A β ζ φ φ'`: the twist along a loop that does not separate the
  surface.
* `Published2.GoldmanTwist.IsSeparatingTwist A B ζ φ φ'`: the twist along a separating loop.
* `Published2.GoldmanTwist.angle γ`: the angle of the holonomy of `SU(2)`-representations at `γ`.
* `Published2.GoldmanTwist.IsCircleElement t h r`: the element `r` of `SU(2)` with which the circle
  action glues when the holonomy is `h`.
-/

open Matrix SU2Rep

noncomputable section

namespace Published2.GoldmanTwist

variable {π G : Type*} [Group π] [Group G]

/-- The representation `φ'` is the **twist** by `ζ` of the representation `φ` of the fundamental
group `π` of a surface, along a simple loop that does not separate the surface.  Here `A` is the
group of the surface cut open along the loop, a subgroup of `π`, and `β` is a loop that crosses the
given one once.  The representations agree on `A`, and `φ' β = φ β * ζ`.

See more: goldman-invariant-functions p.25
See more: standard textbooks
Convention: any group `π` with a subgroup `A` and an element `β`; one time of the flow, with `ζ` for the value of the path `ζ_t(φ)`. That `ζ` commutes with the value of `φ` at the loop is a consequence. -/
def IsTwist (A : Subgroup π) (β : π) (ζ : G) (φ φ' : π →* G) : Prop :=
  (∀ y ∈ A, φ' y = φ y) ∧ φ' β = φ β * ζ

/-- The representation `φ'` is the **twist** by `ζ` of the representation `φ` of the fundamental
group `π` of a surface, along a simple loop that separates the surface.  Here `A` and `B` are the
groups of the two pieces.  The representations agree on `A`, and on `B` they are conjugate by `ζ`.

See more: goldman-invariant-functions p.25
See more: standard textbooks
Convention: any group `π` with two subgroups `A` and `B`; one time of the flow, with `ζ` for the value of the path `ζ_t(φ)`. That `ζ` commutes with the value of `φ` at the loop is a consequence. -/
def IsSeparatingTwist (A B : Subgroup π) (ζ : G) (φ φ' : π →* G) : Prop :=
  (∀ y ∈ A, φ' y = φ y) ∧ ∀ y ∈ B, φ' y = ζ * φ y * ζ⁻¹

/-- The **angle** `arccos (tr ρ(γ) / 2)`, between `0` and `π`, of the holonomy at `γ` of a class of
representations `ρ` of `π` in `SU(2)`.

See more: charles-marche-multicurves p.10
Convention: a function on the classes of representations; `γ` is any element of the group, for a simple curve on a surface any element that represents it. -/
def angle (γ : π) (x : RepSpace π) : ℝ :=
  Real.arccos (RepSpace.trace γ x / 2)

/-- The element `r` of `SU(2)` is the automorphism with which the circle action glues at the time
`t` when the holonomy along the curve is `h`, not central.  With the eigenvalues `exp (± i a)` of
`h`, where `0 < a < π`, it multiplies the eigenvectors of `h` by `exp (± 2 π i t)`.

See more: charles-marche-multicurves p.11
Convention: `h` and `r` are read in a fibre over the curve, as elements of `SU(2)`. -/
def IsCircleElement (t : ℝ) (h r : specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) ∧ ∀ (s : ℤˣ) (v : Fin 2 → ℂ),
    h.1 *ᵥ v = Complex.exp (s * Real.arccos (h.1.trace.re / 2) * Complex.I) • v →
      r.1 *ᵥ v = Complex.exp (s * (2 * Real.pi * t) * Complex.I) • v

end Published2.GoldmanTwist

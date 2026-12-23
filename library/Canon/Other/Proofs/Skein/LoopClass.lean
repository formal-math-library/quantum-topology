import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The elements of the fundamental group that a free loop represents

A closed curve determines a conjugacy class in the fundamental group at any base point of its
path component.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The element `g` of the fundamental group at `x₀` is represented by the closed curve
`γ : ℝ → X`, of period one: it is the class of a path from `x₀` to the start of the curve,
followed by the curve over one period and by the same path back.

If the curve lies in the path component of `x₀` these elements form one conjugacy class, and a curve
homotopic to it through closed curves represents the same ones.


-/
def LoopRepresents (γ : ℝ → X) (g : FundamentalGroup X x₀) : Prop :=
  ∃ (ℓ : Path (γ 0) (γ 0)) (p : Path x₀ (γ 0)),
    (∀ t : I, ℓ t = γ t) ∧ g = FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm))

end Canon

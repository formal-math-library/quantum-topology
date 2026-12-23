/-
The sum of the translates of a function with values in a representation.
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Sums of translates

A function on a space on which a group acts, with values in a representation of the group, is made
equivariant by summing its translates. These sums are the Poincaré series of the theory of
automorphic functions.

* `Published3.translateSum ρ f`: the function `x ↦ ∑ ρ(γ) f(γ⁻¹ x)`.
-/

namespace Published3

/-- The **sum of the translates** of a function `f` on a set `X` on which the group `G` acts, with
values in a representation `ρ` of `G` (a vector-valued Poincaré series): the function
`x ↦ ∑ ρ(γ) f(γ⁻¹ x)`, the sum over all elements `γ` of `G`. Where it converges it is equivariant.

See more: standard notion (Poincaré series with values in a representation)
Convention: the sum is over the whole group and unconditional, and zero where it does not converge. -/
noncomputable def translateSum {k G V X : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] [TopologicalSpace V] [MulAction G X] (ρ : Representation k G V) (f : X → V)
    (x : X) : V :=
  ∑' γ, ρ γ (f (γ⁻¹ • x))

end Published3

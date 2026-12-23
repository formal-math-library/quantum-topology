/-
Invariant means on groups, and amenable groups.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Invariant means

An invariant mean on a discrete group assigns an average to every bounded function on it, in such
a way that translating a function does not change its average. A group with an invariant mean is
amenable.

## Main definitions

* `Published2.IsInvariantMean`: a linear functional on the bounded functions on a group is an
  invariant mean.
* `Published2.IsAmenable`: a group has an invariant mean.
-/

open scoped ENNReal lp ComplexOrder

namespace Published2

/-- The linear functional `m` on the bounded complex functions on the discrete group `Γ` is an
*invariant mean*: it is nonnegative on nonnegative functions, its value at the constant function
`1` is `1`, and its value at a function `f` is its value at each translate `x ↦ f (g * x)` of `f`.

See more: banica-principles-operator-algebras p.282
Convention: the translations are those by left multiplication; composing the functions with the inverse exchanges the left-invariant means and the right-invariant ones. -/
structure IsInvariantMean {Γ : Type*} [Group Γ] (m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ) : Prop where
  /-- The mean of a nonnegative function is nonnegative. -/
  nonneg : ∀ f : ℓ^∞(Γ, ℂ), (∀ x, 0 ≤ f x) → 0 ≤ m f
  /-- The mean of the constant function `1` is `1`. -/
  map_one : m 1 = 1
  /-- A function and its translates have the same mean. -/
  map_translate : ∀ (g : Γ) (f f' : ℓ^∞(Γ, ℂ)), (∀ x, f' x = f (g * x)) → m f' = m f

/-- A discrete group is *amenable* if it admits an invariant mean.

See more: banica-principles-operator-algebras p.282 -/
def IsAmenable (Γ : Type*) [Group Γ] : Prop :=
  ∃ m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ, IsInvariantMean m

end Published2

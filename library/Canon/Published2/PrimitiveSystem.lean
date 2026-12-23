/-
Holomorphic one-forms on Riemann surfaces given by local primitives.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Systems of local primitives

A holomorphic one-form on a Riemann surface has a primitive near every point, unique up to a
constant. So the form is given by holomorphic functions on the sets of an open cover whose
differences are locally constant, as `dz / z` is by the branches of the logarithm.

## Main definitions

* `Published2.PrimitiveSystem.IsPrimitiveSystem U F`: the functions `F i` on the sets `U i` are the
  local primitives of one holomorphic one-form.
-/

open scoped Manifold Topology

namespace Published2.PrimitiveSystem

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The functions `F i` on the sets `U i` form a *system of local primitives of a holomorphic
one-form* on the Riemann surface `X`: the sets are open and cover `X`, every `F i` is holomorphic on
`U i`, and on the common part of `U i` and `U j` the difference of `F i` and `F j` is locally
constant.

The last condition says that the differentials of the functions agree wherever two of them are
given, so together they are one holomorphic one-form on `X`; and every holomorphic one-form arises
so.

See more: standard textbooks
Convention: the form is the one with `ω = dF i` on `U i`; the values of `F i` off `U i` do not matter; systems that differ by locally constant functions give the same form. -/
structure IsPrimitiveSystem [RiemannSurface X] {ι : Type*} (U : ι → Set X) (F : ι → X → ℂ) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The sets cover the surface. -/
  iUnion_eq : ⋃ i, U i = Set.univ
  /-- The functions are holomorphic. -/
  mdifferentiableOn : ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F i) (U i)
  /-- The differences are locally constant. -/
  eventually_sub_eq : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, F i y - F j y = F i x - F j x

end Published2.PrimitiveSystem

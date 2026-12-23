/-
The hard Lefschetz property of an operator on a graded vector space.
-/
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Set.Function

/-!
# Hard Lefschetz

An operator of degree two on a graded vector space `H` has the hard Lefschetz property when its
powers are isomorphisms between the parts of opposite degrees.

## Main definitions

* `Published3.IsHardLefschetz H L`: the operator `L` has the hard Lefschetz property for the parts
  `H i`.
-/

namespace Published3

/-- The hard Lefschetz property of an operator `L` on a vector space with the parts `H i` of degree
`i`: it has degree two, and for every `i ≥ 0` its power `L ^ i` is an isomorphism from the part of
degree `-i` to the part of degree `i`.

See more: elias-williamson-hodge-soergel p.12
See more: elias-williamson-hodge-soergel p.11
Convention: the parts may be any submodules of any module; the source's space is real, of finite dimension and the direct sum of its parts, and has a form for which `L` is symmetric. -/
structure IsHardLefschetz {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (H : ℤ → Submodule k V) (L : Module.End k V) : Prop where
  /-- The operator raises the degree by two. -/
  mem : ∀ i, ∀ v ∈ H i, L v ∈ H (i + 2)
  /-- The power `L ^ i` is an isomorphism from degree `-i` to degree `i`. -/
  bijOn : ∀ i : ℕ, Set.BijOn ⇑(L ^ i) (H (-i)) (H i)

end Published3

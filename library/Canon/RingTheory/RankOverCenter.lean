/-
The rank of a ring over its centre.
-/
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rank of a ring over its centre

For a ring `R` with centre `Z`, the rank of `R` over `Z` is the dimension of `Q ⊗[Z] R` over the
ring of fractions `Q` of `Z` (a field when `Z` is a domain, as happens for prime rings).
-/

open scoped TensorProduct

/-- The rank of a ring `R` over its centre `Z`: the rank of the `Q`-module `Q ⊗[Z] R`, where `Q` is
the localisation of `Z` at its non-zero-divisors; when `Z` is an integral domain `Q` is its field
of fractions and this is the dimension of the `Q`-vector space `Q ⊗[Z] R`.  It is a cardinal.

See more: fkl-unicity p.2
Convention: when the centre is not an integral domain, the total ring of fractions takes the place of the field of fractions -/
noncomputable def Ring.rankOverCenterB (R : Type*) [Ring R] : Cardinal :=
  Module.rank (FractionRing (Subring.center R)) (FractionRing (Subring.center R) ⊗[Subring.center R] R)

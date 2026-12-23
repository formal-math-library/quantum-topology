/-
The order of the antipode of a finite-dimensional Hopf algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite order of the antipode

Radford's theorem: in a finite-dimensional Hopf algebra over a field the antipode has finite
order under composition, dividing four times the dimension.
-/

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Radford's theorem**: the antipode `S` of a finite-dimensional Hopf algebra `H` over a field
has finite order, and this order divides `4 * dim H`: some positive iterate `S^[n]` with `n`
dividing four times the dimension is the identity of `H`.

Catalogue: qt-thm-w-finite-order-of-the-antipode-radford

First proved or stated (we believe): Larson (1971), Characters of Hopf algebras [finite order, unimodular case]; Radford (1976), The order of the antipode of a finite dimensional Hopf algebra is finite [finite order, general case]; Nichols, Zoeller (1989), A Hopf algebra freeness theorem [freeness, used for divisibility].
See more: egno-tensor-categories p.232 -/
theorem exists_antipode_iterate_eq_id :
    ∃ n : ℕ, 0 < n ∧ n ∣ 4 * Module.finrank k H ∧ (antipode k : H →ₗ[k] H)^[n] = id := sorry

end HopfAlgebra

import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The periodicity objects of the weight modules

With `r' = r` for odd and `r' = r / 2` for even `r`, the one-dimensional modules of weight
`2 k r'` realise the group `ℤ` in the component of degree `0`.
-/

noncomputable section

open CategoryTheory

namespace Canon.UnrolledWeightModule

variable (r : ℕ) [r.AtLeastTwo]

/-- The functor `k ↦ σ^k = ℂ^H_(2kr')` from the discrete category of the integers, where `r' = r`
for odd `r` and `r' = r / 2` for even `r`.


-/
def periodicity : Discrete ℤ ⥤ UnrolledWeightModule r :=
  Discrete.functor fun k => lineModule r (if Even r then k else 2 * k)

end Canon.UnrolledWeightModule

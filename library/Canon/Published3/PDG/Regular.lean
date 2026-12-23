import Canon.Algebra.PDG.Module

/-!
# The regular module of a p-DG algebra

A p-DG algebra is a left p-DG module over itself.

## Main definitions

* `Published3.PDG.regular A`: the p-DG algebra `A` as a p-DG module over itself.
-/

noncomputable section

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The **regular module** of a p-DG algebra `A`: the algebra `A` as a left p-DG module over itself,
with its own grading and differential.  It is free on the element `1` of degree zero.

See more: khovanov-qi-approach-categorification-some p.18 -/
abbrev regular (A : PDG.Alg k p δ) : PDG.Mod A where
  carrier := A.carrier
  grading := A.grading
  d := A.d
  isInternal := A.isPDGAlgebra.isInternal
  smul_mem _ _ _ _ ha hb := A.isPDGAlgebra.graded.mul_mem ha hb
  map_mem := A.isPDGAlgebra.map_mem
  leibniz := A.isPDGAlgebra.leibniz
  pow_eq_zero := A.isPDGAlgebra.pow_eq_zero

end Published3.PDG

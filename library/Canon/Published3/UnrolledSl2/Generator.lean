/-
The generators of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-!
# The generators of the restricted unrolled quantum group of `sl(2)`

## Main definitions

* `Published3.UnrolledSl2.generator r g`: the generator `E`, `F`, `K`, `K⁻¹` or `H` of the
  restricted unrolled quantum group of `sl(2)` at `q = exp (π i / r)`.
-/

open QuantumSl2

namespace Published3

namespace UnrolledSl2

/-- The generators `E`, `F`, `K`, `K⁻¹` and `H` of the restricted unrolled quantum group of `sl(2)`
at `q = exp (π i / r)`, as elements of the algebra that they present: `generator r g` is the
generator with the letter `g`.

See more: costantino-geer-patureau-surgery-non-semisimple p.37
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: for `r = 0`, outside the source's range, the algebra is the zero ring, and for `r = 1` the generators `E` and `F` are `0`. -/
noncomputable def generator (r : ℕ) (g : GeneratorH) : Restricted ℂ (qRootUnit r) r :=
  Restricted.gen g

end UnrolledSl2

end Published3

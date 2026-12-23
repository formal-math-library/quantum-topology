import Canon.Lemmas.NilHecke.StrandRep

/-!
# Inclusions of nilHecke algebras

Two diagrams side by side are one diagram on all strands.

## Main definitions

* `Published2.NilHecke.strandInclusion k n m`: the inclusion `NH_n ⊗ NH_m → NH_{n+m}` that puts a
  diagram on `n` strands on the left of one on `m` strands.
-/

noncomputable section

open NilHecke

open scoped TensorProduct

namespace Published2.NilHecke

/-- The **inclusion of nilHecke algebras** `NH_n ⊗ NH_m → NH_{n+m}`, which takes `x ⊗ y` to the
diagram with `x` on the first `n` strands and `y` on the last `m` strands: the dot `x_i` and the
crossing `δ_j` of the first factor go to `x_i` and `δ_j`, those of the second to `x_{n+i}` and
`δ_{n+j}`.

See more: khovanov-qi-approach-categorification-some p.51
See more: khovanov-lauda-i p.31 -/
def strandInclusion (k : Type*) [CommSemiring k] (n m : ℕ) :
    StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k] StrandAlgebra k (n + m) :=
  Algebra.TensorProduct.lift (strandShift k n (n + m) 0 (by omega))
    (strandShift k m (n + m) n le_rfl) (commute_strandShift k n m)

end Published2.NilHecke

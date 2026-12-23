/-
The comultiplication of the algebra of horizontal chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Horizontal
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The comultiplication of horizontal chord diagrams

The chords of a horizontal chord diagram can be distributed into two classes in all ways.  The sum
of the tensors of the two diagrams that they form is the comultiplication of the algebra `A_h(n)` of
horizontal chord diagrams; it corresponds to the comultiplication of the enveloping algebra of the
Drinfeld–Kohno Lie algebra.

## Main definition

* `Published3.horizontalComul R n`: the comultiplication of `A_h(n)`.
-/

noncomputable section

open ChordDiagram TensorProduct

namespace Published3

/-- The **comultiplication** `δ : A_h(n) → A_h(n) ⊗ A_h(n)` of the algebra of horizontal chord
diagrams on `n` strands: the map of algebras that sends every diagram `u` with a single chord to
`u ⊗ 1 + 1 ⊗ u`.  So a diagram goes to the sum, over all ways to distribute its chords into two
classes, of the tensor of the diagrams that the two classes form.

See more: standard textbooks -/
def horizontalComul (R : Type*) [CommRing R] (n : ℕ) :
    HorizontalAlgebra R n →ₐ[R] HorizontalAlgebra R n ⊗[R] HorizontalAlgebra R n :=
  HorizontalAlgebra.liftAdd Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    fun x y => by
      rw [Commute, SemiconjBy, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

end Published3

end

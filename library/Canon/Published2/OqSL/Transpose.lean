/-
The transposition of the quantum coordinate ring of the special linear group.
-/
import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.QuantumGroup.OqSL

/-!
# The transposition of `O_q(SL_n)`

The transpose of a quantum matrix is again a quantum matrix, with the same quantum determinant. So
the generators of the quantum coordinate ring of `SL_n` can be transposed.

## Main definitions

* `Published2.OqSL.transpose R q n`: the transposition, an automorphism of algebras.
-/

universe u

namespace Published2.OqSL

open QuantumGroup QuantumGroup.OqSL

/-- The *transposition* of the quantum coordinate ring `O_q(SL_n)`: the automorphism of algebras
that sends the generator `x i j` to `x j i`. It is an involution.

See more: standard textbooks -/
noncomputable def transpose (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) :
    (OqSL R q n).1 ≃ₐ[R] (OqSL R q n).1 :=
  let τ : (OqSL R q n).1 →ₐ[R] (OqSL R q n).1 := lift (fun i j => x j i)
    (rel_iff.2 ⟨isQMatrix_x.transpose, (qdet_transpose isQMatrix_x).trans qdet_x⟩)
  have h : τ.comp τ = AlgHom.id R _ := hom_ext fun i j => by simp [τ]
  .ofAlgHom τ τ h h

end Published2.OqSL

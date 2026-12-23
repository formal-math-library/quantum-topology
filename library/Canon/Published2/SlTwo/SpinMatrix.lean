/-
The matrices of a basis of `su(2)` in each irreducible representation.
-/
import Canon.Published2.SlTwo.Irreducible
import Canon.SU2Rep.TraceForm

/-!
# The Lie algebra `su(2)` in its irreducible representations

The Lie algebra `su(2)` has the basis `i σ_a / 2`, with the Pauli matrices `σ_a`.  It acts in the
irreducible representation of `sl(2)` with each highest weight `n`, by three matrices of size
`n + 1`.

## Main definitions

* `Published2.SlTwo.suTwoMatrix n a`: the matrix of `i σ_a / 2` in the representation with the
  highest weight `n`.
-/

namespace Published2.SlTwo

/-- The matrix by which the element `i σ_a / 2` of the Lie algebra `su(2)` acts in the **irreducible
representation** with the highest weight `n`, of dimension `n + 1`, with the Pauli matrix `σ_a`.

See more: standard textbooks
Convention: the basis is that of `irreducible`, eigenvectors of `σ_z` with the highest weight first, orthogonal but not of length one; `a` counts x, y, z from 0. The spin matrices of physics are the Hermitian matrices of `σ_a / 2` in the normalised basis. -/
noncomputable def suTwoMatrix (n : ℕ) (a : Fin 3) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (Complex.I / 2) • irreducible n ⟨SU2Rep.pauliMatrix a, by
    fin_cases a <;> simp [LieAlgebra.SpecialLinear.sl, SU2Rep.pauliMatrix, Matrix.trace_fin_two]⟩

end Published2.SlTwo

/-
The dual of a linear code, and check matrices of mutually dual codes.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Dual codes

A linear code of length `n` over a field `F` is a linear subspace of `F ^ n`. A matrix `H` with `n`
columns is a check matrix of the code `ker H` of the words `v` with `H v = 0`.

## Main definitions

* `Published.Coding.dualCode`: the dual of a linear code.
* `Published.Coding.IsDualCheckPair`: two matrices are check matrices of mutually dual codes.
-/

namespace Published.Coding

variable {F ι m k : Type*} [Field F] [Fintype ι]

/-- The *dual code* of a linear code `C`: the words `v` with `∑ i, u i * v i = 0` for all words `u`
of `C`.

See more: standard textbooks -/
def dualCode (C : Submodule F (ι → F)) : Submodule F (ι → F) :=
  C.orthogonalBilin (dotProductBilin F F)

/-- Two matrices `H` and `K` with columns indexed by the same set are *check matrices of mutually
dual codes* if the code with the check matrix `K` is the dual of the code with the check matrix `H`.
Then the rows of each matrix span the code of which the other one is a check matrix, so that each is
a generator matrix of that code when its rows are linearly independent.

See more: standard textbooks
Convention: the rows of a check matrix need not be linearly independent. -/
def IsDualCheckPair (H : Matrix m ι F) (K : Matrix k ι F) : Prop :=
  LinearMap.ker K.mulVecLin = dualCode (LinearMap.ker H.mulVecLin)

end Published.Coding

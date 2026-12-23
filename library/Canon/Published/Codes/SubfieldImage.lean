import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The image of a code over a subfield

Let `F` be a finite extension of a field `K`. A vector over `F` becomes a longer vector over `K`
when each entry is replaced by its coordinates in a basis of `F`, and so a linear code over `F`
becomes a linear code over `K`. For the field with two elements this is the binary image of the
code. A generator matrix or check matrix of the code is expanded in the same way: each entry is
replaced by the matrix of the multiplication by it.

## Main definitions

* `Published.Codes.subfieldVector c x`: the image over `K` of a vector `x` over `F`.
* `Published.Codes.subfieldMatrix b c H`: the image over `K` of a matrix `H` over `F`.
-/

namespace Published.Codes

variable {K F ι κ m n : Type*} [Field K] [Field F] [Algebra K F]

/-- The image over the field `K` of a vector `x` over the extension `F`, in a basis `c` of `F`:
every entry of `x` is replaced by its coordinates.

Original citation: MacWilliams, Sloane, The Theory of Error-Correcting Codes.
See more: Berger, Gueye, Klamti, Generalized subspace subcodes with application in cryptology,
arXiv:1704.07882, §II.E, Definition 5 and Proposition 3 -/
noncomputable def subfieldVector (c : Module.Basis κ K F) (x : n → F) : n × κ → K :=
  fun s => c.repr (x s.1) s.2

/-- The image over the field `K` of a matrix `H` over the extension `F`, in bases `b` and `c` of
`F`: every entry `h` of `H` is replaced by the matrix of the multiplication `x ↦ h * x`, for the
coordinates of `x` in the basis `c` and those of `h * x` in the basis `b`. If `b` is the dual basis
of `b'` for the trace form, then the entries of this block are the traces of `b' i * h * c j`.

Original citation: MacWilliams, Sloane, The Theory of Error-Correcting Codes.
See more: Berger, Gueye, Klamti, Generalized subspace subcodes with application in cryptology,
arXiv:1704.07882, §II.E, Definition 5 and Proposition 3 -/
noncomputable def subfieldMatrix (b : Module.Basis ι K F) (c : Module.Basis κ K F)
    (H : Matrix m n F) : Matrix (m × ι) (n × κ) K :=
  .of fun r s => b.repr (H r.1 s.1 * c s.2) r.2

end Published.Codes

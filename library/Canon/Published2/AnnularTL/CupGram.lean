/-
The Gram matrix of the cups around a lowest weight vector.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The Gram matrix of the cups

One step above a lowest weight vector an irreducible module over the annular Temperley–Lieb tangles
is spanned by the vectors that a single cup around the lowest weight vector gives.  Their inner
products are those of neighbours on a circle, twisted by the rotation eigenvalue.

## Main definition

* `Published2.AnnularTL.cupGram k δ ω`: the Gram matrix of these vectors.
-/

namespace Published2.AnnularTL

/-- The **Gram matrix of the cups** around a lowest weight vector `ψ` of length one, of weight `k`
and rotation eigenvalue `ω`, in a Hilbert module over the annular Temperley–Lieb tangles with loop
value `δ`.  A cup can be put around `ψ` at `2 k + 2` places; the entries are the inner products of
the vectors so obtained, divided by `δ`, the square of their length.  So the diagonal is `1`, two
neighbouring places give `δ⁻¹`, the last and the first place give `ω δ⁻¹`, since the rotation comes
in between, the first and the last one its conjugate, and all other entries are zero.

See more: jones-annular-structure-subfactors p.16
Convention: inner products are linear in the second variable. -/
noncomputable def cupGram (k : ℕ+) (δ : ℝ) (ω : ℂ) :
    Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℂ :=
  let next : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) ℂ := .of fun i j =>
    if (i : ℕ) + 1 = j then 1 else if (i : ℕ) = 2 * k + 1 ∧ (j : ℕ) = 0 then ω else 0
  1 + (δ : ℂ)⁻¹ • (next + next.conjTranspose)

end Published2.AnnularTL

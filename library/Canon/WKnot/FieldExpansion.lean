import Canon.WKnot.Expansion
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The expansion of a Gauss diagram over a field of characteristic zero

The expansion `Z` of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*,
Section 3.5, for Gauss diagrams on a long line and with coefficients in any field `K` of
characteristic zero: every signed arrow is replaced by the exponential series of parallel
arrows. The space `𝒜ˢʷ(↑)` with coefficients in `K` is the base change `K ⊗[ℚ] WKnot.ArrowSpace`
of the rational space, and the series `Z(D)` is given by its parts of each degree.
`ArrowExpansion.ofGaussDiagram K D m` is the part of degree `m`; for `K = ℚ` it is the term of
degree `m` of `WKnot.LongGaussDiagram.expansion`.
-/

namespace ArrowExpansion

open WKnot TensorProduct

/-- The part of degree `m` of the **expansion** `Z(D)` of a Gauss diagram `D` on a long line,
with coefficients in a field `K` of characteristic zero. In `Z(D)` every arrow `a` of `D`, of
sign `ε a`, becomes the series `∑ (ε a) ^ j / j! · a ^ j`, where `a ^ j` stands for `j` arrows
parallel to `a` and without signs. So the part of degree `m` is the sum, over all the ways of
giving a number `k a` to every arrow `a` of `D` with total `m`, of the arrow diagram with
`k a` parallel arrows in the place of each `a`, with the coefficient `∏ (ε a) ^ k a / (k a)!`.
It is an element of the space `𝒜ˢʷ(↑)` of arrow diagrams on a long line, modulo the 6T (4T),
TC and RI relations, with coefficients in `K`.

See more: bar-natan-dancso-w-knotted-i p.28
See more: bar-natan-dancso-w-knotted-i p.27
Convention: the space with coefficients in `K` is `K ⊗[ℚ] WKnot.ArrowSpace`, the rational space 𝒜ˢʷ(↑) with its scalars extended to `K`, so a coefficient `c` of a diagram is the tensor of `c` with the class of the diagram; the formal series `Z(D)` of the completion is given by its homogeneous parts, of which this is the one of degree `m`. -/
noncomputable def ofGaussDiagram (K : Type*) [Field K] [CharZero K] (D : LongGaussDiagram)
    (m : ℕ) : K ⊗[ℚ] ArrowSpace :=
  ∑ k ∈ Finset.piAntidiag (tails D.word).toFinset m,
    (∏ a ∈ (tails D.word).toFinset, ((a.snd : ℤ) : K) ^ k a / ((k a).factorial : K)) ⊗ₜ[ℚ]
      ArrowSpace.of (ArrowDiagram.ofWord (cable k D.word))

end ArrowExpansion

/-
The local coefficients of the Turaev–Viro state sums.
-/
import Canon.TuraevViro.Admissible
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Coefficients of the Turaev–Viro state sums

Fix a field `K` and a unit `A` of `K`; in the applications `A` is a root of unity.  The quantum
integers are `[n] = (A^(2n) - A^(-2n)) / (A^2 - A^(-2))`, that is `QuantumGroup.qInt (A ^ 2) n`, and
`[n]! = [1] ⋯ [n]` is `QuantumGroup.qFactorial (A ^ 2) n`.

This file holds the two families of local weights with which the Turaev–Viro invariants are
written as state sums:

* the trihedral and tetrahedral coefficients `theta` and `tet` of Kauffman and Lins, which the
  source draws as a theta graph and as a tetrahedron with coloured edges;
* the face symbol `faceSymbol` and the quantum `6j`-symbol `sixJ` of the original formulation of
  Turaev and Viro.

The coefficients are given by closed formulas in natural numbers, with truncated subtraction and
halving rounded down; the source defines them for admissible triples and admissible 6-tuples
(`TuraevViro.Admissible`), where every subtraction and every halving is exact.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- The trihedral (theta) coefficient of a triple of colours `(i, j, k)`:
`(-1)^s [(i+j-k)/2]! [(j+k-i)/2]! [(k+i-j)/2]! [s+1]! / ([i]! [j]! [k]!)` with `s = (i+j+k)/2`.
The source draws it as a theta graph whose three edges carry the colours `i, j, k`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: the quantum integers are those of the source at `q = A ^ 2`, namely `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`; the sign `(-1)^(-s)` of the source is written `(-1)^s`; for a triple that is not admissible the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
def theta (A : Kˣ) (i j k : ℕ) : K :=
  (-1) ^ ((i + j + k) / 2) * qFactorial (A ^ 2) ((i + j - k) / 2) *
      qFactorial (A ^ 2) ((j + k - i) / 2) * qFactorial (A ^ 2) ((k + i - j) / 2) *
      qFactorial (A ^ 2) ((i + j + k) / 2 + 1) /
    (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k)

/-- The tetrahedral coefficient of a 6-tuple of colours `(i, j, k, l, m, n)`, which the source
draws as a tetrahedron whose faces carry the triples `(i, j, k)`, `(i, m, n)`, `(j, l, n)` and
`(k, l, m)`.  With the half sums `T₁, …, T₄` over the faces and `Q₁, Q₂, Q₃` over the three
quadrilaterals it is
`∏_{a,b} [Q_b - T_a]! / ([i]! [j]! [k]! [l]! [m]! [n]!) ·
  ∑_z (-1)^z [z+1]! / (∏_a [z - T_a]! ∏_b [Q_b - z]!)`,
the sum over `max T_a ≤ z ≤ min Q_b`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the quantum integers are those of the source at `q = A ^ 2`, namely `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`; for a 6-tuple that is not admissible the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
def tet (A : Kˣ) (i j k l m n : ℕ) : K :=
  let T₁ := (i + j + k) / 2
  let T₂ := (i + m + n) / 2
  let T₃ := (j + l + n) / 2
  let T₄ := (k + l + m) / 2
  let Q₁ := (i + j + l + m) / 2
  let Q₂ := (i + k + l + n) / 2
  let Q₃ := (j + k + m + n) / 2
  (∏ a : Fin 4, ∏ b : Fin 3, qFactorial (A ^ 2) (![Q₁, Q₂, Q₃] b - ![T₁, T₂, T₃, T₄] a)) /
      (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
        qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n) *
    ∑ z ∈ Finset.Icc (max (max T₁ T₂) (max T₃ T₄)) (min (min Q₁ Q₂) Q₃),
      (-1) ^ z * qFactorial (A ^ 2) (z + 1) /
        (qFactorial (A ^ 2) (z - T₁) * qFactorial (A ^ 2) (z - T₂) *
          qFactorial (A ^ 2) (z - T₃) * qFactorial (A ^ 2) (z - T₄) *
          qFactorial (A ^ 2) (Q₁ - z) * qFactorial (A ^ 2) (Q₂ - z) *
          qFactorial (A ^ 2) (Q₃ - z))

/-- The face symbol `|i, j, k|` of a triple of colours:
`(-1)^s [(i+j-k)/2]! [(j+k-i)/2]! [(k+i-j)/2]! / [s+1]!` with `s = (i+j+k)/2`.  It is the weight
of a face in the state sum written with quantum `6j`-symbols.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the quantum integers are those of the source at `q = A ^ 2`, namely `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`; the sign `(-1)^(-s)` of the source is written `(-1)^s`; for a triple that is not admissible the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
def faceSymbol (A : Kˣ) (i j k : ℕ) : K :=
  (-1) ^ ((i + j + k) / 2) * qFactorial (A ^ 2) ((i + j - k) / 2) *
      qFactorial (A ^ 2) ((j + k - i) / 2) * qFactorial (A ^ 2) ((k + i - j) / 2) /
    qFactorial (A ^ 2) ((i + j + k) / 2 + 1)

/-- The quantum `6j`-symbol of a 6-tuple of colours `(i, j, k, l, m, n)`, in the form without
normalising factors:
`∑_z (-1)^z [z+1]! / ([z-T₁]! [z-T₂]! [z-T₃]! [z-T₄]! [Q₁-z]! [Q₂-z]! [Q₃-z]!)`,
the sum over `max T_a ≤ z ≤ min Q_b`, where `T₁ = (i+j+k)/2`, `T₂ = (i+m+n)/2`, `T₃ = (j+l+n)/2`,
`T₄ = (k+l+m)/2`, `Q₁ = (i+j+l+m)/2`, `Q₂ = (i+k+l+n)/2` and `Q₃ = (j+k+m+n)/2`.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the quantum integers are those of the source at `q = A ^ 2`, namely `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`; for a 6-tuple that is not admissible the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
def sixJ (A : Kˣ) (i j k l m n : ℕ) : K :=
  let T₁ := (i + j + k) / 2
  let T₂ := (i + m + n) / 2
  let T₃ := (j + l + n) / 2
  let T₄ := (k + l + m) / 2
  let Q₁ := (i + j + l + m) / 2
  let Q₂ := (i + k + l + n) / 2
  let Q₃ := (j + k + m + n) / 2
  ∑ z ∈ Finset.Icc (max (max T₁ T₂) (max T₃ T₄)) (min (min Q₁ Q₂) Q₃),
    (-1) ^ z * qFactorial (A ^ 2) (z + 1) /
      (qFactorial (A ^ 2) (z - T₁) * qFactorial (A ^ 2) (z - T₂) *
        qFactorial (A ^ 2) (z - T₃) * qFactorial (A ^ 2) (z - T₄) *
        qFactorial (A ^ 2) (Q₁ - z) * qFactorial (A ^ 2) (Q₂ - z) *
        qFactorial (A ^ 2) (Q₃ - z))

end TuraevViro

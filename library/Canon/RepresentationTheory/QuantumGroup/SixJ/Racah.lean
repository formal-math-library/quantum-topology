/-
Racah's sum and the quantum 6j-symbols built on it.
-/
import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.RepresentationTheory.QuantumGroup.TriangleCoefficient

/-!
# Quantum `6j`-symbols

Six colours on the edges of a tetrahedron give four half sums over its faces and three over its
quadrilaterals.  Racah's alternating sum runs between the two, and each normalisation of the
quantum `6j`-symbol multiplies it by factors of the faces or of the edges.

## Main definitions

* `QuantumGroup.sixJSymbol`: the bare symbol at a unit `q`.
* `QuantumGroup.tetrahedralCoefficient`, `QuantumGroup.trihedralCoefficient`: the coefficients of
  a tetrahedron and of a face.
* `QuantumGroup.spinTriangleCoefficient`, `QuantumGroup.spinSixJSymbol`: the symbol of
  half-integer colours with its square roots.
* `QuantumGroup.turaevViroSixJSymbol`: the symbol at `q = e^{2πi/r}`, `r` odd.
-/

noncomputable section

open Finset

namespace QuantumGroup

/-- Half the sum of the three colours of each face. -/
def racahFaceSum (i j k l m n : ℕ) : Fin 4 → ℕ :=
  ![(i + j + k) / 2, (i + m + n) / 2, (j + l + n) / 2, (k + l + m) / 2]

/-- Half the sum of the four colours of each quadrilateral. -/
def racahQuadSum (i j k l m n : ℕ) : Fin 3 → ℕ :=
  ![(i + j + l + m) / 2, (i + k + l + n) / 2, (j + k + m + n) / 2]

/-- Racah's alternating sum for six colours, with `fact n` for the factorial of `n`. -/
def racahSum (fact : ℕ → ℂ) (i j k l m n : ℕ) : ℂ :=
  let T := racahFaceSum i j k l m n
  let Q := racahQuadSum i j k l m n
  ∑ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
    (-1) ^ z * fact (z + 1) / ((∏ a, fact (z - T a)) * ∏ b, fact (Q b - z))

/-- The quantum `6j`-symbol `{i j k; l m n}` at `q` in its bare form: Racah's alternating sum over
`z` from the largest of the four face sums to the least of the three quadrilateral sums.  It is
meant for admissible 6-tuples of colours, those whose four faces have an even sum and satisfy the
triangle inequalities.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: any unit `q` and any six naturals, no level and no admissibility assumed; outside the admissible 6-tuples, a default: half sums are rounded down and the sum runs over the `z` that remain (`0` if none); a vanishing denominator gives the summand `0`. -/
def sixJSymbol (q : ℂˣ) (i j k l m n : ℕ) : ℂ := racahSum (balancedFactorial q) i j k l m n

/-- The tetrahedral coefficient `τ(i, j, k, l, m, n)` at `q`: the twelve factorials of the
differences of quadrilateral and face sums over the six factorials of the colours, times the bare
`6j`-symbol `QuantumGroup.sixJSymbol`.  It is meant for admissible 6-tuples of colours.

See more: detcherry-kalfagianni-yang-tv-volume p.8
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: any unit `q` and any six naturals, no level and no admissibility assumed; outside the admissible 6-tuples, a default: half sums are rounded down and negative differences count as `0`; a vanishing denominator gives the value `0`. -/
def tetrahedralCoefficient (q : ℂˣ) (i j k l m n : ℕ) : ℂ :=
  (∏ a, ∏ b, balancedFactorial q (racahQuadSum i j k l m n b - racahFaceSum i j k l m n a)) /
    (balancedFactorial q i * balancedFactorial q j * balancedFactorial q k * balancedFactorial q l *
      balancedFactorial q m * balancedFactorial q n) * sixJSymbol q i j k l m n

/-- The trihedral coefficient `θ(i, j, k)` at `q`, the signed quotient of quantum factorials
attached to three colours.  It is meant for admissible triples: even sum and triangle inequalities.

See more: detcherry-kalfagianni-yang-tv-volume p.8
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: any unit `q` and any three naturals, no level and no admissibility assumed; outside the admissible triples, a default: halves are rounded down and negative differences count as `0`; a vanishing denominator gives the value `0`. -/
def trihedralCoefficient (q : ℂˣ) (i j k : ℕ) : ℂ :=
  (-1) ^ ((i + j + k) / 2) * (balancedFactorial q ((i + j + k) / 2 + 1) *
    balancedFactorial q ((i + j - k) / 2) * balancedFactorial q ((j + k - i) / 2) *
      balancedFactorial q ((k + i - j) / 2)) / (balancedFactorial q i * balancedFactorial q j *
        balancedFactorial q k)

/-- The triangle coefficient `Δ(b₀, b₁, b₂)` of three half-integer colours in the balanced
factorials of `v`, the factor of a face in `QuantumGroup.spinSixJSymbol`; the tests show that it
agrees with `QuantumGroup.triangleCoefficient`.  It is meant for admissible triples.

See more: chen-yang-volume-conjectures-rt-tv p.4
Convention: any unit `v` and any rationals, no admissibility assumed; outside the admissible triples, a default: sums are replaced by integer parts, `0` if negative, and a vanishing denominator gives `0`; the root is the principal one, so that of a real `x < 0` is `√|x| i`, as on the page. -/
def spinTriangleCoefficient (v : ℂˣ) (b₀ b₁ b₂ : ℚ) : ℂ :=
  (balancedFactorial v ⌊b₀ + b₁ - b₂⌋₊ * balancedFactorial v ⌊b₀ + b₂ - b₁⌋₊ *
    balancedFactorial v ⌊b₁ + b₂ - b₀⌋₊ / balancedFactorial v (⌊b₀ + b₁ + b₂⌋₊ + 1)) ^ (1 / 2 : ℂ)

/-- The quantum `6j`-symbol `|b₀ b₁ b₂; b₃ b₄ b₅|` of half-integer colours at `v`: the triangle
coefficients of the four faces times a power of `i` times the bare symbol
`QuantumGroup.sixJSymbol` of the doubled colours.  It is meant for admissible 6-tuples.

See more: chen-yang-volume-conjectures-rt-tv p.5
See more: chen-yang-volume-conjectures-rt-tv p.4
Convention: any unit `v` and any rationals, no level and no admissibility assumed; outside the admissible 6-tuples, a default: doubled colours and sums become integer parts, `0` if negative, and a vanishing denominator gives `0`; roots are principal. -/
def spinSixJSymbol (v : ℂˣ) (b₀ b₁ b₂ b₃ b₄ b₅ : ℚ) : ℂ :=
  spinTriangleCoefficient v b₀ b₁ b₂ * spinTriangleCoefficient v b₀ b₄ b₅ *
    spinTriangleCoefficient v b₃ b₁ b₅ * spinTriangleCoefficient v b₃ b₄ b₂ *
      (Complex.I ^ (-⌊2 * (b₀ + b₁ + b₂ + b₃ + b₄ + b₅)⌋) *
        sixJSymbol v ⌊2 * b₀⌋₊ ⌊2 * b₁⌋₊ ⌊2 * b₂⌋₊ ⌊2 * b₃⌋₊ ⌊2 * b₄⌋₊ ⌊2 * b₅⌋₊)

/-- The quantum `6j`-symbol `|a₁ a₂ a₃; a₄ a₅ a₆|` at `q = e^{2πi/r}`, `r` odd, in the normalisation
of Turaev and Viro with `{n} = 2 sin (2nπ/r) = ζ_r [n]` and `{n}! = ζ_r^n [n]!`: `ζ_r⁻¹ i^λ` times
the four triangle coefficients `Δ` of the halved colours times the Racah sum in `{n}!`.

See more: detcherry-kalfagianni-gromov-norm p.7
Convention: `Δ(a, b, c)` is written `([x]! [y]! [w]! / [s + 1]!)^{1/2}`, the triangle coefficient at `v = q` of `(a/2, b/2, c/2)`; on admissible triples this is the page's `ζ_r^{1/2} ({x}! {y}! {w}! / {s + 1}!)^{1/2}`, as `{n} = ζ_r [n]` with `ζ_r > 0`. Off admissible 6-tuples and for other `r` the formula is kept. -/
def turaevViroSixJSymbol (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ) : ℂ :=
  (turaevViroZeta r : ℂ)⁻¹ * Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) *
    (triangleCoefficient (turaevViroRoot r) (a₁ / 2) (a₂ / 2) (a₃ / 2) *
      triangleCoefficient (turaevViroRoot r) (a₂ / 2) (a₄ / 2) (a₆ / 2) *
      triangleCoefficient (turaevViroRoot r) (a₁ / 2) (a₅ / 2) (a₆ / 2) *
      triangleCoefficient (turaevViroRoot r) (a₃ / 2) (a₄ / 2) (a₅ / 2)) *
    racahSum (fun n => (turaevViroZeta r : ℂ) ^ n * qFactorial (turaevViroRoot r) n)
      a₁ a₂ a₃ a₄ a₅ a₆

end QuantumGroup

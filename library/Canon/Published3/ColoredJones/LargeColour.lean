import Canon.QuantumGroup.QNumber
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# The large colour R-matrix of quantum `sl₂`

The irreducible modules of quantum `sl₂` of dimension `n = 1, 2, 3, …` have a common limit: the
highest weight Verma module with basis `v⁰, v¹, v², …` in which the power `q ^ n` is replaced by a
variable `x`.  Its generators act by `e vʲ = [j] vʲ⁻¹`, `f vʲ = [λ - j] vʲ⁺¹` and
`q^{h/2} vʲ = q^{(λ - 2j)/2} vʲ`, where `λ = log_q x - 1`.  The R-matrix of this module with
itself has entries that are Laurent polynomials in `q^{1/2}` and `x^{1/2}`; the coloured Jones
polynomials of a knot in all colours at once are state sums of these entries.

This file gives the entries over any commutative ring, for two units `s` and `z` that stand for
`q^{1/2}` and `x^{1/2}`.

## Main definitions

* `Published3.LargeColour.coefficient s z i j m`: the coefficient with which `m` steps pass from
  the first label to the second one.
* `Published3.LargeColour.rMatrix s z`: the matrix of the R-matrix followed by the flip.
* `Published3.LargeColour.pivotalWeight s z r a`: the scalar by which the power `r` of the pivotal
  element `q^{h/2}` acts on the basis vector of index `a`.
-/

namespace Published3

namespace LargeColour

variable {k : Type*} [CommRing k]

/-- The coefficient of `v^(j+m) ⊗ v^(i-m)` in the image of `v^i ⊗ v^j` under the large colour
R-matrix `Ř`, the R-matrix of the highest weight Verma module of variable highest weight followed
by the flip of the two tensor factors.  With `q = s²` and `x = z²` it is

`[i choose m] ∏_{1 ≤ l ≤ m} (1 - x⁻¹ q^(j+l)) x^(-(i-m+j+1)/2) q^((i-m)j + (i-m)m/2 + (i-m+j+1)/2)`,

where the quantum binomial coefficient is the balanced one, for `[j] = (s^j - s^(-j))/(s - s⁻¹)`.
It vanishes for `m > i`.

See more: park-large-color-r p.7
See more: park-large-color-r p.6
Convention: `s` and `z` are units of any commutative ring, for the source's `q^{1/2}` and `x^{1/2}`; the framing factor `q^((n²-1)/4)` is left out, as in the source. -/
def coefficient (s z : kˣ) (i j m : ℕ) : k :=
  QuantumGroup.qBinomial s i m *
    (∏ l ∈ Finset.Icc 1 m, (1 - ((z ^ (-2 : ℤ) * s ^ (2 * ((j : ℤ) + l)) : kˣ) : k))) *
    ((z ^ (-((i : ℤ) - m + j + 1)) *
      s ^ (2 * ((i : ℤ) - m) * j + ((i : ℤ) - m) * m + ((i : ℤ) - m + j + 1)) : kˣ) : k)

/-- The large colour R-matrix `Ř`: the matrix, in the basis of the tensors `v^a ⊗ v^b`, of the
R-matrix of the highest weight Verma module of variable highest weight `log_q x - 1` with itself,
followed by the flip.  The entry in row `(c, d)` and column `(i, j)` is the coefficient of
`v^c ⊗ v^d` in `Ř (v^i ⊗ v^j)`.  It is zero unless the sum of the labels is kept and `d ≤ i`; then
`m = c - j = i - d` steps pass over and the entry is `LargeColour.coefficient s z i j m`.

See more: park-large-color-r p.7
See more: park-large-color-r p.6
Convention: `s` and `z` are units of any commutative ring, for the source's `q^{1/2}` and `x^{1/2}`; the framing factor `q^((n²-1)/4)` is left out, as in the source; the column of a matrix is the image of a basis vector. -/
def rMatrix (s z : kˣ) : Matrix (ℕ × ℕ) (ℕ × ℕ) k :=
  fun c a => if a.2 ≤ c.1 ∧ c.1 + c.2 = a.1 + a.2 then coefficient s z a.1 a.2 (c.1 - a.2) else 0

/-- The scalar by which the power `K^r` of the pivotal element `K = q^{h/2}` of quantum `sl₂` acts
on the basis vector `v^a` of the highest weight Verma module of highest weight `log_q x - 1`: it is
`(x^{1/2} q^(-a-1/2))^r`.  In a state sum a strand labelled `a` that closes up to the right of a
braid, and so turns once clockwise, gets this weight for `r = 1`; a strand that turns `t` times
counterclockwise gets it for `r = -t`.

See more: park-large-color-r p.6
See more: park-large-color-r p.5
Convention: `s` and `z` are units of any commutative ring, for the source's `q^{1/2}` and `x^{1/2}`. -/
def pivotalWeight (s z : kˣ) (r : ℤ) (a : ℕ) : k :=
  (((z * s ^ (-(2 * (a : ℤ) + 1))) ^ r : kˣ) : k)

end LargeColour

end Published3

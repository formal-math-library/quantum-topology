import Canon.Other.Proofs.QuantumGroup.Cluster.QuantumSeed
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The scattering series of a compatible pair

Kontsevich and Soibelman attach to a compatible pair `(B, Λ)` one element of the group of series
with constant term `1` in the completed quantum torus spanned by the monomials with exponents
`B n`, `n` a vector of natural numbers at the mutable indices. At each point `x` a series factors
according to the sign of the pairing of `n` with `x`. The element attached to `(B, Λ)` is fixed by
the components parallel to `n₀` of its middle factors at the points `B n₀`: a quantum dilogarithm
at each unit vector and trivial at the other primitive `n₀`.

## Main definitions

* `Canon.QuantumSeed.seriesMul`, `Canon.QuantumSeed.seriesLog`;
* `Canon.QuantumSeed.IsFactorizationAt`;
* `Canon.QuantumSeed.IsScatteringSeries`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
  (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The exponent `B n` of the monomial of degree `n`. -/
def seriesExponent (n : ex →₀ ℕ) : ι → ℤ := B *ᵥ fun j => (n j : ℤ)

/-- The pairing `Λ(x, B n)` of a degree with a point: the sum over the mutable indices `j` of
`n j` times the `j`-th compatibility coefficient times `x j`. -/
def seriesPairing (n : ex →₀ ℕ) (x : ι → ℤ) : ℤ := x ⬝ᵥ (Λ *ᵥ seriesExponent B n)

/-- The variable `v = q^(1/2)` of `ℚ(v)` as a unit. -/
def qUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The unit series. -/
def seriesOne (n : ex →₀ ℕ) : RatFunc ℚ :=
  open Classical in if n = 0 then 1 else 0

/-- The product of series in the monomials `z^(B n)`, which multiply by
`z^(B a) z^(B b) = v^(Λ(B a, B b)) z^(B (a + b))`. -/
def seriesMul (f g : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  open Classical in
  ∑ p ∈ antidiagonal n,
    ((qUnit ^ seriesPairing B Λ p.2 (seriesExponent B p.1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      f p.1 * g p.2

/-- The powers of a series. -/
def seriesPow (f : (ex →₀ ℕ) → RatFunc ℚ) : ℕ → (ex →₀ ℕ) → RatFunc ℚ
  | 0 => seriesOne
  | k + 1 => seriesMul B Λ (seriesPow f k) f

/-- The logarithm of a series with constant term `1`; in degree `n` only the first `|n|` powers
contribute. -/
def seriesLog (f : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) : RatFunc ℚ :=
  ∑ k ∈ Finset.Icc 1 (∑ j, n j),
    ((-1) ^ (k + 1) / (k : RatFunc ℚ)) * seriesPow B Λ (f - seriesOne) k n

/-- The ordered factorisation `g = a * b * c` at the point `x` of an element of the pronilpotent
group of the completed quantum torus of a compatible pair, after Kontsevich and Soibelman: apart
from the constant terms `1`, the series `a`, `b` and `c` live in the degrees whose pairing with
`x` is negative, zero and positive.


-/
structure IsFactorizationAt (x : ι → ℤ) (g a b c : (ex →₀ ℕ) → RatFunc ℚ) : Prop where
  /-- The left factor has constant term `1`. -/
  left_zero : a 0 = 1
  /-- The middle factor has constant term `1`. -/
  middle_zero : b 0 = 1
  /-- The right factor has constant term `1`. -/
  right_zero : c 0 = 1
  /-- The left factor lives in degrees of negative pairing. -/
  left_neg : ∀ n, n ≠ 0 → a n ≠ 0 → seriesPairing B Λ n x < 0
  /-- The middle factor lives in degrees of zero pairing. -/
  middle_eq : ∀ n, n ≠ 0 → b n ≠ 0 → seriesPairing B Λ n x = 0
  /-- The right factor lives in degrees of positive pairing. -/
  right_pos : ∀ n, n ≠ 0 → c n ≠ 0 → 0 < seriesPairing B Λ n x
  /-- The product is the series. -/
  eq_mul : g = seriesMul B Λ (seriesMul B Λ a b) c

open Classical in
/-- The logarithm of the incoming walls: in degree `k e_j` the coefficient
`(-1)^(k+1) / (k (v^(d k) - v^(-d k)))` of the quantum dilogarithm, `d` the `j`-th compatibility
coefficient; zero in the other degrees. -/
def incomingLog (n : ex →₀ ℕ) : RatFunc ℚ :=
  ∑ j : ex, if n = Finsupp.single j (n j) then
    (-1) ^ (n j + 1) / ((n j : RatFunc ℚ) *
      (((qUnit ^ ((Λ * B) j j * n j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((qUnit ^ (-((Λ * B) j j * n j)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) else 0

/-- The series `g` is the element of the pronilpotent group of the completed quantum torus that
encodes the consistent quantum scattering diagram of a compatible pair, whose incoming walls are
the quantum dilogarithms of `z^(B e_j)`: by the bijection of Kontsevich and Soibelman it is
prescribed by the middle factors at the points `B n₀`, `n₀` primitive, whose components in the
degrees parallel to `n₀` are that dilogarithm if `n₀ = e_j` and `1` otherwise. The component is
read off from the logarithm: in each degree `n` it agrees with that of the middle factor at
`B n`.


-/
def IsScatteringSeries (g : (ex →₀ ℕ) → RatFunc ℚ) : Prop :=
  g 0 = 1 ∧ ∀ n, n ≠ 0 → ∃ a b c, IsFactorizationAt B Λ (seriesExponent B n) g a b c ∧
    seriesLog B Λ b n = incomingLog B Λ n

end Canon.QuantumSeed

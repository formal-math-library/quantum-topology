/-
The two normalisations of quantum integers, followed by the quantum group of sl₂ over formal
power series in h.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Operations

/-!
# Quantum integers and `U_h(sl₂)`

Habiro works with two families of quantum integers, and the file opens with both, evaluated at a
unit of any commutative ring.  One family is written in `q` and starts from `qNum q i = qⁱ - 1`;
the other is balanced, is written in a square root `v` of `q`, and starts from
`balancedNum v i = vⁱ - v⁻ⁱ`.  Where the source has a quotient, we take the Laurent polynomial
equal to it, so that no division occurs.

After that comes the `h`-adic quantum group of `sl₂`, with scalars `ℚ⟦X⟧` and `X` in the role of
`h`; here `v = exp (h / 2)` and `K = exp (h H / 2)`.  The algebra and its completed tensor powers
are obtained from power series over free algebras by dividing out closed ideals.

The docstrings on quantum integers keep the letters of the source.  In the code the units `q` and
`v` are called `u` and `w`, the integer `i` is `k`, and the natural number `n` is `r`.  The number
`n` of tensor factors is `m` in the code, except in `relations`.

## Main definitions

* `qFallingProd`, `qInt`, `qFactorial`, `qBinomial`: the family written in `q`.
* `balancedFallingProd`, `balancedInt`, `balancedFactorial`, `balancedBinomial`: the family
  written in `v`.
* `QuantumSl2.TensorPower n`: the `n`-fold completed tensor power of `U_h(sl₂)`.
* `QuantumSl2.Uh`: `U_h(sl₂)` itself.
-/

section QuantumIntegers

open Finset

variable {R : Type*} [CommRing R]

/-- The element `{i}_q = qⁱ - 1`. -/
def qNum (u : Rˣ) (k : ℤ) : R :=
  ((u ^ k : Rˣ) : R) - 1

/-- The falling product `{i}_{q,n} = {i}_q {i-1}_q ⋯ {i-n+1}_q`, with `n` factors.

See more: habiro-unified-wrt p.7
Convention: `q` is any unit of any commutative ring; for the page it is `exp h` in `ℚ⟦h⟧`. -/
def qFallingProd (u : Rˣ) (k : ℤ) (r : ℕ) : R :=
  ∏ l ∈ range r, qNum u (k - l)

/-- The `q`-integer `[i]_q`, that is `{i}_q / {1}_q` as a Laurent polynomial.  Explicitly it is
`1 + q + ⋯ + q^(i-1)` when `i ≥ 0`, and `-(q⁻¹ + ⋯ + q^i)` when `i < 0`. -/
def qInt (u : Rˣ) (k : ℤ) : R :=
  ∑ l ∈ range k.toNat, ((u ^ l : Rˣ) : R) -
    ∑ l ∈ range (-k).toNat, ((u ^ (-(l + 1 : ℤ)) : Rˣ) : R)

/-- The `q`-factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q`.

See more: habiro-unified-wrt p.7
Convention: `q` is any unit of any commutative ring, and the `q`-integer of `k` is the sum `1 + q + ⋯ + q^(k-1)`, equal to `{k}_q / {1}_q`. -/
def qFactorial (u : Rˣ) (r : ℕ) : R :=
  ∏ l ∈ range r, qInt u (l + 1)

/-- Gaussian polynomials `[m choose n]_q` with both entries natural, defined through the Pascal
recursion `[m+1 choose n+1]_q = [m choose n]_q + q^(n+1) [m choose n+1]_q`. -/
def qBinomialNat (u : Rˣ) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => qBinomialNat u m r + ((u ^ (r + 1) : Rˣ) : R) * qBinomialNat u m (r + 1)

/-- The Gaussian binomial `[i choose n]_q`, where the upper entry may be any integer.  A negative
upper entry `i = -(m+1)` is reduced to `[m+n choose n]_q` by reflection; this costs the sign
`(-1)^n` and a power of `q`, the ratio of the two falling products.

See more: habiro-unified-wrt p.7
Convention: `q` is any unit of any commutative ring, and the value is the Laurent polynomial in `q` that equals the page's quotient `{i}_{q,n} / {n}_q!` in `ℚ⟦h⟧` at `q = exp h`. -/
def qBinomial (u : Rˣ) : ℤ → ℕ → R
  | .ofNat m, r => qBinomialNat u m r
  | .negSucc m, r => (-1) ^ r * ((u ^ (-((r * (m + 1) + r.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
      qBinomialNat u (m + r) r

/-- The element `{i} = vⁱ - v⁻ⁱ`. -/
def balancedNum (w : Rˣ) (k : ℤ) : R :=
  ((w ^ k : Rˣ) : R) - ((w ^ (-k) : Rˣ) : R)

/-- The balanced falling product `{i}_n = {i} {i-1} ⋯ {i-n+1}`, with `n` factors.

See more: habiro-unified-wrt p.7
Convention: `v` is any unit of any commutative ring; for the page it is `exp (h/2)` in `ℚ⟦h⟧`. -/
def balancedFallingProd (w : Rˣ) (k : ℤ) (r : ℕ) : R :=
  ∏ l ∈ range r, balancedNum w (k - l)

/-- The balanced quantum integer `[i]`, that is `{i} / {1}` as a Laurent polynomial: the sum
`v^(|i|-1) + v^(|i|-3) + ⋯ + v^(1-|i|)`, multiplied by the sign of `i`.

See more: standard textbooks
See more: habiro-unified-wrt p.7
Convention: `v` is any unit of any commutative ring, `q_d` for the page; the value is the Laurent polynomial in `v` equal to the page's quotient, and so is defined also where `v² = 1`. -/
def balancedInt (w : Rˣ) (k : ℤ) : R :=
  (k.sign : R) *
    ∑ l ∈ range k.natAbs, ((w ^ ((k.natAbs : ℤ) - 1 - 2 * l) : Rˣ) : R)

/-- The balanced quantum factorial `[n]! = [1] [2] ⋯ [n]`; in particular `[0]!` and `[1]!` are
both `1`.

See more: habiro-unified-wrt p.7
See more: costantino-6j-hyperbolic-volume p.7
Convention: of the first page's notations this is the quantum factorial, beside `balancedFallingProd`, `balancedInt` and `balancedBinomial`; `v` is any unit of any commutative ring, `exp (h/2)` for that page and `q^{1/2}` for the second; a Laurent polynomial in `v`, so defined also where `v² = 1`. -/
def balancedFactorial (w : Rˣ) (r : ℕ) : R :=
  ∏ l ∈ range r, balancedInt w (l + 1)

/-- The balanced binomial `[i choose n]`, obtained from the Gaussian binomial at `q = v²` by
multiplying with `v^(-n(i-n))`.

See more: standard textbooks
See more: habiro-unified-wrt p.7
Convention: `v` is any unit of any commutative ring and `i` any integer; for `0 ≤ n ≤ i` and non-vanishing quantum factorials the value is the page's quotient of them. -/
def balancedBinomial (w : Rˣ) (k : ℤ) (r : ℕ) : R :=
  ((w ^ (-((r : ℤ) * (k - r))) : Rˣ) : R) * qBinomial (w ^ 2) k r

end QuantumIntegers

noncomputable section

namespace QuantumSl2

open PowerSeries

/-- Names for the three topological generators `H`, `E`, `F` of `U_h(sl₂)`. -/
inductive Generator
  | H
  | E
  | F
  deriving DecidableEq

/-- The free `ℚ`-algebra on `m` copies of the symbols `H`, `E`, `F`. -/
abbrev Words (m : ℕ) : Type :=
  FreeAlgebra ℚ (Fin m × Generator)

/-- The `ℚ⟦X⟧`-algebra structure on power series over `Words m`: a scalar series is sent to the
series whose coefficients are the corresponding constants of `Words m`. -/
instance (m : ℕ) : Algebra ℚ⟦X⟧ (Words m)⟦X⟧ :=
  RingHom.toAlgebra' (map (algebraMap ℚ (Words m))) fun a f => by
    ext e
    simp only [coeff_mul, coeff_map]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact Algebra.commutes (coeff t.2 a) (coeff t.1 f)

/-- The constant power series given by the symbol `a` in copy number `j`. -/
def wordGen {m : ℕ} (j : Fin m) (a : Generator) : (Words m)⟦X⟧ :=
  C (FreeAlgebra.ι ℚ (j, a))

/-- The exponential `exp (c h H)`, where `H` is taken from copy number `j`. -/
def wordExpH {m : ℕ} (j : Fin m) (c : ℚ) : (Words m)⟦X⟧ :=
  mk fun e => (c ^ e / e.factorial : ℚ) • FreeAlgebra.ι ℚ (j, Generator.H) ^ e

/-- The difference `v - v⁻¹` as a series in `h`, for `v = exp (h/2)`. -/
def vDiff : ℚ⟦X⟧ :=
  mk fun e => ((1 / 2) ^ e - (-1 / 2) ^ e) / e.factorial

/-- The quotient `(K - K⁻¹) / (v - v⁻¹)` in copy number `j`.  Since `h` divides both `K - K⁻¹` and
`v - v⁻¹`, we cancel one factor `h` from each; what remains of the denominator is a unit. -/
def cartanQuotient {m : ℕ} (j : Fin m) : (Words m)⟦X⟧ :=
  (mk fun e => coeff (e + 1) vDiff)⁻¹ •
    mk fun e => coeff (e + 1) (wordExpH j (1 / 2) - wordExpH j (-1 / 2))

/-- The elements that are to vanish in the `n`-th tensor power.  Each copy of the symbols contributes
the relators of `HE - EH = 2E`, `HF - FH = -2F` and `EF - FE = (K - K⁻¹) / (v - v⁻¹)`; each pair
of distinct copies contributes the commutators between their symbols. -/
def relations (n : ℕ) :
    Set (Words n)⟦X⟧ :=
  {z | (∃ j : Fin n,
      z = wordGen j .H * wordGen j .E - wordGen j .E * wordGen j .H - 2 * wordGen j .E ∨
      z = wordGen j .H * wordGen j .F - wordGen j .F * wordGen j .H + 2 * wordGen j .F ∨
      z = wordGen j .E * wordGen j .F - wordGen j .F * wordGen j .E - cartanQuotient j) ∨
    ∃ j l a b, j ≠ l ∧ z = wordGen j a * wordGen l b - wordGen l b * wordGen j a}

/-- The two-sided ideal generated by `relations m`, closed up in the `h`-adic topology. -/
def relationIdeal (m : ℕ) : TwoSidedIdeal (Words m)⟦X⟧ :=
  ⨅ e : ℕ, TwoSidedIdeal.span (relations m) ⊔ TwoSidedIdeal.span {(X : (Words m)⟦X⟧) ^ e}

/-- The `n`-th tensor power of `U_h(sl₂)` over `ℚ⟦X⟧`, `X = h`, completed `h`-adically.  It is the
quotient of the power series over `Words n` by the closed ideal `relationIdeal n`: topologically
it is generated by `n` mutually commuting copies of `H`, `E`, `F`, and every copy satisfies the
relations of `U_h(sl₂)`.

See more: habiro-unified-wrt p.7
Convention: `n` copies over `ℚ⟦h⟧`; `n = 1` is the algebra of the page. -/
abbrev TensorPower (m : ℕ) : Type :=
  RingQuot fun f g : (Words m)⟦X⟧ => f - g ∈ relationIdeal m

/-- The quantised enveloping algebra `U_h(sl₂)` over `ℚ⟦X⟧`, `X = h`, defined as the tensor power
with a single factor.  With `v = exp (h/2)` and `K = exp (hH/2)`, it is the complete algebra on
topological generators `H`, `E`, `F` subject to `HE - EH = 2E`, `HF - FH = -2F` and
`EF - FE = (K - K⁻¹) / (v - v⁻¹)`.

See more: habiro-unified-wrt p.7 -/
abbrev Uh : Type :=
  TensorPower 1

/-- The image of the symbol `g` of copy `j`: the generator `g` placed in tensor factor `j`. -/
def gen {m : ℕ} (j : Fin m) (g : Generator) : TensorPower m :=
  RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordGen j g)

/-- The element `K = exp (hH/2)` of tensor factor `i`. -/
def K {m : ℕ} (i : Fin m) : TensorPower m :=
  RingQuot.mkAlgHom ℚ⟦X⟧ _
    (wordExpH i (1 / 2))

/-- The inverse `K⁻¹ = exp (-hH/2)` placed in tensor factor `j`. -/
def Kinv {m : ℕ} (j : Fin m) : TensorPower m :=
  RingQuot.mkAlgHom ℚ⟦X⟧ _ (wordExpH j (-1 / 2))

/-- The degree `deg` part of `U_h(sl₂)`.  Take the span of the ordered monomials `F^a H^b E^c` with
`c - a = deg` and close it `h`-adically: an element belongs to the result when, for every `e`, it
differs from some member of the span by a multiple of `h^e`. -/
def gradedPiece (deg : ℤ) : Submodule ℚ⟦X⟧ Uh :=
  ⨅ e : ℕ, Submodule.span ℚ⟦X⟧
      (Set.range fun s : {s : ℕ × ℕ × ℕ // (s.2.2 : ℤ) - s.1 = deg} =>
        gen 0 .F ^ s.1.1 * gen 0 .H ^ s.1.2.1 * gen 0 .E ^ s.1.2.2) ⊔
    LinearMap.range (LinearMap.lsmul ℚ⟦X⟧ Uh (X ^ e))

end QuantumSl2

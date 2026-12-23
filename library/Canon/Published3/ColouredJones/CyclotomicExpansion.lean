/-
The cyclotomic expansion of the coloured Jones polynomials.
-/
import Canon.LinkPoly.MultiColoredJones
import Canon.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The cyclotomic expansion of the coloured Jones polynomials

In the representation ring of `U_h(sl₂)` over `ℚ(v)` Habiro replaces the classes `V_n` of the
irreducible representations of dimension `n + 1` by the elements `P'_k = P_k / {k}!`, where
`P_k = ∏_{i < k} (V_1 - v^(2i+1) - v^(-2i-1))` and `{i} = v^i - v^(-i)`.  In this basis the coloured
Jones polynomials of a link become the cyclotomic expansion, and the change of the framing of an
unknotted component by `±1` becomes the product with one element, the twist element.

## Main definitions

* `Published3.cyclotomicFactor v k n`: the coefficient of `P'_k` in `V_n`.
* `Published3.twistCoefficient v ε k`: the coefficient of `P'_k` in the twist element.
* `Published3.IsCyclotomicExpansion D o c`: the family `c` is the cyclotomic expansion of the
  coloured Jones polynomials of the link of a diagram.
* `Published3.trefoilCyclotomicCoefficient v k`: this expansion for the left-handed trefoil.
-/

namespace Published3

open LaurentPolynomial

section Coefficients

variable {R : Type*} [CommRing R]

/-- The coefficient of Habiro's element `P'_k` in the class `V_n` of the irreducible representation
of dimension `n + 1`: the product of the balanced binomial coefficient `[n + k + 1 choose 2k + 1]`
and of `{k}! = {k}{k - 1} ⋯ {1}`, where `{i} = v^i - v^(-i)`.  It vanishes for `n < k`, so that
`V_n = ∑_{k ≤ n} [n + k + 1 choose 2k + 1] {k}! P'_k`.

See more: habiro-unified-wrt p.29
See more: habiro-unified-wrt p.21
Convention: `v` is any unit of any commutative ring, the source's case being the variable of `ℚ(v)`; the binomial coefficient is the balanced one, a Laurent polynomial in `v`. -/
def cyclotomicFactor (v : Rˣ) (k n : ℕ) : R :=
  QuantumGroup.qBinomial v (n + k + 1) (2 * k + 1) * balancedFallingProd v k k

/-- The coefficient `(±1)^k v^(± k (k + 3) / 2)` of `P'_k` in Habiro's twist element `ω_±`, for the
sign `ε = ±1`.  The twist element is the infinite sum `ω_± = ∑_k (±1)^k v^(± k (k + 3) / 2) P'_k`.

See more: habiro-unified-wrt p.33
Convention: `v` is any unit of any commutative ring, the source's case being the variable of `ℚ(v)`; `k (k + 3)` is even. -/
def twistCoefficient (v : Rˣ) (ε : ℤˣ) (k : ℕ) : R :=
  ((ε : ℤ) : R) ^ k * ((v ^ ((ε : ℤ) * (k * (k + 3) / 2 : ℕ)) : Rˣ) : R)

/-- The value `J_T(P'_k) = (-1)^k v^(k (k + 3)) {2k + 1}{2k} ⋯ {k + 1} / {1}` of the coloured Jones
polynomial of the left-handed trefoil `T` with framing `0` on Habiro's element `P'_k`, where
`{i} = v^i - v^(-i)`: the coefficient with the index `k` of the cyclotomic expansion of `T`.

See more: habiro-unified-wrt p.56
Convention: formula (14.7) of the source for its knot `K_(1,1)`, which is this trefoil, with `ω_(1,k) = v^(k (k + 3) / 2)`; `v` is any unit of any commutative ring, and the quotient `{2k + 1} / {1}` is the quantum integer `[2k + 1]`, a Laurent polynomial in `v`. -/
def trefoilCyclotomicCoefficient (v : Rˣ) (k : ℕ) : R :=
  (-1) ^ k * (v : R) ^ (k * (k + 3)) *
    (QuantumGroup.qInt v (2 * k + 1) * balancedFallingProd v (2 * k) k)

end Coefficients

/-- The family `c` of Laurent polynomials is the **cyclotomic expansion** of the coloured Jones
polynomials of the link `L` that the diagram `D` draws, all of whose components carry the framing
`0`: for all colours `n_1, …, n_m ≥ 0`

`J_L(V_{n_1}, …, V_{n_m}) = ∑_{k_1 ≤ n_1} ⋯ ∑_{k_m ≤ n_m} ∏_i [n_i + k_i + 1 choose 2k_i + 1] {k_i}!
c(k_1, …, k_m)`.

There is at most one such family.  Its member `c(k_1, …, k_m)` is the value
`J_L(P'_{k_1}, …, P'_{k_m})` of the coloured Jones polynomial on Habiro's elements, and the theorem
of Habiro is that these values are Laurent polynomials when `L` is algebraically split.

See more: habiro-unified-wrt p.29
Convention: the link need not be algebraically split, as it is in the source, but the coefficients have to be Laurent polynomials; `T` is the variable `A` of the Kauffman bracket and `v = A²`, so that the source's `V_n` is `(-1)^n` times the Chebyshev polynomial of `LinkPoly.multiColoredJones`. -/
def IsCyclotomicExpansion (D : Diagram.PD) (o : D.Orientation)
    (c : (D.Component → ℕ) → ℤ[T;T⁻¹]) : Prop :=
  ∀ n : D.Component → ℕ,
    (-1) ^ (∑ i, n i) * LinkPoly.multiColoredJones D o n =
      ∑ k ∈ Fintype.piFinset fun i => Finset.range (n i + 1),
        (∏ i, cyclotomicFactor (isUnit_T 2).unit (k i) (n i)) * c k

end Published3

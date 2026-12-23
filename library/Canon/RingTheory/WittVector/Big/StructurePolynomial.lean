import Mathlib.Data.PNat.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.WittVector.WittPolynomial

noncomputable section

variable (R : Type*) [CommRing R]

/-- The `n`-th big (generalized) Witt polynomial `w_n(X) = ∑_{d ∣ n} d X_d^{n/d}` over `R`, in the
indeterminates `X_1, X_2, …`: `w_1 = X_1`, `w_2 = X_1^2 + 2 X_2`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.1).
Catalogue: ht-def-witt-polynomials-2. -/
def bigWittPolynomial (n : ℕ+) : MvPolynomial ℕ+ R :=
  ∑ d ∈ (n : ℕ).divisors, MvPolynomial.C (d : R) * MvPolynomial.X d.toPNat' ^ ((n : ℕ) / d)

variable {R} {idx : Type*}

/-- The ghost-component construction: for a polynomial `Φ` in indeterminates indexed by `idx`, the
polynomials `φ_n` in `X_{i,d}` (`i ∈ idx`, `d ≥ 1`) with rational coefficients determined by
`w_n(φ_1, …, φ_n) = Φ(w_n(X_{i,·}) : i ∈ idx)` for all `n ≥ 1`, computed by the recursion
`φ_n = n⁻¹ (Φ(w_n(X_{i,·})) − ∑_{d ∣ n, d < n} d φ_d^{n/d})`. The source's integer `Φ` in two
variables is `MvPolynomial.map (Int.castRingHom ℚ) Φ` with `idx = Fin 2`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.2).
Catalogue: ht-con-ghost-component-construction-of-operations-on-witt-vectors. -/
def bigWittStructureRat (Φ : MvPolynomial idx ℚ) (n : ℕ+) : MvPolynomial (idx × ℕ+) ℚ :=
  MvPolynomial.C (((n : ℕ) : ℚ)⁻¹) *
    (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.rename (Prod.mk i) (bigWittPolynomial ℚ n)) Φ -
      ∑ d ∈ (n : ℕ).properDivisors.attach,
        have : (((d : ℕ).toPNat' : ℕ+) : ℕ) < n := by
          rw [PNat.toPNat'_coe (Nat.pos_of_mem_properDivisors d.2)]
          exact (Nat.mem_properDivisors.1 d.2).2
        MvPolynomial.C ((d : ℕ) : ℚ) * bigWittStructureRat Φ (d : ℕ).toPNat' ^ ((n : ℕ) / d))
termination_by (n : ℕ)
decreasing_by all_goals exact this

namespace PowerSeries

variable {K : Type*} [CommRing K]

/-- The Witt polynomials `w_n^F(Z) = ∑_{d ∣ n} n c_{n/d} Z_d^{n/d}` of a one-dimensional
formal group law `F`, given through its logarithm `f = log_F = ∑ c_i X^i` (so `w_n^F(Z)` is `n`
times the coefficient of `t^n` in `∑_d f(Z_d t^d)`); for `G_m(X, Y) = X + Y − XY`,
`f = ∑ X^i / i`, these are the big Witt polynomials `w_n`.
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.1)-(25.1.2).
Catalogue: ht-not-witt-polynomials. -/
def wittPolynomial (f : PowerSeries K) (n : ℕ+) : MvPolynomial ℕ+ K :=
  ∑ d ∈ (n : ℕ).divisors, MvPolynomial.C (((n : ℕ) : K) * PowerSeries.coeff ((n : ℕ) / d) f) *
    MvPolynomial.X d.toPNat' ^ ((n : ℕ) / d)

/-- The generalized Witt polynomials `w_n^F(Z) = ∑_{d ∣ n} c_{n/d} Z_d^{n/d}` of a one-dimensional
formal group law `F` with logarithm `f = log_F = ∑ c_i X^i`, normalised so that
`n · w_n^F = f.wittPolynomial n`; for `G_m(X, Y) = X + Y − XY` the polynomials `n · w_n^F` are the
big Witt polynomials.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.1)-(15.3.2).
Catalogue: ht-def-generalized-witt-polynomials-associated-to-a-formal-group-la. -/
def unscaledWittPolynomial (f : PowerSeries K) (n : ℕ+) : MvPolynomial ℕ+ K :=
  ∑ d ∈ (n : ℕ).divisors, MvPolynomial.C (PowerSeries.coeff ((n : ℕ) / d) f) *
    MvPolynomial.X d.toPNat' ^ ((n : ℕ) / d)

/-- The Witt vector addition polynomials `L_n^F(x; y)` of a one-dimensional formal group law `F`
with logarithm `f = log_F` (`c_1 = 1`), in `x_d = X_{(0,d)}`, `y_d = X_{(1,d)}`: the solution of
`w_n^F(L_1^F, …, L_n^F) = w_n^F(x) + w_n^F(y)` for `w_n^F = f.unscaledWittPolynomial n`, by the
recursion `L_n^F = w_n^F(x) + w_n^F(y) − ∑_{d ∣ n, d < n} c_{n/d} (L_d^F)^{n/d}`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.4).
Catalogue: ht-def-witt-vector-addition-polynomials-associated-to-a-formal-grou. -/
def unscaledWittAdd (f : PowerSeries K) (n : ℕ+) : MvPolynomial (Fin 2 × ℕ+) K :=
  MvPolynomial.rename (Prod.mk (0 : Fin 2)) (f.unscaledWittPolynomial n) +
    MvPolynomial.rename (Prod.mk (1 : Fin 2)) (f.unscaledWittPolynomial n) -
    ∑ d ∈ (n : ℕ).properDivisors.attach,
      have : (((d : ℕ).toPNat' : ℕ+) : ℕ) < n := by
        rw [PNat.toPNat'_coe (Nat.pos_of_mem_properDivisors d.2)]
        exact (Nat.mem_properDivisors.1 d.2).2
      MvPolynomial.C (PowerSeries.coeff ((n : ℕ) / d) f) *
        f.unscaledWittAdd (d : ℕ).toPNat' ^ ((n : ℕ) / d)
termination_by (n : ℕ)
decreasing_by all_goals exact this

variable [Algebra ℚ K]

/-- The `F`-typical Witt addition polynomials `Σ_F^n(X; Y)` of a one-dimensional formal group law
`F` with logarithm `f = log_F` over a `ℚ`-algebra `K` (`c_1 = 1`), in `X_d = X_{(0,d)}`,
`Y_d = X_{(1,d)}`: the solution of `w_n^F(Σ_F^1, …, Σ_F^n) = w_n^F(X) + w_n^F(Y)` for
`w_n^F = f.wittPolynomial n`, by the recursion
`Σ_F^n = n⁻¹ (w_n^F(X) + w_n^F(Y) − ∑_{d ∣ n, d < n} n c_{n/d} (Σ_F^d)^{n/d})`.
See more: Hazewinkel, Formal Groups and Applications, §25.1, (25.1.3).
Catalogue: ht-con-f-typical-witt-addition-polynomials. -/
def wittAdd (f : PowerSeries K) (n : ℕ+) : MvPolynomial (Fin 2 × ℕ+) K :=
  MvPolynomial.C (algebraMap ℚ K ((n : ℕ) : ℚ)⁻¹) *
    (MvPolynomial.rename (Prod.mk (0 : Fin 2)) (f.wittPolynomial n) +
      MvPolynomial.rename (Prod.mk (1 : Fin 2)) (f.wittPolynomial n) -
      ∑ d ∈ (n : ℕ).properDivisors.attach,
        have : (((d : ℕ).toPNat' : ℕ+) : ℕ) < n := by
          rw [PNat.toPNat'_coe (Nat.pos_of_mem_properDivisors d.2)]
          exact (Nat.mem_properDivisors.1 d.2).2
        MvPolynomial.C (((n : ℕ) : K) * PowerSeries.coeff ((n : ℕ) / d) f) *
          f.wittAdd (d : ℕ).toPNat' ^ ((n : ℕ) / d))
termination_by (n : ℕ)
decreasing_by all_goals exact this

end PowerSeries

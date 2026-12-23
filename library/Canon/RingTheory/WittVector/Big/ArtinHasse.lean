import Canon.RingTheory.WittVector.Big.Supernatural
import Canon.RingTheory.FormalGroup.CovariantBialgebra
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

open PowerSeries

namespace PowerSeries

/-- The binomial series `(1 - t^n)^α = ∑_k binom(α, k) (-1)^k t^{n k}` over `ℚ` (`n ≥ 1`), a factor
of `Φ(t)`: Mathlib's `(1 + X)^α = binomialSeries ℚ α` with `-t^n` substituted for `X` (for
`n = 0` the substitution `X ↦ -1` is not admissible and the value is junk).
See more: Hazewinkel, Formal Groups and Applications, within Lemma (17.2.14).
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
def oneSubXPowRpow (n : ℕ) (α : ℚ) : ℚ⟦X⟧ :=
  (binomialSeries ℚ α).subst (-(X ^ n) : ℚ⟦X⟧)

/-- The Möbius power series `Φ(t) = ∏_{n ≥ 1, (n,p)=1} (1 - t^n)^{μ(n)/n} ∈ ℚ⟦t⟧`; the coefficient
of `t^m` is that of the finite product over `1 ≤ n ≤ m`.
See more: Hazewinkel, Formal Groups and Applications, within Lemma (17.2.14).
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
def mobiusPhi (p : ℕ) : ℚ⟦X⟧ :=
  mk fun m ↦ coeff m (∏ n ∈ (Finset.Icc 1 m).filter (fun n ↦ n.Coprime p),
    oneSubXPowRpow n ((ArithmeticFunction.moebius n : ℚ) / n))

/-- The `m`-th coefficient `c = a/b` (lowest terms) of `Φ(t)` in a ring `A`, as `a · b⁻¹`; in a
`ℤ_(p)`-algebra, for `c ∈ ℤ_(p)`, it is the image of `c` under the ring map `ℤ_(p) → A`.
See more: Hazewinkel, Formal Groups and Applications, within Lemma (17.2.14).
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
def mobiusPhiCoeff (A : Type*) [CommRing A] (p m : ℕ) : A :=
  (coeff m (mobiusPhi p)).num * Ring.inverse ((coeff m (mobiusPhi p)).den : A)

/-- `Φ(a t^k) ∈ A⟦t⟧` for `a ∈ A` and `k ≥ 1`: the coefficient of `t^{k j}` is `c_j a^j`.
See more: Hazewinkel, Formal Groups and Applications, within Lemma (17.2.14).
Catalogue: ht-def-the-mobius-power-series-phi-t. -/
def mobiusPhiAt {A : Type*} [CommRing A] (p : ℕ) (a : A) (k : ℕ) : A⟦X⟧ :=
  mk fun m ↦ if k ∣ m then mobiusPhiCoeff A p (m / k) * a ^ (m / k) else 0

/-- `Λ_{p^∞}(A) ⊆ Λ(A)`, the image under `β : γ(t) ↦ 1 - γ(t)` of the `p`-typical curves
`C_p(G_m; A)` on the multiplicative formal group: the `f` with `f'_q f = 0` (the series `1`) for
every prime `q ≠ p`, `f'_q` the Frobenius of `Λ(A)`.
See more: Hazewinkel, Formal Groups and Applications, (17.2.12).
Catalogue: ht-def-p-typical-curves-on-g-m-and-lambda-p-infinity-a. -/
def lambdaPTypical (p : ℕ) (A : Type*) [CommRing A] : Set (Lambda A) :=
  {f | ∀ q : ℕ+, (q : ℕ).Prime → (q : ℕ) ≠ p → lambdaFrobenius q f = 0}

end PowerSeries

namespace SupernaturalWittVector

/-- The `p`-typical exponential `E_{A,p} : W_{p^∞}(A) → Λ_{p^∞}(A)`,
`E_{A,p}(a_0, a_1, …) = ∏_{i ≥ 0} Φ(a_i t^{p^i})`, `a_i` the coordinate at `p^i ∈ N(p^∞)`; the
factor `i` is `1 + O(t^{p^i})`, so the coefficient of `t^m` is read off the factors `i ≤ m`.
See more: Hazewinkel, Formal Groups and Applications, (17.4.19)-(17.4.22), prose.
Catalogue: ht-con-the-p-typical-exponential-map-e-a-p-w-p-infinity-a-lambda-p. -/
def pTypicalExponential {A : Type*} [CommRing A] (p : Nat.Primes)
    (a : SupernaturalWittVector (Supernatural.primePowInfty p) A) : Lambda A :=
  lambdaMk fun m ↦ coeff m (∏ i ∈ Finset.range (m + 1),
    mobiusPhiAt p (a.lift.coeff ⟨(p : ℕ) ^ i, pow_pos p.prop.pos i⟩) ((p : ℕ) ^ i))

end SupernaturalWittVector

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Field A] [CharP A p] [PerfectRing A p]

/-- The classical Artin–Hasse exponential `E_{A,p} : W_{p^∞}(A) → Λ(W_{p^∞}(A))` of a perfect field
`A` of characteristic `p`, `E(b, t) = ∏_{i ≥ 0} Φ(τ(b_i^{1/p^i}) t)^{p^i}`, from the Teichmüller
expansion `b = ∑ τ(b_i^{1/p^i}) p^i`. The product converges `p`-adically: the `j`-th Witt
coordinate of the coefficient of `t^m` is read off the factors `i < j + m + 1`, beyond which they
are `≡ 1` modulo `p^{j+1}` in degrees `≤ m`.
See more: Hazewinkel, Formal Groups and Applications, (17.5.1)-(17.5.3).
Catalogue: ht-def-artin-hasse-exponential. -/
def artinHasseExp (b : WittVector p A) : Lambda (WittVector p A) :=
  lambdaMk fun m ↦ WittVector.mk p fun j ↦ (PowerSeries.coeff m (∏ i ∈ Finset.range (j + m + 1),
    mobiusPhiAt p (teichmuller p (((frobeniusEquiv A p).symm ^ i) (b.coeff i))) 1 ^ p ^ i)).coeff j

end WittVector

namespace BigWittVector

/-- The universal polynomials `r_d(Z_1, Z_2) ∈ ℚ[Z_1, Z_2]` (`Z_1 = X 0`, `Z_2 = X 1`), defined by
`Z_1^n + Z_2^n = ∑_{d ∣ n} d r_d(Z_1, Z_2)^{n/d}` for all `n`: the inverse ghost map applied to the
power sums, i.e. the Witt coordinates of `τ(Z_1) + τ(Z_2)`.
See more: Hazewinkel, Formal Groups and Applications, §16.2, unnumbered (preceding formula (16.2.8)).
Catalogue: ht-con-the-universal-polynomials-r-d-z-1-z-2. -/
def teichmullerAddPoly (d : ℕ+) : MvPolynomial (Fin 2) ℚ :=
  bigWittGhostInv (fun n ↦ MvPolynomial.X 0 ^ (n : ℕ) + MvPolynomial.X 1 ^ (n : ℕ)) d

end BigWittVector

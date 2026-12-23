import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.MvPowerSeries.MultiIndex
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open MvPowerSeries
open scoped TensorProduct

namespace FormalGroup

/-- A choice of integers `n(i₁, …, i_s)` for sequences with every `i_j ≥ 2`: `n(i₁) = 1`;
`n(i₁, …, i_s) ≡ 1 mod p^r` if `i₁, …, i_r` are powers of the prime `p`; and
`n(i₁, …, i_s) ≡ 0 mod p^{r-1}` if `i₁` is not a power of `p` and `i₂, …, i_r` are. Stated for
every `r` up to the maximal run, which is equivalent to the source's maximal-run form. Values off
such sequences are not used.
See more: Hazewinkel, Formal Groups and Applications, (5.2.1) Choice of coefficients.
Catalogue: ht-def-choice-of-the-integers-n-i-1-i-s. -/
structure HazewinkelChoice where
  /-- The chosen integer `n(i₁, …, i_s)`. -/
  n : List ℕ → ℤ
  /-- `n(i₁) = 1`. -/
  n_singleton (i : ℕ) : 2 ≤ i → n [i] = 1
  /-- `n(i₁, …, i_s) ≡ 1 mod p^r` when `i₁, …, i_r` (`r ≤ s`) are powers of `p`. -/
  modEq_one (l : List ℕ) (p r : ℕ) : (∀ x ∈ l, 2 ≤ x) → p.Prime → r ≤ l.length →
    (∀ x ∈ l.take r, ∃ k, x = p ^ k) → n l ≡ 1 [ZMOD (p ^ r : ℕ)]
  /-- `n(i₁, i₂, …, i_s) ≡ 0 mod p^r` when `i₁` is not a power of `p` and the `r` entries
  `i₂, …, i_{r+1}` are (the source's `p^{r-1}` with its `r` shifted by one). -/
  modEq_zero (i : ℕ) (l : List ℕ) (p r : ℕ) : (∀ x ∈ i :: l, 2 ≤ x) → p.Prime → r ≤ l.length →
    (¬ ∃ k, i = p ^ k) → (∀ x ∈ l.take r, ∃ k, x = p ^ k) → n (i :: l) ≡ 0 [ZMOD (p ^ r : ℕ)]

/-- The coefficient `n(i₁, …, i_s)/v(i₁) · n(i₂, …, i_s)/v(i₂) ⋯ n(i_s)/v(i_s)` (`1` for the
empty sequence), with `v` Hazewinkel's `v(i)` (not `i`).
See more: Hazewinkel, Formal Groups and Applications, (5.2.5) Definition of F_U(X,Y).
Catalogue: ht-con-universal-formal-group-law-3. -/
def HazewinkelChoice.seqCoeff (χ : HazewinkelChoice) : List ℕ → ℚ
  | [] => 1
  | i :: l => (χ.n (i :: l) : ℚ) / i.primePowerBase * χ.seqCoeff l

/-- The monomial `U_{i₁} U_{i₂}^{i₁} U_{i₃}^{i₁i₂} ⋯ U_{i_s}^{i₁⋯i_{s-1}}` of `ℚ[U]`, by the
recursion `U_{i₁} (U_{i₂} ⋯)^{(i₁)}` (`1` for the empty sequence; `U_i = 0` for `i < 2`, unused).
See more: Hazewinkel, Formal Groups and Applications, (5.2.5) Definition of F_U(X,Y).
Catalogue: ht-con-universal-formal-group-law-3. -/
def hazewinkelMonomial : List ℕ → MvPolynomial {n : ℕ // 2 ≤ n} ℚ
  | [] => 1
  | i :: l => (if h : 2 ≤ i then MvPolynomial.X ⟨i, h⟩ else 0) *
      MvPolynomial.expand i (hazewinkelMonomial l)

/-- Hazewinkel's `f_U(X) = Σ_n m_n(U) Xⁿ` over `ℚ[U]`, `m_n(U)` the sum over the (finitely many)
sequences `(i₁, …, i_s)`, `s ≥ 0`, `i_j ≥ 2`, `i₁ ⋯ i_s = n` of the coefficient times the monomial
(the empty sequence gives the term `X`, so `f_U(X) ≡ X` modulo degree `2`).
See more: Hazewinkel, Formal Groups and Applications, (5.2.5) Definition of F_U(X,Y).
Catalogue: ht-con-universal-formal-group-law-3. -/
def hazewinkelLog (χ : HazewinkelChoice) : PowerSeries (MvPolynomial {n : ℕ // 2 ≤ n} ℚ) :=
  PowerSeries.mk fun n ↦ ∑ᶠ l ∈ {l : List ℕ | (∀ i ∈ l, 2 ≤ i) ∧ l.prod = n},
    χ.seqCoeff l • hazewinkelMonomial l

/-- The formal group law `F(X, Y) = f⁻¹(f(X) + f(Y))` of a series `f(X) = X + a₂X² + ⋯` over a
commutative ring `B` (the source's `B = A ⊗ ℚ`, `A` of characteristic zero): the transport of `𝔾ₐ`
along `f⁻¹` (Mathlib's `PowerSeries.substInvOfIsUnit`), hence commutative and `≅ 𝔾ₐ` via `f`.
See more: Hazewinkel, Formal Groups and Applications, §1.6, (1.6.1).
Catalogue: ht-con-formal-group-law-associated-to-a-logarithm. -/
def FGL.ofLogarithm {B : Type*} [CommRing B] (f : PowerSeries B) (_h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) : FGL B :=
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  FGL.transport ⟨𝔾ₐ⟩ (f.substInvOfIsUnit hu) (PowerSeries.constantCoeff_substInvOfIsUnit f hu)
    (by rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.isUnit _)

/-- Hazewinkel's `F_U(X, Y) = f_U⁻¹(f_U(X) + f_U(Y))` over `ℚ[U]`, as the source defines it;
that its coefficients lie in `ℤ[U]` and it is universal there is Theorem (5.3.1).
See more: Hazewinkel, Formal Groups and Applications, (5.2.5) Definition of F_U(X,Y).
Catalogue: ht-con-universal-formal-group-law-3. -/
def FGL.hazewinkelUniversal (χ : HazewinkelChoice) : FGL (MvPolynomial {n : ℕ // 2 ≤ n} ℚ) :=
  have key (n : ℕ) (hn : n ≤ 1) :
      {l : List ℕ | (∀ i ∈ l, 2 ≤ i) ∧ l.prod = n} = if n = 1 then {[]} else ∅ := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals ext (_ | ⟨a, t⟩)
    · simp only [List.prod_eq_zero_iff, Set.mem_ofPred_eq, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_false, zero_ne_one, ↓reduceIte, Set.mem_empty_iff_false]
    · simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons, Set.mem_ofPred_eq]
      refine iff_of_false (fun ⟨⟨ha, ht⟩, h⟩ ↦ ?_)
        (by simp only [zero_ne_one, ↓reduceIte, Set.mem_empty_iff_false, not_false_eq_true])
      · rcases mul_eq_zero.mp h with h | h
        · omega
        · exact absurd (ht 0 (List.prod_eq_zero_iff.mp h)) (by omega)
    · simp only [Set.mem_ofPred_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.prod_nil, and_self, ↓reduceIte, Set.mem_singleton_iff]
    · simp only [List.mem_cons, forall_eq_or_imp, List.prod_cons, Set.mem_ofPred_eq]
      exact iff_of_false (fun ⟨⟨ha, _⟩, h⟩ ↦ absurd (Nat.eq_one_of_mul_eq_one_right h) (by omega))
        (by simp only [↓reduceIte, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true])
  FGL.ofLogarithm (hazewinkelLog χ)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hazewinkelLog, PowerSeries.coeff_mk,
      key 0 zero_le_one]
        simp only [zero_ne_one, ↓reduceIte, Set.mem_empty_iff_false, finsum_false, finsum_zero])
    (by rw [hazewinkelLog, PowerSeries.coeff_mk, key 1 le_rfl]
        simp only [↓reduceIte, Set.mem_singleton_iff, finsum_cond_eq_left,
          HazewinkelChoice.seqCoeff, hazewinkelMonomial, one_smul])

/-- Data for Hazewinkel's special choice of the `n(i₁, …, i_s)`: integers `c(p, i)` with
`c(p, i) = 1` if `v(i) = 1` and `c(p, p^r) = 1`. The source fixes `c(p, q^r)` for primes `q ≠ p` by
(5.6.4), which is not transcribed here; here it is constrained by the surrogate
`c(p, q^r) ≡ 1 mod p` and `c(p, q^r) ≡ 0 mod q` (`r ≥ 1`), which suffices for (5.6.10): the `n`
are then integers satisfying (5.2.1).
See more: Hazewinkel, Formal Groups and Applications, Definition (5.6.1).
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
structure HazewinkelSpecialChoice where
  /-- The integer `c(p, i)`, for `p` prime and `i ≥ 2`. -/
  c : ℕ → ℕ → ℤ
  /-- `c(p, i) = 1` if `v(i) = 1`. -/
  c_of_primePowerBase_eq_one (p i : ℕ) : i.primePowerBase = 1 → c p i = 1
  /-- `c(p, p^r) = 1`. -/
  c_prime_pow (p r : ℕ) : c p (p ^ r) = 1
  /-- Surrogate for (5.6.4): `c(p, q^r) ≡ 1 mod p` and `c(p, q^r) ≡ 0 mod q` for primes `q ≠ p`
  and `r ≥ 1`. -/
  c_prime_pow_modEq (p q r : ℕ) : p.Prime → q.Prime → p ≠ q → 1 ≤ r →
    c p (q ^ r) ≡ 1 [ZMOD p] ∧ c p (q ^ r) ≡ 0 [ZMOD q]

namespace HazewinkelSpecialChoice

variable (c : HazewinkelSpecialChoice)

/-- `μ(n, l) = ∏_{p ∣ nl} c(p, l)`: the factor by which `b` grows when the last entry `l` is
appended to a sequence of product `n`; it depends only on the product `nl` and on `l`.
See more: Hazewinkel, Formal Groups and Applications, (5.6.15).
Catalogue: ht-not-the-quantity-n-l. -/
def mu (n l : ℕ) : ℤ := ∏ p ∈ (n * l).primeFactors, c.c p l

/-- `b(i₁, …, i_s) = ∏_j ∏_{p ∣ i₁⋯i_j} c(p, i_j)`, i.e. `b(i₁) = ∏_{p ∣ i₁} c(p, i₁)` and
`b(i₁, …, i_s) = (∏_{p ∣ i₁⋯i_s} c(p, i_s)) · b(i₁, …, i_{s-1})` (`b() = 1`).
See more: Hazewinkel, Formal Groups and Applications, Definition (5.6.1).
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
def b (l : List ℕ) : ℤ := ∏ j ∈ Finset.range l.length, c.mu (l.take j).prod (l.getD j 1)

/-- `n(i₁, …, i_s) = b(i₁, …, i_s) / b(i₂, …, i_s)` (so `n(i₁) = b(i₁)`), computed in `ℚ`;
that it is an integer satisfying (5.2.1) is (5.6.10).
See more: Hazewinkel, Formal Groups and Applications, Definition (5.6.1).
Catalogue: ht-def-a-special-choice-of-the-n-i-1-i-s. -/
def n (l : List ℕ) : ℚ := c.b l / c.b l.tail

end HazewinkelSpecialChoice

/-- `f ∈ B[[X]]` is a logarithm of the formal group law `F` over `B`: `f(X) ≡ X` modulo degree `2`
and `f(F(X, Y)) = f(X) + f(Y)` (equivalently `F(X, Y) = f⁻¹(f(X) + f(Y))`).
See more: Hazewinkel, Formal Groups and Applications, §5.4, (5.4.1)-(5.4.3).
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
def IsLogarithm {B : Type*} [CommRing B] (F : FormalGroup B) (f : PowerSeries B) : Prop :=
  f.constantCoeff = 0 ∧ PowerSeries.coeff 1 f = 1 ∧
    f.subst F.toPowerSeries =
      f.subst (X 0 : MvPowerSeries (Fin 2) B) + f.subst (X 1 : MvPowerSeries (Fin 2) B)

/-- The logarithm `log_F` of a commutative formal group law `F` over a characteristic zero ring
`A`: the logarithm of `F` over `A ⊗ ℚ` (it exists and is unique, (5.4.1)-(5.4.3); this
definition picks it using `Classical.epsilon`).
See more: Hazewinkel, Formal Groups and Applications, §5.4, (5.4.1)-(5.4.3).
Catalogue: ht-def-logarithm-of-a-formal-group-law. -/
def logarithm {A : Type*} [CommRing A] [IsAddTorsionFree A] (F : FGL A) :
    PowerSeries (ℚ ⊗[ℤ] A) :=
  @Classical.epsilon _ ⟨0⟩ <| IsLogarithm <|
    F.toFormalGroup.map (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A).toRingHom

end FormalGroup

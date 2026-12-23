import Canon.RingTheory.MvPowerSeries.MultiIndex
import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Law
import Canon.RingTheory.FormalGroup.FunctionalEquation
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.PNat.Defs

noncomputable section

open Finset

/-- Hazewinkel's functional-equation ingredients: a subring `A` of a ring `K` (an injective
`Algebra A K`), a ring endomorphism `σ` of `K`, a prime `p`, a power `q = p ^ r` (`r ≥ 1`), an
ideal `𝔞` of `A` and elements `s₁, s₂, … ∈ K`, with `σ(a) ≡ a^q mod 𝔞` on `A`, `p ∈ 𝔞`,
`sᵢ 𝔞 ⊂ A`, and `𝔞^r b ⊂ A ⇒ 𝔞^r σ(b) ⊂ A` for `b ∈ K`.
See more: Hazewinkel, Formal Groups and Applications, §2.1, unnumbered (eqns 2.1.1-2.1.4).
Catalogue: ht-def-functional-equation-ingredients. -/
structure FunctionalEquationData (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] where
  /-- `A` is a subring of `K`. -/
  injective : Function.Injective (algebraMap A K)
  /-- The ring endomorphism `σ : K → K`. -/
  σ : K →+* K
  /-- The prime number `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  p_prime : p.Prime
  /-- The power `q` of `p`. -/
  q : ℕ
  /-- `q = p ^ r` with `r ≥ 1`. -/
  exists_q_eq : ∃ r, 0 < r ∧ q = p ^ r
  /-- The ideal `𝔞` of `A`. -/
  𝔞 : Ideal A
  /-- The elements `s₁, s₂, … ∈ K`. -/
  s : ℕ+ → K
  /-- (2.1.2) `σ(a) ≡ a^q mod 𝔞` for `a ∈ A` (in particular `σ(A) ⊂ A`). -/
  frobenius (a : A) : ∃ b ∈ 𝔞, σ (algebraMap A K a) = algebraMap A K (a ^ q + b)
  /-- (2.1.3) `p ∈ 𝔞`. -/
  p_mem : (p : A) ∈ 𝔞
  /-- (2.1.4) `sᵢ 𝔞 ⊂ A`. -/
  s_mul_mem (i : ℕ+) (a : A) : a ∈ 𝔞 → s i * algebraMap A K a ∈ (algebraMap A K).range
  /-- `𝔞^r b ⊂ A` implies `𝔞^r σ(b) ⊂ A`, for `r ∈ ℕ` and `b ∈ K`. -/
  σ_mul_mem (r : ℕ) (b : K) : (∀ a ∈ 𝔞 ^ r, algebraMap A K a * b ∈ (algebraMap A K).range) →
    ∀ a ∈ 𝔞 ^ r, algebraMap A K a * σ b ∈ (algebraMap A K).range

namespace PowerSeries

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- The series `f_g(X) = Σ dₙ Xⁿ` determined by the functional equation
`f_g(X) = g(X) + Σ_{i ≥ 1} sᵢ σ^i_* f_g(X^{q^i})` for `g = Σ bₙ Xⁿ` over `A`: `d₀ = 0` and, for
`n = q^r m` with `q ∤ m`, `dₙ = bₙ + s₁ σ(d_{n/q}) + ⋯ + s_r σ^r(d_{n/q^r})`. The source's `g` has
no constant term; `b₀` is not used.
See more: Hazewinkel, Formal Groups and Applications, §2.1, unnumbered (eqns 2.1.8-2.1.9).
Catalogue: ht-con-the-power-series-f-g-x-obtained-from-g-x-by-the-functional-e. -/
def functionalEquationSeries (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → K)
    (g : PowerSeries A) : PowerSeries K :=
  mk (go hq)
where
  /-- The coefficient `dₙ` of `f_g(X)`.
  See more: Hazewinkel, Formal Groups and Applications, §2.1, unnumbered (eqns 2.1.8-2.1.9).
  Catalogue: ht-con-the-power-series-f-g-x-obtained-from-g-x-by-the-functional-e. -/
  go (hq : 1 < q) : ℕ → K
    | 0 => 0
    | n + 1 => algebraMap A K (coeff (n + 1) g) + ∑ i ∈ range (n + 1),
        if q ^ (i + 1) ∣ n + 1 then s i.succPNat * (σ ^ (i + 1)) (go hq ((n + 1) / q ^ (i + 1)))
        else 0
  decreasing_by exact Nat.div_lt_self n.succ_pos (one_lt_pow₀ hq i.succ_ne_zero)

end PowerSeries

namespace MvPowerSeries

/-- `G ≡ H mod (I, degree m)` for power series over `K` and an ideal `I` of `A ⊂ K`: every
coefficient of `G - H` at a multi-index of total degree `< m` lies in `I`. Hazewinkel's
`mod (𝔞^r, degree m)` is `I = 𝔞 ^ r` (`𝔞⁰ = A`); the source states it for `K[[X, Y]]`.
See more: Hazewinkel, Formal Groups and Applications, §2.4, unnumbered.
Catalogue: ht-def-congruence-modulo-an-ideal-power-and-a-degree. -/
def ModEqIdealDegree {τ A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (I : Ideal A)
    (m : ℕ) (G H : MvPowerSeries τ K) : Prop :=
  ∀ n : τ →₀ ℕ, n.degree < m → ∃ a ∈ I, algebraMap A K a = coeff n (G - H)

/-- The `n`-tuple `f_g(X)` in `X = (X₁, …, Xₙ)` determined by
`f_g(X) = g(X) + Σ_{i ≥ 1} sᵢ σ^i_* f_g(X^{q^i})` (column vectors, `sᵢ ∈ K^{n×n}`), for an
`n`-tuple `g` over `A`: the coefficient vector is `d_m = b_m + Σ_{q^i ∣ m} sᵢ σ^i(d_{m/q^i})`
(divisibility entrywise), `d₀ = 0` (the source's `g` has no constant term).
See more: Hazewinkel, Formal Groups and Applications, §10.1, (10.1.1)-(10.1.2).
Catalogue: ht-con-functional-equation-lemma-construction. -/
def functionalEquationSeries {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {n : ℕ}
    (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) K)
    (g : Fin n → MvPowerSeries (Fin n) A) : Fin n → MvPowerSeries (Fin n) K :=
  fun j m ↦ go hq m.degree m j
where
  /-- The coefficient vector `d_m` of `f_g(X)`, for `m` of total degree `N`.
  See more: Hazewinkel, Formal Groups and Applications, §10.1, (10.1.1)-(10.1.2).
  Catalogue: ht-con-functional-equation-lemma-construction. -/
  go (hq : 1 < q) : ℕ → (Fin n →₀ ℕ) → Fin n → K
    | 0, _ => 0
    | N + 1, m => (fun j ↦ algebraMap A K (coeff m (g j))) + ∑ i ∈ range (N + 1),
        if ∀ j, q ^ (i + 1) ∣ m j then (s i.succPNat).mulVec fun j ↦ (σ ^ (i + 1))
          (go hq ((N + 1) / q ^ (i + 1)) (m.mapRange (· / q ^ (i + 1)) (Nat.zero_div _)) j)
        else 0
  decreasing_by exact Nat.div_lt_self N.succ_pos (one_lt_pow₀ hq i.succ_ne_zero)

end MvPowerSeries

namespace FormalGroup

/-- Hazewinkel's `f_S(X)` for a prime `p`: the `f_g(X)` over `K = ℚ[S] = ℚ[S₂, S₃, …]` for
`σ(Sᵢ) = Sᵢ^p`, `q = p`, `sᵢ = p⁻¹ S_{p^i}` and
`g(X) = X + Σ_{n ≥ 2} Sₙ Xⁿ - Σ_{i ≥ 1} S_{p^i} X^{p^i}`, whose coefficients lie in `A = ℤ[S]`.
The variable `Sₙ` is `X ⟨n, _⟩`, indexed by `n ≥ 2`.
See more: Hazewinkel, Formal Groups and Applications, §3.1, unnumbered (eqns 3.1.1-3.1.9).
Catalogue: ht-con-the-formal-group-law-f-s-x-y. -/
def hazewinkelLogS (p : ℕ) [Fact p.Prime] : PowerSeries (MvPolynomial {n : ℕ // 2 ≤ n} ℚ) :=
  let S : ℕ → MvPolynomial {n : ℕ // 2 ≤ n} ℚ := fun n ↦ if h : 2 ≤ n then .X ⟨n, h⟩ else 0
  PowerSeries.functionalEquationSeries (MvPolynomial.expand p).toRingHom p
    (Fact.out : p.Prime).one_lt (fun i ↦ MvPolynomial.C (p : ℚ)⁻¹ * S (p ^ (i : ℕ)))
    (PowerSeries.mk fun n ↦
      if n = 1 then 1 else if n ∈ (range (n + 1)).image (p ^ ·) then 0 else S n)

/-- Hazewinkel's `f_{θ_n}(X)` for a prime `p` and `n ≥ 1`: the `f_g(X)` over `ℚ` for `A = ℤ`,
`σ = id`, `q = p`, `sₙ = p⁻¹`, `sᵢ = 0` for `i ≠ n` and `g(X) = X`, so that
`f_{θ_n}(X) = X + p⁻¹ f_{θ_n}(X^{p^n}) = Σ_{k ≥ 0} p^{-k} X^{p^{nk}}`.
See more: Hazewinkel, Formal Groups and Applications, §3.2, unnumbered (eqns 3.2.1-3.2.3).
Catalogue: ht-con-the-formal-group-laws-f-theta-n-over-z-one-for-each-n. -/
def hazewinkelLogTheta (p : ℕ) [Fact p.Prime] (n : ℕ+) : PowerSeries ℚ :=
  PowerSeries.functionalEquationSeries (RingHom.id ℚ) p (Fact.out : p.Prime).one_lt
    (fun i ↦ if i = n then (p : ℚ)⁻¹ else 0) (PowerSeries.X : PowerSeries ℤ)

namespace FGL

/-- Hazewinkel's formal group law `F_S(X, Y) = f_S⁻¹(f_S(X) + f_S(Y))` over `ℤ[S] = ℤ[S₂, S₃, …]`:
the (commutative) law over `ℤ[S]` whose image over `ℚ[S]` satisfies
`f_S(F(X, Y)) = f_S(X) + f_S(Y)`. It exists by the functional-equation lemma 2.2 (i) and is then
unique (`ℤ[S] ⊂ ℚ[S]`, `f_S` invertible); this chooses it.
See more: Hazewinkel, Formal Groups and Applications, §3.1, unnumbered (eqns 3.1.1-3.1.9).
Catalogue: ht-con-the-formal-group-law-f-s-x-y. -/
def hazewinkelS (p : ℕ) [Fact p.Prime] : FGL (MvPolynomial {n : ℕ // 2 ≤ n} ℤ) :=
  @Classical.epsilon _ ⟨⟨𝔾ₐ⟩⟩ fun F ↦
    (hazewinkelLogS p).subst
        (F.toFormalGroup.map (MvPolynomial.map (Int.castRingHom ℚ))).toPowerSeries =
      (hazewinkelLogS p).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) _) +
        (hazewinkelLogS p).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _)

/-- Hazewinkel's formal group law `F_{θ_n}(X, Y) = f_{θ_n}⁻¹(f_{θ_n}(X) + f_{θ_n}(Y))` over `ℤ`, for
a prime `p` and `n ≥ 1`: the (commutative) law over `ℤ` whose image over `ℚ` satisfies
`f_{θ_n}(F(X, Y)) = f_{θ_n}(X) + f_{θ_n}(Y)`. It exists by the functional-equation lemma and is
then unique; this chooses it.
See more: Hazewinkel, Formal Groups and Applications, §3.2, unnumbered (eqns 3.2.1-3.2.3).
Catalogue: ht-con-the-formal-group-laws-f-theta-n-over-z-one-for-each-n. -/
def hazewinkelTheta (p : ℕ) [Fact p.Prime] (n : ℕ+) : FGL ℤ :=
  @Classical.epsilon _ ⟨⟨𝔾ₐ⟩⟩ fun F ↦
    (hazewinkelLogTheta p n).subst (F.toFormalGroup.map (Int.castRingHom ℚ)).toPowerSeries =
      (hazewinkelLogTheta p n).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) +
        (hazewinkelLogTheta p n).subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)

end FGL

end FormalGroup

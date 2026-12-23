import Canon.RingTheory.FormalGroup.Law
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.Int.ModEq

noncomputable section

universe u

open MvPowerSeries

namespace Finsupp

variable (K : Type*)

/-- Hazewinkel's set `D` of multi-indices: the `n ≠ 0` (i.e. `|n| ≥ 1`) not of the form `p^r e(i)`
for a prime `p`, `r ≥ 1` and an index `i`. Each `e(i)` lies in `D`, since `1` is not a prime power.
See more: Hazewinkel, Formal Groups and Applications, §11.1.2 (Some notation).
Catalogue: ht-not-multi-index-notation-for-the-universal-m-dimensional-formal. -/
def nonPrimePowerIndices : Set (K →₀ ℕ) :=
  {n | n ≠ 0 ∧ ∀ i k, IsPrimePow k → n ≠ single i k}

end Finsupp

namespace MvFormalGroup

variable (R : Type*) [CommSemiring R] (m : ℕ)

/-- The index type of the indeterminates `U(i, n)`, `i = 1, …, m`, `|n| ≥ 2`, of
`ℤ[U] = MvPolynomial (HazewinkelIndex m) ℤ`.
See more: Hazewinkel, Formal Groups and Applications, §11.1.2 (Some notation).
Catalogue: ht-not-multi-index-notation-for-the-universal-m-dimensional-formal. -/
abbrev HazewinkelIndex : Type := Fin m × {n : Fin m →₀ ℕ // 2 ≤ n.degree}

/-- `U(i, n)`: the indeterminate for `|n| ≥ 2`, and `U(i, e(j)) = 1` if `i = j`, `0` if `i ≠ j`.
For `n = 0`, which the source never uses, `U(i, 0) = 0`.
See more: Hazewinkel, Formal Groups and Applications, §11.1.2 (Some notation).
Catalogue: ht-not-multi-index-notation-for-the-universal-m-dimensional-formal. -/
def hazewinkelU (i : Fin m) (n : Fin m →₀ ℕ) : MvPolynomial (HazewinkelIndex m) R :=
  if h : 2 ≤ n.degree then MvPolynomial.X (i, ⟨n, h⟩) else if n = .single i 1 then 1 else 0

/-- The `m × m` matrix `U_q = (U(i, q e(j)))_{i,j}`, for `q` a prime power (`U_1` is the identity).
See more: Hazewinkel, Formal Groups and Applications, §11.1.2 (Some notation).
Catalogue: ht-not-multi-index-notation-for-the-universal-m-dimensional-formal. -/
def hazewinkelUMatrix (q : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (HazewinkelIndex m) R) :=
  Matrix.of fun i j ↦ hazewinkelU R m i (q • .single j 1)

/-- The column vector `U_d = (U(1, d), …, U(m, d))`, for a multi-index `d ≠ 0`.
See more: Hazewinkel, Formal Groups and Applications, §11.1.2 (Some notation).
Catalogue: ht-not-multi-index-notation-for-the-universal-m-dimensional-formal. -/
def hazewinkelUVec (d : Fin m →₀ ℕ) : Fin m → MvPolynomial (HazewinkelIndex m) R :=
  fun i ↦ hazewinkelU R m i d

/-- A choice of integers `n(q₁, …, q_t)`, for sequences of prime powers `qᵢ = pᵢ^{sᵢ}`, with
(11.1.1): `n ≡ 1 mod p₁^r` if `p₁ = ⋯ = p_r ≠ p_{r+1}`, and `n ≡ 0 mod p₂^{r-1}` if
`p₁ ≠ p₂ = ⋯ = p_r ≠ p_{r+1}` (`p_{r+1}` vacuous for `r = t`); `r` is the length of the maximal
initial run of the prime. Values off sequences of prime powers are not used. The source takes over
the conditions of its one-dimensional choice, and with them `n(q₁) = 1`, which it does not print
again; with `n(2) = 3` the law `H_U` would not be universal.
See more: Hazewinkel, Formal Groups and Applications, §11.1, (11.1.1), (11.1.3)-(11.1.4).
Catalogue: ht-con-universal-formal-group-law. -/
structure HazewinkelChoice where
  /-- The chosen integer `n(q₁, …, q_t)`. -/
  n : List ℕ → ℤ
  /-- `n(q₁) = 1`. -/
  n_singleton (q : ℕ) : IsPrimePow q → n [q] = 1
  /-- `n(q₁, …, q_t) ≡ 1 mod p₁^r`, `r` the length of the initial run of `p₁`. -/
  modEq_one (q : ℕ) (l : List ℕ) : (∀ x ∈ q :: l, IsPrimePow x) →
    n (q :: l) ≡ 1 [ZMOD q.minFac ^ ((q :: l).takeWhile fun x ↦ x.minFac = q.minFac).length]
  /-- `n(q₁, q₂, …, q_t) ≡ 0 mod p₂^{r-1}` if `p₁ ≠ p₂`, `r - 1` the length of the run of `p₂`. -/
  modEq_zero (q₁ q₂ : ℕ) (l : List ℕ) : (∀ x ∈ q₁ :: q₂ :: l, IsPrimePow x) →
    q₁.minFac ≠ q₂.minFac →
    n (q₁ :: q₂ :: l) ≡ 0
      [ZMOD q₂.minFac ^ ((q₂ :: l).takeWhile fun x ↦ x.minFac = q₂.minFac).length]

namespace HazewinkelChoice

/-- `d(q₁, …, q_t) = (n(q₁, …, q_t) / p₁) (n(q₂, …, q_t) / p₂) ⋯ (n(q_t) / p_t)`, the product over
the final segments, with `pᵢ = qᵢ.minFac` (not `qᵢ`); `d() = 1` for the empty sequence.
See more: Hazewinkel, Formal Groups and Applications, (11.2.1).
Catalogue: ht-def-the-quantity-d-q-1-q-t-attached-to-a-sequence-of-prime-power. -/
def seqCoeff (χ : HazewinkelChoice) : List ℕ → ℚ
  | [] => 1
  | q :: l => (χ.n (q :: l) : ℚ) / q.minFac * χ.seqCoeff l

end HazewinkelChoice

/-- The column vector `U_{q₁} U_{q₂}^{(q₁)} ⋯ U_{q_t}^{(q₁⋯q_{t-1})} U_d^{(q₁⋯q_t)}`, by the
recursion `U_{q₁} (U_{q₂} ⋯ U_d^{(q₂⋯q_t)})^{(q₁)}` (`M^{(r)}` is `MvPolynomial.expand r`
entrywise).
See more: Hazewinkel, Formal Groups and Applications, §11.1, (11.1.1), (11.1.3)-(11.1.4).
Catalogue: ht-con-universal-formal-group-law. -/
def hazewinkelMonomial : List ℕ → (Fin m →₀ ℕ) → Fin m → MvPolynomial (HazewinkelIndex m) R
  | [], d => hazewinkelUVec R m d
  | q :: l, d => (hazewinkelUMatrix R m q).mulVec fun i ↦ MvPolynomial.expand q
      (hazewinkelMonomial l d i)

/-- The coefficient vector `a_n = Σ d(q₁, …, q_t) U_{q₁} U_{q₂}^{(q₁)} ⋯ U_d^{(q₁⋯q_t)}` over the
(finitely many) `(q₁, …, q_t, d)`, `t ≥ 0`, `qᵢ` prime powers, `d ∈ D`, `q₁ ⋯ q_t d = n`; `a_0 = 0`.
See more: Hazewinkel, Formal Groups and Applications, §11.1, (11.1.1), (11.1.3)-(11.1.4).
Catalogue: ht-con-universal-formal-group-law. -/
def hazewinkelLogCoeff (χ : HazewinkelChoice) (n : Fin m →₀ ℕ) :
    Fin m → MvPolynomial (HazewinkelIndex m) ℚ :=
  ∑ᶠ x ∈ {x : List ℕ × (Fin m →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices (Fin m) ∧ x.1.prod • x.2 = n},
    (χ.seqCoeff x.1 : ℚ) • hazewinkelMonomial ℚ m x.1 x.2

/-- The `m`-tuple `h_U(X) = Σ_{|n| ≥ 1} a_n X^n` over `ℚ[U]`.
See more: Hazewinkel, Formal Groups and Applications, §11.1, (11.1.1), (11.1.3)-(11.1.4).
Catalogue: ht-con-universal-formal-group-law. -/
def hazewinkelLog (χ : HazewinkelChoice) :
    Fin m → MvPowerSeries (Fin m) (MvPolynomial (HazewinkelIndex m) ℚ) :=
  fun i n ↦ hazewinkelLogCoeff m χ n i

/-- Hazewinkel's `H_U(X, Y) = h_U⁻¹(h_U(X) + h_U(Y))`: the `m`-dimensional law over `ℤ[U]` whose
image over `ℚ[U]` satisfies `h_U(H_U(X, Y)) = h_U(X) + h_U(Y)`. It exists by Theorem (11.1.5) and
is then unique (`ℤ[U] ⊂ ℚ[U]`, `h_U ≡ X mod degree 2`); this chooses it.
See more: Hazewinkel, Formal Groups and Applications, §11.1, (11.1.1), (11.1.3)-(11.1.4).
Catalogue: ht-con-universal-formal-group-law. -/
def hazewinkelUniversal (χ : HazewinkelChoice) :
    MvFormalGroup (MvPolynomial (HazewinkelIndex m) ℤ) m :=
  @Classical.epsilon _ ⟨additive _ m⟩ fun F ↦ ∀ i,
    (hazewinkelLog m χ i).subst (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
      (hazewinkelLog m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
        (hazewinkelLog m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _))

variable {A : Type*} [CommRing A] {m}

/-- An `m`-dimensional law `F` is curvilinear when, writing
`Fᵢ(X, Y) = Xᵢ + Yᵢ + Σ a_{k,l}(i) X^k Y^l`, `a_{k,l}(i) = 0` whenever `|k| |l| ≥ 1` and `kl = 0`
(`k`, `l` nonzero with disjoint supports).
Here `X^k Y^l` is the monomial at `e` with `e (0, j) = kⱼ`, `e (1, j) = lⱼ`.
See more: Hazewinkel, Formal Groups and Applications, (12.1.1).
Catalogue: ht-def-curvilinear-formal-group-law. -/
def IsCurvilinear (F : MvFormalGroup A m) : Prop :=
  ∀ (i : Fin m) (e : Fin 2 × Fin m →₀ ℕ), (∃ j, e (0, j) ≠ 0) → (∃ j, e (1, j) ≠ 0) →
    (∀ j, e (0, j) = 0 ∨ e (1, j) = 0) → coeff e (F.toFun i) = 0

/-- A commutative curvilinear `m`-dimensional law `F` over `L` is universal curvilinear when for
every commutative curvilinear `m`-dimensional law `G` over a ring `A` (in the universe of `L`) there
is a unique ring homomorphism `φ : L → A` with `φ_* F = G` (coefficientwise). The commutativity of
`F` and `G` is the standing assumption of the source's §12.
See more: Hazewinkel, Formal Groups and Applications, Definition (12.3.1).
Catalogue: ht-def-universal-curvilinear-formal-group-law. -/
def IsUniversalCurvilinear {L : Type u} [CommRing L] (F : MvFormalGroup L m) : Prop :=
  F.IsComm ∧ F.IsCurvilinear ∧ ∀ (B : Type u) [CommRing B] (G : MvFormalGroup B m), G.IsComm →
    G.IsCurvilinear → ∃! φ : L →+* B, ∀ i, (F.toFun i).map φ = G.toFun i

end MvFormalGroup

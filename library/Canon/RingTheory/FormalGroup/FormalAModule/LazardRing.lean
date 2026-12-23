import Canon.RingTheory.FormalGroup.FormalAModule.Basic
import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Canon.RingTheory.FormalGroup.Logarithm
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

noncomputable section

open MvPolynomial

variable {A : Type*} [CommRing A]

/-- The coefficients `y_n(a) ∈ A[T_1, T_2, …]` of `ρ(a, T)(X)`: `y_0(a) = a` and
`y_n(a) = T_1 y_{n-1}(a)^p + ⋯ + T_n y_0(a)^{pⁿ} - T_n a`, `A` of characteristic `p`.
See more: Hazewinkel, Formal Groups and Applications, Example (21.1.10).
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
def FormalAModule.artinHasseCoeff (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    ℕ → MvPolynomial ℕ+ A
  | 0 => C a
  | n + 1 => (∑ i : Fin (n + 1), X ⟨(i : ℕ) + 1, Nat.succ_pos _⟩ *
      FormalAModule.artinHasseCoeff p a (n - i) ^ p ^ ((i : ℕ) + 1)) - X ⟨n + 1, n.succ_pos⟩ * C a
termination_by n => n
decreasing_by omega

/-- The Artin–Hasse-like series `ρ(a, T)(X) = y_0(a)X + y_1(a)X^p + y_2(a)X^{p²} + ⋯` over
`A[T_1, T_2, …]`, `A` of characteristic `p`: a formal `A`-module structure `a ↦ ρ(a, T)` on `𝔾_a`.
See more: Hazewinkel, Formal Groups and Applications, Example (21.1.10).
Catalogue: ht-con-artin-hasse-like-power-series-a-t-x-giving-nontrivial-formal. -/
def FormalAModule.artinHasseSeries (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    PowerSeries (MvPolynomial ℕ+ A) :=
  PowerSeries.mk fun k ↦ if p ^ Nat.log p k = k then artinHasseCoeff p a (Nat.log p k) else 0

/-- The decomposables `D^n ⊆ L^n` of an `ℕ`-graded `A`-algebra `L = ⨁ Lⁿ` (for `L_A`, `n - 1`
in place of `n`): the span of the products `xy`, `x ∈ Lⁱ`, `y ∈ Lʲ`, `i + j = n`, `i, j < n`.
See more: Hazewinkel, Formal Groups and Applications, (21.2.8).
Catalogue: ht-def-decomposables-submodule-of-la. -/
def GradedAlgebra.decomposables {L : Type*} [CommRing L] [Algebra A L] (𝒜 : ℕ → Submodule A L)
    (n : ℕ) : Submodule A (𝒜 n) :=
  Submodule.span A {z | ∃ i j, i < n ∧ j < n ∧ i + j = n ∧ ∃ x ∈ 𝒜 i, ∃ y ∈ 𝒜 j, (z : L) = x * y}

open Classical in
/-- `f⁻¹(g(f(X)))` for a logarithm `f`, `f'(0)` a unit (`0` otherwise); `g = aX` gives `ρ(a)`.
See more: Hazewinkel, Formal Groups and Applications, Construction (21.4.1).
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
def PowerSeries.logConj {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  if h : IsUnit (PowerSeries.coeff 1 f) then (f.substInvOfIsUnit h).subst (g.subst f) else 0

namespace FormalAModule

variable (A) in
/-- The generic logarithm `f(X) = X + Σ_{i ≥ 2} z_i X^i` over `A[z_2, z_3, …]`.
See more: Hazewinkel, Formal Groups and Applications, Construction (21.4.1).
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
def genericLog : PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} A) :=
  PowerSeries.mk fun n ↦ if h : 2 ≤ n then X ⟨n, h⟩ else if n = 1 then 1 else 0

/-- `A` a field of characteristic `0`: `F^u_A = f⁻¹(f(X) + f(Y))`, `ρ(a) = f⁻¹(af(X))` over
`L_A = A[z_2, z_3, …]`, `f` the generic logarithm; a universal formal `A`-module.
See more: Hazewinkel, Formal Groups and Applications, Construction (21.4.1).
Catalogue: ht-con-explicit-universal-formal-a-module-for-a-a-field-of-characte. -/
def universalCharZero (A : Type*) [Field A] [CharZero A] :
    FormalGroup.FGL (MvPolynomial {i : ℕ // 2 ≤ i} A) ×
      (A → PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} A)) :=
  (FormalGroup.FGL.ofLogarithm (genericLog A)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, genericLog, PowerSeries.coeff_mk]
          simp only [nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, ↓reduceDIte, zero_ne_one, ↓reduceIte])
      (by rw [genericLog, PowerSeries.coeff_mk]
          simp only [Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte]),
    fun a ↦ (genericLog A).logConj (a • PowerSeries.X))

/-- `A` a discrete valuation ring with infinite residue field: `F = f⁻¹(f(X) + f(Y))`,
`ρ_F(a) = f⁻¹(af(X))` over `A[z_2, z_3, …]`, `f` the generic logarithm; universal.
See more: Hazewinkel, Formal Groups and Applications, (21.4.20).
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with. -/
def universalInfiniteResidue (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Infinite (IsLocalRing.ResidueField A)] :
    FormalGroup.FGL (MvPolynomial {i : ℕ // 2 ≤ i} A) ×
      (A → PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} A)) :=
  (FormalGroup.FGL.ofLogarithm (genericLog A)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, genericLog, PowerSeries.coeff_mk]
          simp only [nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, ↓reduceDIte, zero_ne_one, ↓reduceIte])
      (by rw [genericLog, PowerSeries.coeff_mk]
          simp only [Nat.not_ofNat_le_one, ↓reduceDIte, ↓reduceIte]),
    fun a ↦ (genericLog A).logConj (a • PowerSeries.X))

open Classical in
/-- The logarithm `f(X) = X + Σ_{i not a power of p} z_i X^i` of `universalCharP` over
`L_A = A[z_i; i ≥ 2, i not a power of q]`, `q = #A` (`0` if `A` is infinite).
See more: Hazewinkel, Formal Groups and Applications, (21.4.6)-(21.4.7).
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
def charPLog (A : Type*) [Field A] (p : ℕ) :
    PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i ∧ ∀ k, Nat.card A ^ k ≠ i} A) :=
  PowerSeries.mk fun n ↦ if h : 2 ≤ n ∧ (∀ k, Nat.card A ^ k ≠ n) ∧ ∀ k, p ^ k ≠ n then
    X ⟨n, h.1, h.2.1⟩ else if n = 1 then 1 else 0

open Classical in
/-- The map `ψ : A[T_1, T_2, …] → L_A` of `universalCharP`: `ψ(T_i) = z_{p^i}`, and `ψ(T_i) = 0`
when `p^i` is a power of `q = #A` (`0` if `A` is infinite).
See more: Hazewinkel, Formal Groups and Applications, (21.4.6)-(21.4.7).
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
def charPPsi (A : Type*) [Field A] (p : ℕ) :
    MvPolynomial ℕ+ A →ₐ[A] MvPolynomial {i : ℕ // 2 ≤ i ∧ ∀ k, Nat.card A ^ k ≠ i} A :=
  aeval fun i ↦ if h : 2 ≤ p ^ (i : ℕ) ∧ ∀ k, Nat.card A ^ k ≠ p ^ (i : ℕ) then X ⟨_, h⟩ else 0

/-- `A` a field of characteristic `p`, `q = #A` (`0` if infinite): over `L_A = A[z_i; i ≥ 2, i not
a power of q]`, `F = f⁻¹(f(X) + f(Y))` and `ρ(a) = f⁻¹(ψ_*ρ(a, T)(f(X)))`, with `f = charPLog`
and `ψ = charPPsi`.
See more: Hazewinkel, Formal Groups and Applications, (21.4.6)-(21.4.7).
Catalogue: ht-con-universal-formal-a-module-for-a-a-field-of-characteristic-p. -/
def universalCharP (A : Type*) [Field A] (p : ℕ) [Fact p.Prime] [CharP A p] :
    FormalGroup.FGL (MvPolynomial {i : ℕ // 2 ≤ i ∧ ∀ k, Nat.card A ^ k ≠ i} A) ×
      (A → PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i ∧ ∀ k, Nat.card A ^ k ≠ i} A)) :=
  (FormalGroup.FGL.ofLogarithm (charPLog A p)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, charPLog, PowerSeries.coeff_mk]
          simp only [ne_eq, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, Nat.pow_eq_zero, not_and,
            Decidable.not_not, false_and, ↓reduceDIte, zero_ne_one, ↓reduceIte])
      (by rw [charPLog, PowerSeries.coeff_mk]
          simp only [ne_eq, Nat.not_ofNat_le_one, pow_eq_one_iff, not_or, false_and, ↓reduceDIte,
            ↓reduceIte]),
    fun a ↦ (charPLog A p).logConj ((artinHasseSeries p a).map (charPPsi A p).toRingHom))

variable (A) in
open Classical in
/-- The seed `g(X) = X + Σ_{i ≥ 2, i not a power of q} S_i X^i` over `A[S_2, S_3, …]` of the
logarithm `f^S_A` of `universalDVR`, `q` the residue field size.
See more: Hazewinkel, Formal Groups and Applications, (21.4.8)-(21.4.9).
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
def dvrSeed (q : ℕ) : PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} A) :=
  PowerSeries.mk fun n ↦ (if n = 1 then 1 else 0) +
    if h : 2 ≤ n ∧ q ^ Nat.log q n ≠ n then X ⟨n, h.1⟩ else 0

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `f^S_A(X) = X + Σ_{i ≥ 2, i ≠ q^j} S_i X^i + Σ_{j ≥ 1} π⁻¹ S_{q^j} σ^j_* f^S_A(X^{q^j})` over
`K[S_2, S_3, …]`, `q` the residue field size: the series `f_g` of (2.1.8)-(2.1.9) for the seed
`g = dvrSeed A q` over `A[S]`, `s_j = π⁻¹ S_{q^j}` and `σ = MvPolynomial.expand q` (`S_i ↦ S_i^q`).
See more: Hazewinkel, Formal Groups and Applications, (21.4.8)-(21.4.9).
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
def dvrLog (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (IsLocalRing.ResidueField A)] [Field K] [Algebra A K] (π : A) :
    PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} K) :=
  have hq : 1 < Nat.card (IsLocalRing.ResidueField A) := Finite.one_lt_card
  PowerSeries.functionalEquationSeries (A := MvPolynomial {i : ℕ // 2 ≤ i} A)
    (expand (Nat.card (IsLocalRing.ResidueField A))).toRingHom _ hq
    (fun j ↦ C (algebraMap A K π)⁻¹ * X ⟨Nat.card (IsLocalRing.ResidueField A) ^ (j : ℕ),
      hq.trans_le (Nat.le_self_pow j.ne_zero _)⟩)
    (dvrSeed A (Nat.card (IsLocalRing.ResidueField A)))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `A` a discrete valuation ring with uniformizer `π`, fraction field `K` and finite residue field
of `q` elements: `F^S_A = (f^S_A)⁻¹(f^S_A(X) + f^S_A(Y))`, `ρ^S_A(a) = (f^S_A)⁻¹(af^S_A(X))`, over
`K[S]`, `f^S_A = dvrLog A K π`; they have coefficients in `A[S]` and are universal (results).
See more: Hazewinkel, Formal Groups and Applications, (21.4.8)-(21.4.9).
Catalogue: ht-con-universal-formal-a-module-for-a-discrete-valuation-ring-with-2. -/
def universalDVR (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (IsLocalRing.ResidueField A)] [Field K] [Algebra A K] [IsFractionRing A K] (π : A) :
    FormalGroup.FGL (MvPolynomial {i : ℕ // 2 ≤ i} K) ×
      (A → PowerSeries (MvPolynomial {i : ℕ // 2 ≤ i} K)) :=
  (FormalGroup.FGL.ofLogarithm (dvrLog A K π)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dvrLog,
        PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk,
        PowerSeries.functionalEquationSeries.go])
      (by
        have hq : 1 < Nat.card (IsLocalRing.ResidueField A) := Finite.one_lt_card
        rw [dvrLog, PowerSeries.functionalEquationSeries, PowerSeries.coeff_mk,
          PowerSeries.functionalEquationSeries.go]
        simp only [algebraMap_def, zero_add, dvrSeed, ne_eq, PowerSeries.coeff_mk, ↓reduceIte,
          Nat.not_ofNat_le_one, Nat.log_one_right, pow_zero, not_true_eq_false, and_self,
          ↓reduceDIte, add_zero, map_one, Finset.range_one, Nat.dvd_one, pow_eq_one_iff, hq.ne',
          Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, Finset.sum_const_zero]),
    fun a ↦ (dvrLog A K π).logConj (algebraMap A K a • PowerSeries.X))

end FormalAModule

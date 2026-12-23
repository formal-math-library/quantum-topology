import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Law
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open MvPowerSeries Finset TensorProduct
namespace FormalAModule

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Indices `(n, i, j)` of the indeterminates `V_n(i, j)`, `n ≥ 1`, of `A[V]`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.2).
Catalogue: ht-not-notation-for-the-higher-dimensional-universal-construction-a. -/
abbrev VIdx (m : ℕ) := ℕ+ × Fin m × Fin m

/-- Indices of `A[S]`: `(n, i)` for `S(n, i)`, `|n| ≥ 2`, `n ≠ ℓ e(j)`; `(n, i, j)` for
`S_n(i, j)`, `n ≥ 2`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.2).
Catalogue: ht-not-notation-for-the-higher-dimensional-universal-construction-a. -/
abbrev SIdx (m : ℕ) :=
  ({n : Fin m →₀ ℕ // 2 ≤ n.degree ∧ ∀ (j : Fin m) (ℓ : ℕ), n ≠ Finsupp.single j ℓ} × Fin m) ⊕
    ({n : ℕ // 2 ≤ n} × Fin m × Fin m)

/-- The embedding `A[V] ↪ A[S]`, `V_n(i, j) ↦ S_{qⁿ}(i, j)` (for `q ≥ 2`).
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.2).
Catalogue: ht-not-notation-for-the-higher-dimensional-universal-construction-a. -/
def embedVS (A : Type*) [CommRing A] {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    MvPolynomial (VIdx m) A →ₐ[A] MvPolynomial (SIdx m) A :=
  MvPolynomial.rename fun v ↦
    .inr (⟨q ^ (v.1 : ℕ), hq.trans (le_self_pow (by omega) v.1.ne_zero)⟩, v.2)

/-- The projection `A[S] → A[V]`, `S_{qⁿ}(i, j) ↦ V_n(i, j)`, every other `S` to `0`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.2).
Catalogue: ht-not-notation-for-the-higher-dimensional-universal-construction-a. -/
def projSV (A : Type*) [CommRing A] (q m : ℕ) :
    MvPolynomial (SIdx m) A →ₐ[A] MvPolynomial (VIdx m) A :=
  MvPolynomial.aeval fun
    | .inl _ => 0
    | .inr (k, ij) => if q ^ Nat.log q k = k then MvPolynomial.X ((Nat.log q k).toPNat', ij) else 0

/-- The compositional inverse `f⁻¹` of `f ≡ X` mod degree `2`: its degree-`d` part is that of the
`d`-th iterate of `g ↦ X − (f − X)(g)` from `g = X` (whose fixed point is `f⁻¹`).
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def compInv (f : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin m) R :=
  fun i n ↦ coeff n ((fun g j ↦ X j - (f j - X j).subst g)^[n.degree] X i)

/-- The law `F(X, Y) = f⁻¹(f(X) + f(Y))` with logarithm `f`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def lawOfLog (f : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin 2 × Fin m) R :=
  fun i ↦ (compInv f i).subst fun j ↦ (f j).subst (fun k ↦ (X (0, k) : MvPowerSeries _ R)) +
    (f j).subst (fun k ↦ (X (1, k) : MvPowerSeries _ R))

/-- The endomorphism `ρ(a)(X) = f⁻¹(a f(X))` with logarithm `f`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def smulOfLog (f : Fin m → MvPowerSeries (Fin m) R) (a : R) : Fin m → MvPowerSeries (Fin m) R :=
  fun i ↦ (compInv f i).subst fun j ↦ a • f j

variable (A K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ} (hq : 2 ≤ q) (m : ℕ)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `f^V(X) = X + Σ_{i ≥ 1} π⁻¹ V_i σⁱ_* f^V(X^{qⁱ})` over `K[V]`: the series `f_g` of (10.1.2)
with `g = X` over `A[V]`, `sᵢ = π⁻¹ V_i`, `σ = MvPolynomial.expand q`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def logV : Fin m → MvPowerSeries (Fin m) (MvPolynomial (VIdx m) K) :=
  functionalEquationSeries (A := MvPolynomial (VIdx m) A) (MvPolynomial.expand q).toRingHom q hq
    (fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx m) K) •
      .of fun r j ↦ MvPolynomial.X (i, r, j))
    fun j ↦ X j

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `f^#(X) = X + Σ_{k ≥ 2, k ≠ qⁱ} S_k X^{(k)} + Σ_{i ≥ 1} π⁻¹ S_{qⁱ} σⁱ_* f^#(X^{qⁱ})` over
`K[S]`: the series `f_g` of (10.1.2) with `g = X + Σ_{k ≥ 2, k ≠ qⁱ} S_k X^{(k)}` over `A[S]`
(`X^{(k)} = (X_1^k, …, X_m^k)ᵀ`), `sᵢ = π⁻¹ S_{qⁱ}`, `σ = MvPolynomial.expand q`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def logSharp : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  functionalEquationSeries (A := MvPolynomial (SIdx m) A) (MvPolynomial.expand q).toRingHom q hq
    (fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (SIdx m) K) • .of fun r j ↦
      MvPolynomial.X (.inr (⟨q ^ (i : ℕ), hq.trans (le_self_pow (by omega) i.ne_zero)⟩, r, j)))
    fun r n ↦ coeff n (X r) + ∑ j, if h : n = Finsupp.single j (n j) ∧ 2 ≤ n j ∧
      q ^ Nat.log q (n j) ≠ n j then MvPolynomial.X (.inr (⟨n j, h.2.1⟩, r, j)) else 0

open scoped Classical in
/-- `f^S(X) = X + Σ_{|n| ≥ 2, n ≠ ℓ e(j)} S_n Xⁿ`, the column `S_n = (S(n, 1), …, S(n, m))ᵀ`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def logS : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  fun r n ↦ if h : 2 ≤ n.degree ∧ ∀ (j : Fin m) (ℓ : ℕ), n ≠ Finsupp.single j ℓ then
    MvPolynomial.X (.inl (⟨n, h⟩, r)) else if n = Finsupp.single r 1 then 1 else 0

/-- `f^{S#}(X) = f^#(f^S(X))`, the logarithm of `F^S`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def logSSharp : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  fun i ↦ (logSharp A K π hq m i).subst (logS K m)

/-- `F^V(X, Y) = (f^V)⁻¹(f^V(X) + f^V(Y))`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def lawV : Fin m → MvPowerSeries (Fin 2 × Fin m) (MvPolynomial (VIdx m) K) :=
  lawOfLog (logV A K π hq m)
/-- `ρ^V(a)(X) = (f^V)⁻¹(a f^V(X))`, `a ∈ A`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def smulV (a : A) : Fin m → MvPowerSeries (Fin m) (MvPolynomial (VIdx m) K) :=
  smulOfLog (logV A K π hq m) (algebraMap A _ a)
/-- `F^S(X, Y) = (f^{S#})⁻¹(f^{S#}(X) + f^{S#}(Y))`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def lawS : Fin m → MvPowerSeries (Fin 2 × Fin m) (MvPolynomial (SIdx m) K) :=
  lawOfLog (logSSharp A K π hq m)
/-- `ρ^S(a)(X) = (f^{S#})⁻¹(a f^{S#}(X))`, `a ∈ A`.
See more: Hazewinkel, Formal Groups and Applications, §25.4, (25.4.3)-(25.4.10).
Catalogue: ht-con-universal-m-dimensional-formal-a-modules-f-v-x-y-and-f-s-x-y. -/
def smulS (a : A) : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) K) :=
  smulOfLog (logSSharp A K π hq m) (algebraMap A _ a)

end FormalAModule

namespace FormalGroup

/-- Functional equation data for twisted Lubin–Tate laws: `A ⊆ K` a subring, `π ∈ A` a unit of
`K`, `σ` an endomorphism of `K`, `p` prime, `q = pʳ` (`r ≥ 1`), with (v) `σ(a) ≡ a^q mod πA` for
`a ∈ A`, (vi) `p ∈ πA`, and `σ(π) = u π` for a unit `u` of `A`.

This is the case `𝔞 = πA`, `s₁ = π⁻¹`, `sᵢ = 0` for `i ≥ 2`, of `FunctionalEquationData`. The last
condition is not on the source's list (i)–(vi), from which the source infers that the functional
equation lemma applies. The lemma also needs that `πʳ b ∈ A` implies `πʳ σ(b) ∈ A`, for `b ∈ K`.
Given (i)–(vi) this is the last condition, and it does not follow from them: take `A = 𝔽₂[t]`,
`K = 𝔽₂(t)`, `π = t`, `p = q = 2` and `σ(b) = b²`. It holds in the source's three examples, and
whenever `p` is a unit of `A` times a power of `π`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.1) The set up.
Catalogue: ht-def-functional-equation-data-for-twisted-one-dimensional-lubin-t. -/
structure TwistedLubinTate.Data (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] where
  /-- (i) `A` is a subring of `K`. -/ injective : Function.Injective (algebraMap A K)
  /-- (ii) The element `π`. -/ π : A
  /-- (ii) `π` is a unit of `K`. -/ isUnit_π : IsUnit (algebraMap A K π)
  /-- (iii) The endomorphism `σ`. -/ σ : K →+* K
  /-- (iv) The prime `p` and its power `q`. -/ (p q : ℕ)
  /-- (iv) `p` is prime. -/ p_prime : p.Prime
  /-- (iv) `q = pʳ` with `r ≥ 1`. -/ exists_q_eq : ∃ r, 0 < r ∧ q = p ^ r
  /-- (v) `σ(a) ≡ a^q mod πA`. -/
  frobenius : ∀ a : A, ∃ b : A, σ (algebraMap A K a) - algebraMap A K a ^ q = algebraMap A K (π * b)
  /-- (vi) `p ∈ πA`. -/ p_mem : (p : A) ∈ Ideal.span {π}
  /-- `σ(π)` is `π` times a unit of `A`. -/
  exists_σ_π_eq : ∃ u : Aˣ, σ (algebraMap A K π) = algebraMap A K (u * π) := by
    exact ⟨1, by simp [map_ofNat]⟩

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- A twisted Lubin–Tate logarithm over data `D`: `f ∈ K[[X]]`, `f ≡ X` mod degree `2`, with
`f(X) − π⁻¹ σ_* f(X^q) ∈ A[[X]]` (the functional equation of type `s₁ = π⁻¹`, `sᵢ = 0`, `i ≥ 2`).
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.2), unnumbered construction.
Catalogue: ht-con-twisted-lubin-tate-formal-group-law. -/
structure TwistedLubinTate (D : TwistedLubinTate.Data A K) where
  /-- The logarithm `f(X)`. -/ log : PowerSeries K
  /-- `f(0) = 0`. -/ constantCoeff_log : log.constantCoeff = 0
  /-- `f'(0) = 1`. -/ coeff_one_log : PowerSeries.coeff 1 log = 1
  /-- The coefficients of `f(X) − π⁻¹ σ_* f(X^q)` lie in `A`. -/
  funEq : ∀ n, ∃ a : A, PowerSeries.coeff n log - ((D.isUnit_π.unit⁻¹ : Kˣ) : K) *
    D.σ (if D.q ∣ n then PowerSeries.coeff (n / D.q) log else 0) = algebraMap A K a

/-- The twisted Lubin–Tate formal group law `F(X, Y) = f⁻¹(f(X) + f(Y))`.
See more: Hazewinkel, Formal Groups and Applications, §25.9, (25.9.2), unnumbered construction.
Catalogue: ht-con-twisted-lubin-tate-formal-group-law. -/
def TwistedLubinTate.law {D : TwistedLubinTate.Data A K} (F : TwistedLubinTate D) :
    MvPowerSeries (Fin 2) K :=
  (F.log.substInvOfIsUnit (by rw [F.coeff_one_log]; exact isUnit_one)).subst
    (F.log.subst (X 0 : MvPowerSeries (Fin 2) K) + F.log.subst (X 1 : MvPowerSeries (Fin 2) K))

/-- Data of (25.10.3) for an `A`-torsion free `A`-algebra `B` (`Module.IsTorsionFree A B`):
`σ_B` on `B ⊗_A K` extending `σ`, `σ_B(b) ≡ b^q mod πB`, matrices `b_i ∈ B^{m×m}`, `f ≡ X`
mod deg `2` with `f(X) − Σ_{i≥1} π⁻¹ b_i (σⁱ)_* f(X^{qⁱ}) ∈ B[[X]]^m`.
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.3) A construction.
Catalogue: ht-con-twisted-m-dimensional-formal-group-law-via-a-matrix-function. -/
structure TwistedMatrixLog (D : TwistedLubinTate.Data A K) (B : Type*) [CommRing B]
    [Algebra A B] [Module.IsTorsionFree A B] (m : ℕ) where
  /-- The endomorphism `σ_B`. -/ σB : B ⊗[A] K →+* B ⊗[A] K
  /-- `σ_B` restricts to `σ` on `K`. -/ σB_tmul : ∀ x : K, σB (1 ⊗ₜ x) = 1 ⊗ₜ D.σ x
  /-- `σ_B(b) ≡ b^q mod πB`. -/
  σB_frobenius : ∀ b : B, ∃ c : B, σB (b ⊗ₜ 1) - (b ⊗ₜ 1) ^ D.q = (D.π • c) ⊗ₜ 1
  /-- The matrices `b_i`. -/ b : ℕ → Matrix (Fin m) (Fin m) B
  /-- The logarithm `f(X)`. -/ log : Fin m → MvPowerSeries (Fin m) (B ⊗[A] K)
  /-- `f(X) ≡ X` mod degree `2`. -/
  log_linear : ∀ i (n : Fin m →₀ ℕ), n.degree ≤ 1 →
    coeff n (log i) = if n = Finsupp.single i 1 then 1 else 0
  /-- The coefficients of `f(X) − Σ_{i ≥ 1} π⁻¹ b_i (σⁱ)_* f(X^{qⁱ})` lie in `B`. -/
  funEq : ∀ i n, ∃ c : B, coeff n (log i) - ∑ k ∈ Icc 1 n.degree, ∑ j,
    (1 ⊗ₜ ((D.isUnit_π.unit⁻¹ : Kˣ) : K)) * (b k i j ⊗ₜ 1) *
      coeff n (MvPowerSeries.map (σB ^ k)
        ((log j).subst fun l ↦ (X l : MvPowerSeries _ _) ^ D.q ^ k)) = c ⊗ₜ 1

/-- The twisted `m`-dimensional formal group law `F(X, Y) = f⁻¹(f(X) + f(Y))` of (25.10.3).
See more: Hazewinkel, Formal Groups and Applications, §25.10, (25.10.3) A construction.
Catalogue: ht-con-twisted-m-dimensional-formal-group-law-via-a-matrix-function. -/
def TwistedMatrixLog.law {D : TwistedLubinTate.Data A K} {B : Type*} [CommRing B] [Algebra A B]
    [Module.IsTorsionFree A B] {m : ℕ} (T : TwistedMatrixLog D B m) :
    Fin m → MvPowerSeries (Fin 2 × Fin m) (B ⊗[A] K) :=
  FormalAModule.lawOfLog T.log

end FormalGroup

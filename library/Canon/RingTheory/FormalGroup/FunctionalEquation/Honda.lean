import Canon.RingTheory.FormalGroup.FunctionalEquation
import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Defs

noncomputable section

open Finset MvPowerSeries

/-- Honda's standing setting (20.3.1): a ring `A` with `K = A ⊗_ℤ ℚ` (the localization of `A` at
the nonzero integers, into which `A` injects, i.e. `A` has characteristic zero), an element `π`
with `A/πA` of prime characteristic `p`, an endomorphism `σ` of `K`, a power `q = p^r` (`r ≥ 1`),
with `σ(a) ≡ a^q mod πA` for `a ∈ A` and `σ(π) = wπ` for a unit `w ∈ A*`.
See more: Hazewinkel, Formal Groups and Applications, (20.3.1).
Catalogue: ht-con-the-standing-setting-for-honda-s-noncommutative-power-series. -/
structure HondaSetting (A K : Type*) [CommRing A] [CommRing K] [Algebra A K] where
  /-- `K = A ⊗_ℤ ℚ`, the localization of `A` at the nonzero integers. -/
  isLocalization : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) K
  /-- `A → A ⊗ ℚ` is injective (`A` has characteristic zero, without `ℤ`-torsion). -/
  injective : Function.Injective (algebraMap A K)
  /-- The element `π ∈ A`. -/
  π : A
  /-- The prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  p_prime : p.Prime
  /-- `A/πA` has characteristic `p`. -/
  charP : CharP (A ⧸ Ideal.span {π}) p
  /-- The endomorphism `σ : K → K`. -/
  σ : K →+* K
  /-- The power `q` of `p`. -/
  q : ℕ
  /-- `q = p ^ r` with `r ≥ 1`. -/
  exists_q_eq : ∃ r, 0 < r ∧ q = p ^ r
  /-- `σ(a) ≡ a^q mod πA` for `a ∈ A` (in particular `σ(A) ⊂ A`). -/
  frobenius (a : A) : ∃ b ∈ Ideal.span {π}, σ (algebraMap A K a) = algebraMap A K (a ^ q + b)
  /-- The unit `w` with `σ(π) = wπ`. -/
  w : Aˣ
  /-- `σ(π) = wπ`. -/
  σ_π : σ (algebraMap A K π) = algebraMap A K (w * π)

namespace SkewPowerSeries

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- The subring `S_σ[T]` of `R_σ[T]` of twisted power series with all coefficients in a subring
`S` of `R` stable under `σ`; Honda's `A_σ[T] ⊂ K^σ[T]` is `S = A` (stable by `σ(a) ≡ a^q`).
See more: Hazewinkel, Formal Groups and Applications, (20.3.2).
Catalogue: ht-con-the-noncommutative-twisted-power-series-ring-k-t-and-its-mat. -/
def subring (S : Subring R) (hS : ∀ x ∈ S, σ x ∈ S) : Subring (SkewPowerSeries σ) where
  carrier := {f | ∀ n, f.coeff n ∈ S}
  mul_mem' {f g} hf hg n := by
    have hσ (i : ℕ) : ∀ x ∈ S, (σ ^ i) x ∈ S := by
      induction i with
      | zero => intro x hx; simpa only [pow_zero, RingHom.coe_one, id_eq] using hx
      | succ i ih =>
        intro x hx
        rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
        exact hS _ (ih x hx)
    have e : (f * g).coeff n = ∑ p ∈ antidiagonal n, f.coeff p.1 * (σ ^ p.1) (g.coeff p.2) := by
      change PowerSeries.coeff n ((equivImage σ f : PowerSeries (Module.End ℤ R)) *
        (equivImage σ g : PowerSeries (Module.End ℤ R))) 1 = _
      simp only [equivImage, op, Equiv.coe_fn_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
        LinearMap.sum_apply, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_one,
        mul_one]
    rw [e]
    exact sum_mem fun p _ ↦ mul_mem (hf _) (hσ _ _ (hg _))
  one_mem' n := by
    change PowerSeries.coeff n (1 : PowerSeries (Module.End ℤ R)) 1 ∈ S
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  add_mem' {f g} hf hg n := by
    change PowerSeries.coeff n ((equivImage σ f : PowerSeries (Module.End ℤ R)) +
      (equivImage σ g : PowerSeries (Module.End ℤ R))) 1 ∈ S
    simpa only [equivImage, op, RingHom.coe_pow, Equiv.coe_fn_mk, map_add, PowerSeries.coeff_mk,
      LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, iterate_map_one, mul_one] using
      add_mem (hf n) (hg n)
  zero_mem' n := by
    change PowerSeries.coeff n (0 : PowerSeries (Module.End ℤ R)) 1 ∈ S
    simp only [map_zero, LinearMap.zero_apply, zero_mem]
  neg_mem' {f} hf n := by
    change PowerSeries.coeff n (-(equivImage σ f : PowerSeries (Module.End ℤ R))) 1 ∈ S
    simpa only [equivImage, op, RingHom.coe_pow, Equiv.coe_fn_mk, map_neg, PowerSeries.coeff_mk,
      LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, iterate_map_one, mul_one,
      neg_mem_iff] using neg_mem (hf n)

/-- The `l × m` matrix `Σ cᵢ Tⁱ` over `R_σ[T]` with coefficient matrices `cᵢ` written on the left
of `Tⁱ`; its `(a, b)` entry is `Σ (cᵢ)_{ab} Tⁱ`.
See more: Hazewinkel, Formal Groups and Applications, (20.3.2).
Catalogue: ht-con-the-noncommutative-twisted-power-series-ring-k-t-and-its-mat. -/
def ofCoeffMatrix {l m : ℕ} (c : ℕ → Matrix (Fin l) (Fin m) R) :
    Matrix (Fin l) (Fin m) (SkewPowerSeries σ) :=
  fun a b ↦ ⟨fun i ↦ c i a b⟩

/-- Honda's `*`-product: for `η = Σ Cᵢ Tⁱ ∈ K^σ[T]^{l×m}` and an `m`-tuple `f(X)` of power series in
`X = (X₁, …, Xₙ)`, the `l`-tuple `η * f(X) = Σ_{i ≥ 0} Cᵢ σⁱ(f)(X^{qⁱ})`, coefficientwise:
`[Xᵉ](η * f)_a = Σ_{qⁱ ∣ e} Σ_b (Cᵢ)_{ab} σⁱ([X^{e/qⁱ}] f_b)`. The source assumes `f(0) = 0` and
`q ≥ 2`; then `qⁱ ∣ e ≠ 0` forces `i ≤ deg e`, the range summed here. At `e = 0` only `C₀ f(0)` is
kept (the source's sum is `0` there).
See more: Hazewinkel, Formal Groups and Applications, §20.3.2-20.3.3.
Catalogue: ht-not-the-product-of-a-twisted-power-series-matrix-with-a-tuple-of. -/
def starProd {K : Type*} [CommRing K] {σ : K →+* K} {l m n : ℕ} (q : ℕ)
    (η : Matrix (Fin l) (Fin m) (SkewPowerSeries σ)) (f : Fin m → MvPowerSeries (Fin n) K) :
    Fin l → MvPowerSeries (Fin n) K :=
  fun a e ↦ ∑ i ∈ range (e.degree + 1), if ∀ j, q ^ i ∣ e j then
    ∑ b, (η a b).coeff i *
      (σ ^ i) (MvPowerSeries.coeff (e.mapRange (· / q ^ i) (Nat.zero_div _)) (f b))
    else 0

end SkewPowerSeries

namespace MvFormalGroup

variable {K : Type*} [CommRing K] {σ : K →+* K} {m : ℕ}

/-- Honda's `η_v = π I_m − Σ_{i ≥ 1} vᵢ Tⁱ ∈ K^σ[T]^{m×m}` for matrices `v₁, v₂, …`; the source's
`vᵢ` are over `A`, so that `η_v ∈ A_σ[T]^{m×m}`, and `(η_v⁻¹π) * i(X)` is `hondaLog (hondaEta π v)`.
See more: Hazewinkel, Formal Groups and Applications, §20.3.4-20.3.8.
Catalogue: ht-con-reinterpretation-of-functional-equation-logarithms-as-v-i-x. -/
def hondaEta (π : K) (v : ℕ+ → Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) (SkewPowerSeries σ) :=
  SkewPowerSeries.ofCoeffMatrix fun n ↦ if h : n = 0 then π • 1 else -v ⟨n, Nat.pos_of_ne_zero h⟩

/-- The coefficient matrices `Bₙ` of `u⁻¹u₀ = Σ Bₙ Tⁿ` for `u = Σ cᵢ Tⁱ ∈ K^σ[T]^{m×m}` with
`u₀ = c₀`: `B₀ = I` and `c₀ Bₙ₊₁ + Σ_{i=0}^{n} cᵢ₊₁ σⁱ⁺¹(Bₙ₋ᵢ) = 0` (`σ` entrywise). For
`c₀ = π I_m` (13.1.2) these are the `Bᵢ` of `u⁻¹π = I_m + Σ Bᵢ Tⁱ`; if `det c₀` is not a unit,
`Bₙ = 0` for `n ≥ 1` (Mathlib's `c₀⁻¹ = 0`).
See more: Hazewinkel, Formal Groups and Applications, §13.1, (13.1.1)-(13.1.5).
Catalogue: ht-con-honda-formal-group-law. -/
def hondaCoeff (u : Matrix (Fin m) (Fin m) (SkewPowerSeries σ)) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | n + 1 => -(u.map fun x ↦ x.coeff 0)⁻¹ * ∑ i ∈ range (n + 1),
      (u.map fun x ↦ x.coeff (i + 1)) * (hondaCoeff u (n - i)).map ⇑(σ ^ (i + 1))
decreasing_by omega

/-- Honda's logarithm `f(X) = (u⁻¹π) * i(X) = X + Σ_{i ≥ 1} Bᵢ X^{qⁱ}` (column vector
`X = (X₁, …, Xₘ)`, `Bᵢ = hondaCoeff u i`); for `u = η_v` it solves
`f(X) = X + Σ π⁻¹vᵢ σⁱ f(X^{qⁱ})`. The source's ⸢`Σ_{i ≥ 0}`⸣ (13.1.3) starts at `i = 1`.
See more: Hazewinkel, Formal Groups and Applications, §13.1, (13.1.1)-(13.1.5).
Catalogue: ht-con-honda-formal-group-law. -/
def hondaLog (u : Matrix (Fin m) (Fin m) (SkewPowerSeries σ)) (q : ℕ) :
    Fin m → MvPowerSeries (Fin m) K :=
  SkewPowerSeries.starProd q (SkewPowerSeries.ofCoeffMatrix (σ := σ) (hondaCoeff u)) X

/-- `F` is the `m`-dimensional Honda formal group law over `A ⊂ K` attached to `u`:
`F(X, Y) = f⁻¹(f(X) + f(Y))` with `f = hondaLog u q`, stated without the inverse as
`f(F(X, Y)) = f(X) + f(Y)` in `K[[X, Y]]`. The source's standing data (`K` discretely valued of
characteristic zero, `A` its integers, `σ(a) ≡ a^q mod 𝔪`, `u ∈ A_σ[T]^{m×m}`, `u ≡ π I_m`) are
hypotheses of Honda's theorem that such `F` exists.
See more: Hazewinkel, Formal Groups and Applications, §13.1, (13.1.1)-(13.1.5).
Catalogue: ht-con-honda-formal-group-law. -/
def IsHonda {A : Type*} [CommRing A] [Algebra A K] (u : Matrix (Fin m) (Fin m) (SkewPowerSeries σ))
    (q : ℕ) (F : MvFormalGroup A m) : Prop :=
  ∀ i, (hondaLog u q i).subst (fun j ↦ map (algebraMap A K) (F.toFun j)) =
    (hondaLog u q i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) K)) +
      (hondaLog u q i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) K))

end MvFormalGroup

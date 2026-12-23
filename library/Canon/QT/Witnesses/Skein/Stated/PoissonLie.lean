import Canon.Skein.Stated.PoissonLie
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FieldSimp

noncomputable section

open Finset Nat

namespace QT.Witnesses.Skein.Stated.PoissonLie

section General

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The general Leibniz rule for a derivation,
`Dⁿ(x y) = Σ_{i+j=n} (n choose i) Dⁱx Dʲy`. -/
theorem iterate_derivation_mul (D : Derivation ℚ A A) (n : ℕ) (x y : A) :
    (⇑D)^[n] (x * y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] x * (⇑D)^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] x * (⇑D)^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, mul_comm]

/-- Iterates of a derivation are `ℚ`-linear. -/
theorem iterate_derivation_smul (D : Derivation ℚ A A) (n : ℕ) (r : ℚ) (x : A) :
    (⇑D)^[n] (r • x) = r • (⇑D)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, D.map_smul, ih]

/-- The coefficient `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb` of `m ∘ exp(ε D ⊗ E)`. -/
def expCoeff (D E : Derivation ℚ A A) (n : ℕ) : A →ₗ[ℚ] A →ₗ[ℚ] A :=
  ((n ! : ℚ)⁻¹) • (LinearMap.mul ℚ A).compl₁₂ ((D : A →ₗ[ℚ] A) ^ n) ((E : A →ₗ[ℚ] A) ^ n)

/-- `μₙ(a, b) = (1/n!) Dⁿa · Eⁿb`. -/
theorem expCoeff_apply (D E : Derivation ℚ A A) (n : ℕ) (a b : A) :
    expCoeff D E n a b = (n ! : ℚ)⁻¹ • ((⇑D)^[n] a * (⇑E)^[n] b) := by
  simp [expCoeff, Module.End.pow_apply]

/-- The multinomial weight `1 / (r! s! j!)`. -/
theorem inv_factorial_mul_choose (r s j : ℕ) :
    ((r + s)! : ℚ)⁻¹ * ((j ! : ℚ)⁻¹ * ((r + s).choose r : ℚ)) =
      (r ! : ℚ)⁻¹ * (s ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹ := by
  rw [Nat.choose_symm_add]
  have h : (((r + s).choose s : ℕ) : ℚ) * r ! * s ! = (r + s)! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r s
  have hr : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero r)
  have hs : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (factorial_ne_zero s)
  have hC : (((r + s).choose s : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left s r)).ne'
  rw [← h]
  field_simp

/-- `μ_i(μ_j(a, b), c)` expanded by the Leibniz rule. -/
theorem expCoeff_expCoeff_left (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i (expCoeff D E j a b) c =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + j] a * (⇑D)^[q.2] ((⇑E)^[j] b) * (⇑E)^[q.1 + q.2] c) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, sum_mul, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑D) r j a]
  simp only [smul_mul_assoc]

/-- `μ_i(a, μ_j(b, c))` expanded by the Leibniz rule. -/
theorem expCoeff_expCoeff_right (D E : Derivation ℚ A A) (i j : ℕ) (a b c : A) :
    expCoeff D E i a (expCoeff D E j b c) =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑D)^[q.1 + q.2] a * ((⇑E)^[q.1] ((⇑D)^[j] b) * (⇑E)^[q.2 + j] c)) := by
  rw [expCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, mul_sum, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    Function.iterate_add_apply (⇑E) s j]
  simp only [mul_smul_comm]

/-- `m ∘ exp(ε D ⊗ E)` is associative when `D` and `E` commute. -/
theorem expCoeff_assoc (D E : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x)) (n : ℕ)
    (a b c : A) :
    ∑ p ∈ antidiagonal n, expCoeff D E p.1 (expCoeff D E p.2 a b) c =
      ∑ p ∈ antidiagonal n, expCoeff D E p.1 a (expCoeff D E p.2 b c) := by
  have hc : Function.Commute (⇑D) (⇑E) := hDE
  simp only [expCoeff_expCoeff_left, expCoeff_expCoeff_right]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2 + x.2.1, x.2.2), (x.1.2, x.2.1)⟩)
    (fun x => ⟨(x.2.2 + x.1.2, x.2.1), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rw [(hc.iterate_iterate s j) b, add_comm r j, ← mul_assoc]
    congr 1
    ring

/-- The star product `μ_ε = m ∘ exp(ε D ⊗ E)` of two commuting derivations. -/
def expStarProduct (D E : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x)) :
    StarProduct ℚ A where
  coeff := expCoeff D E
  coeff_zero := by
    refine LinearMap.ext₂ fun a b => ?_
    simp [expCoeff_apply]
  assoc := expCoeff_assoc D E hDE

/-- The coefficient `Tₙ = δⁿ / n!` of `T = exp(ħ δ)`. -/
def expGaugeCoeff (δ : Derivation ℚ A A) (n : ℕ) : A →ₗ[ℚ] A :=
  ((n ! : ℚ)⁻¹) • ((δ : A →ₗ[ℚ] A) ^ n)

/-- `Tₙ a = (1/n!) δⁿ a`. -/
theorem expGaugeCoeff_apply (δ : Derivation ℚ A A) (n : ℕ) (a : A) :
    expGaugeCoeff δ n a = (n ! : ℚ)⁻¹ • (⇑δ)^[n] a := by
  simp [expGaugeCoeff, Module.End.pow_apply]

/-- `T_i(μ_j(a, b))` expanded by the Leibniz rule. -/
theorem expGaugeCoeff_expCoeff (D E δ : Derivation ℚ A A) (i j : ℕ) (a b : A) :
    expGaugeCoeff δ i (expCoeff D E j a b) =
      ∑ q ∈ antidiagonal i, ((q.1 ! : ℚ)⁻¹ * (q.2 ! : ℚ)⁻¹ * (j ! : ℚ)⁻¹) •
        ((⇑δ)^[q.1] ((⇑D)^[j] a) * (⇑δ)^[q.2] ((⇑E)^[j] b)) := by
  rw [expGaugeCoeff_apply, expCoeff_apply, iterate_derivation_smul, iterate_derivation_mul,
    smul_sum, smul_sum]
  refine sum_congr rfl fun ⟨r, s⟩ hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hq
  subst hq
  rw [← inv_factorial_mul_choose, ← smul_smul, ← smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]

/-- `μ_i(T_r a, T_s b)` with the scalars collected. -/
theorem expCoeff_expGaugeCoeff (D E δ : Derivation ℚ A A) (i r s : ℕ) (a b : A) :
    expCoeff D E i (expGaugeCoeff δ r a) (expGaugeCoeff δ s b) =
      ((i ! : ℚ)⁻¹ * (r ! : ℚ)⁻¹ * (s ! : ℚ)⁻¹) •
        ((⇑D)^[i] ((⇑δ)^[r] a) * (⇑E)^[i] ((⇑δ)^[s] b)) := by
  rw [expCoeff_apply, expGaugeCoeff_apply, expGaugeCoeff_apply, iterate_derivation_smul,
    iterate_derivation_smul, smul_mul_smul_comm, smul_smul, mul_assoc]

/-- `T = exp(ħ δ)` is multiplicative for `m ∘ exp(ħ D ⊗ E)` when `δ` commutes with `D`
and `E`. -/
theorem expGauge_map_mul (D E δ : Derivation ℚ A A) (hD : ∀ x, δ (D x) = D (δ x))
    (hE : ∀ x, δ (E x) = E (δ x)) (n : ℕ) (a b : A) :
    ∑ p ∈ antidiagonal n, expGaugeCoeff δ p.1 (expCoeff D E p.2 a b) =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2,
        expCoeff D E x.1 (expGaugeCoeff δ y.1 a) (expGaugeCoeff δ y.2 b) := by
  have hcD : Function.Commute (⇑δ) (⇑D) := hD
  have hcE : Function.Commute (⇑δ) (⇑E) := hE
  simp only [expGaugeCoeff_expCoeff, expCoeff_expGaugeCoeff]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.2, x.1.1), x.2⟩) (fun x => ⟨(x.1.2, x.1.1), x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rfl
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    rfl
  · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ -
    simp only
    rw [(hcD.iterate_iterate r j) a, (hcE.iterate_iterate s j) b]
    congr 1
    ring

/-- The gauge automorphism `T = exp(ħ δ)` of `m ∘ exp(ħ D ⊗ E)`. -/
def expGauge (D E δ : Derivation ℚ A A) (hDE : ∀ x, D (E x) = E (D x))
    (hD : ∀ x, δ (D x) = D (δ x)) (hE : ∀ x, δ (E x) = E (δ x)) :
    StarProduct.GaugeEquivalence (expStarProduct D E hDE) (expStarProduct D E hDE) where
  coeff := expGaugeCoeff δ
  coeff_zero := by
    ext a
    simp [expGaugeCoeff_apply]
  map_mul := expGauge_map_mul D E δ hD hE

end General

open MvPolynomial

/-- The partial derivatives `∂/∂y` and `∂/∂x` of `ℚ[x, y]` commute. -/
theorem pderiv_one_pderiv_zero (f : MvPolynomial (Fin 2) ℚ) :
    pderiv 1 (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  have h : ⁅(pderiv 1 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)),
      (pderiv 0 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))⁆ = 0 := by
    refine derivation_ext fun i => ?_
    fin_cases i <;> simp [Derivation.commutator_apply]
  have := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _ => D f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

/-- The standard-ordered star product on `ℚ[x, y]` (`x = X 0`, `y = X 1`):
`f ⋆ g = Σₙ (ħⁿ / n!) ∂ʸⁿf ∂ˣⁿg`, the deformation quantization of the symplectic plane
(the Weyl algebra, `y ⋆ x − x ⋆ y = ħ`). -/
def weylStar : StarProduct ℚ (MvPolynomial (Fin 2) ℚ) :=
  expStarProduct (pderiv 1) (pderiv 0) pderiv_one_pderiv_zero

/-- The standard-ordered star product is a genuine deformation: its bracket is `{y, x} = 1`. -/
theorem weylStar_bracket : weylStar.bracket (X 1) (X 0) = 1 := by
  simp [weylStar, expStarProduct, expCoeff_apply]

/-- The translation `T f(x, y) = f(x + ħ, y)`, `T = exp(ħ ∂/∂x)`, a gauge equivalence of the
standard-ordered star product on `ℚ[x, y]` with itself: `T(f ⋆ g) = T f ⋆ T g`, `T₀ = id`,
`T₁ = ∂/∂x`. -/
def translationGauge : StarProduct.GaugeEquivalence weylStar weylStar :=
  expGauge (pderiv 1) (pderiv 0) (pderiv 0) pderiv_one_pderiv_zero
    (fun f => (pderiv_one_pderiv_zero f).symm) fun _ => rfl

/-- The translation gauge is not the identity: `T₁ x = 1`. -/
theorem translationGauge_coeff_one_X : translationGauge.coeff 1 (X 0) = 1 := by
  simp [translationGauge, expGauge, expGaugeCoeff_apply]

end QT.Witnesses.Skein.Stated.PoissonLie

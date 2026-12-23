import Canon.RingTheory.FormalGroup.FunctionalEquation.Honda
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

noncomputable section

open Finset MvPowerSeries SkewPowerSeries

namespace MvFormalGroup.HondaSanity

/-- `ℤ ⊂ ℚ` with `π = p`, `σ = id`, `q = pʳ` (`r ≥ 1`), `w = 1` is a Honda setting
(`a^{pʳ} ≡ a mod p`). -/
theorem exists_int_rat (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
    ∃ S : HondaSetting ℤ ℚ, S.π = p ∧ S.σ = RingHom.id ℚ ∧ S.q = p ^ r := by
  have := Fact.mk hp
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid ℤ (nonZeroDivisors ℤ)) ℚ := by
    have e : Algebra.algebraMapSubmonoid ℤ (nonZeroDivisors ℤ) = nonZeroDivisors ℤ := by
      ext x
      simp [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    rw [e]
    exact Rat.isFractionRing
  refine ⟨{ isLocalization := hloc
            injective := (algebraMap ℤ ℚ).injective_int
            π := p
            p := p
            p_prime := hp
            charP := charP_of_injective_ringHom
              (f := (Int.quotientSpanNatEquivZMod p).symm.toRingHom)
              (Int.quotientSpanNatEquivZMod p).symm.injective p
            σ := RingHom.id ℚ
            q := p ^ r
            exists_q_eq := ⟨r, hr, rfl⟩
            frobenius := fun a ↦ ⟨a - a ^ p ^ r, ?_, by simp⟩
            w := 1
            σ_π := by simp }, rfl, rfl, rfl⟩
  rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

/-- Inhabitant: the Honda setting `ℤ ⊂ ℚ` with `π = p = q = 2`, `σ = id`, `w = 1`
(`a² ≡ a mod 2`). -/
def intRat : HondaSetting ℤ ℚ where
  isLocalization := by
    have e : Algebra.algebraMapSubmonoid ℤ (nonZeroDivisors ℤ) = nonZeroDivisors ℤ := by
      ext x
      simp [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    rw [e]
    exact Rat.isFractionRing
  injective := (algebraMap ℤ ℚ).injective_int
  π := 2
  p := 2
  p_prime := Nat.prime_two
  charP := charP_of_injective_ringHom
    (f := (Int.quotientSpanNatEquivZMod 2).symm.toRingHom)
    (Int.quotientSpanNatEquivZMod 2).symm.injective 2
  σ := RingHom.id ℚ
  q := 2
  exists_q_eq := ⟨1, one_pos, rfl⟩
  frobenius a := ⟨a - a ^ 2, by
    rw [Ideal.mem_span_singleton, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self], by simp⟩
  w := 1
  σ_π := by simp

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- `q` is a genuine power of `p`: `q > 1`. -/
theorem one_lt_q (S : HondaSetting A K) : 1 < S.q := by
  obtain ⟨r, hr, h⟩ := S.exists_q_eq
  rw [h]
  exact Nat.one_lt_pow hr.ne' S.p_prime.one_lt

/-- Hazewinkel's remark after (20.3.1): `π` is not a zero divisor of `A` (`p ∈ πA`, and `p` is a
unit of `K = A ⊗ ℚ` into which `A` injects). -/
theorem eq_zero_of_π_mul (S : HondaSetting A K) {x : A} (h : S.π * x = 0) : x = 0 := by
  have := S.charP
  have := S.isLocalization
  have hp : (S.p : A) ∈ Ideal.span {S.π} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hp
  have h1 : algebraMap A K (S.p : A) * algebraMap A K x = 0 := by
    rw [← map_mul, ← hc, mul_assoc, h, mul_zero, map_zero]
  have hu : IsUnit (algebraMap A K (S.p : A)) :=
    IsLocalization.map_units K (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ))
      ⟨(S.p : A), (S.p : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast S.p_prime.ne_zero),
        by simp⟩
  exact S.injective (by rw [hu.mul_right_eq_zero.1 h1, map_zero])

/-- Non-instance: `π = 1` is excluded (`A/πA = 0` has characteristic `1`, not a prime). -/
theorem not_exists_π_eq_one : ¬ ∃ S : HondaSetting ℤ ℚ, S.π = 1 := by
  rintro ⟨S, hS⟩
  have h := S.charP
  rw [hS, Ideal.span_singleton_one] at h
  have := h
  have : Subsingleton (ℤ ⧸ (⊤ : Ideal ℤ)) := Ideal.Quotient.subsingleton_iff.2 rfl
  have h1 : S.p ∣ 1 :=
    (CharP.cast_eq_zero_iff (ℤ ⧸ (⊤ : Ideal ℤ)) S.p 1).1 (Subsingleton.elim _ _)
  exact S.p_prime.one_lt.ne' (Nat.dvd_one.1 h1)

section Skew

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- The product of `R_σ[[T]]` is `Σ aᵢ σⁱ(bⱼ) Tⁱ⁺ʲ`. -/
theorem coeff_mul (f g : SkewPowerSeries σ) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ antidiagonal n, f.coeff p.1 * (σ ^ p.1) (g.coeff p.2) := by
  change PowerSeries.coeff n
    ((equivImage σ f : PowerSeries (Module.End ℤ R)) *
      (equivImage σ g : PowerSeries (Module.End ℤ R))) 1 = _
  simp [equivImage, op, PowerSeries.coeff_mul, LinearMap.sum_apply, -RingHom.coe_pow]

/-- Coefficients are additive. -/
theorem coeff_add (f g : SkewPowerSeries σ) (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := by
  change PowerSeries.coeff n ((equivImage σ f : PowerSeries (Module.End ℤ R)) +
    (equivImage σ g : PowerSeries (Module.End ℤ R))) 1 = _
  simp [equivImage, op]

/-- The coefficients of `0`. -/
theorem coeff_zero' (n : ℕ) : (0 : SkewPowerSeries σ).coeff n = 0 := by
  change PowerSeries.coeff n (0 : PowerSeries (Module.End ℤ R)) 1 = 0
  simp

/-- The coefficients of `1`. -/
theorem coeff_one' (n : ℕ) : (1 : SkewPowerSeries σ).coeff n = if n = 0 then 1 else 0 := by
  change PowerSeries.coeff n (1 : PowerSeries (Module.End ℤ R)) 1 = _
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

/-- Coefficients of a finite sum. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewPowerSeries σ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (AddMonoidHom.mk' (fun x : SkewPowerSeries σ ↦ x.coeff n) fun f g ↦ coeff_add f g n) f s

/-- `ℤ_id[T] ⊂ ℚ_id[T]` contains `T` but not `T/2`: every coefficient, not only the constant one,
must be integral. -/
theorem T_mem_subring_not_half :
    (T : SkewPowerSeries (RingHom.id ℚ)) ∈ subring (Int.castRingHom ℚ).range (fun _ hx ↦ hx) ∧
    (⟨fun n ↦ if n = 1 then 1 / 2 else 0⟩ : SkewPowerSeries (RingHom.id ℚ)) ∉
      subring (Int.castRingHom ℚ).range (fun _ hx ↦ hx) := by
  constructor
  · change ∀ n, (if n = 1 then (1 : ℚ) else 0) ∈ (Int.castRingHom ℚ).range
    intro n
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · intro h
    have h' : ∀ n, (if n = 1 then (1 / 2 : ℚ) else 0) ∈ (Int.castRingHom ℚ).range := h
    obtain ⟨k, hk⟩ := RingHom.mem_range.1 (h' 1)
    simp only [eq_intCast, if_true] at hk
    have h2 : (2 : ℚ) * k = 1 := by rw [hk]; norm_num
    have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- A constant `C a` lies in `S_σ[T]` exactly when `a ∈ S`. -/
theorem C_mem_subring_iff (S : Subring R) (hS : ∀ x ∈ S, σ x ∈ S) (a : R) :
    (SkewPowerSeries.C a : SkewPowerSeries σ) ∈ subring S hS ↔ a ∈ S := by
  constructor
  · intro h
    have h' : ∀ n, (if n = 0 then a else 0) ∈ S := h
    simpa using h' 0
  · intro ha
    change ∀ n, (if n = 0 then a else 0) ∈ S
    intro n
    split_ifs
    · exact ha
    · exact zero_mem _

/-- The coefficient matrix of `Σ cᵢ Tⁱ` stands on the left of `Tⁱ`: over `ℂ` with `σ` complex
conjugation, the entry with `c₁ = (i)` is `C i * T` (and not `T * C i = C (-i) * T`). -/
theorem ofCoeffMatrix_eq_C_mul_T :
    ofCoeffMatrix (σ := starRingEnd ℂ) (fun i ↦ if i = 1 then !![Complex.I] else 0) 0 0 =
      SkewPowerSeries.C Complex.I * T := by
  have k : ∀ p : ℕ × ℕ, (SkewPowerSeries.C Complex.I : SkewPowerSeries (starRingEnd ℂ)).coeff p.1 *
      (starRingEnd ℂ ^ p.1) ((T : SkewPowerSeries (starRingEnd ℂ)).coeff p.2) =
        if (0, 1) = p then Complex.I else 0 := by
    rintro ⟨_ | i, _ | _ | j⟩ <;> simp [T, SkewPowerSeries.C, -RingHom.coe_pow]
  ext n
  rw [coeff_mul]
  simp only [k, Finset.sum_ite_eq, mem_antidiagonal]
  rcases n with _ | _ | n <;> simp [ofCoeffMatrix]

/-- `I T⁰` is the unit matrix of `R_σ[T]^{m×m}`. -/
theorem ofCoeffMatrix_one {m : ℕ} :
    ofCoeffMatrix (σ := σ) (fun i ↦ if i = 0 then (1 : Matrix (Fin m) (Fin m) R) else 0) = 1 := by
  ext a b n
  simp only [ofCoeffMatrix, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hn : n = 0 <;> simp [hn, coeff_one']
  · by_cases hn : n = 0 <;> simp [hab, hn, coeff_zero']

/-- For `σ = id` the matrix rings over `R_σ[T]` are those over `R[[T]]`. -/
theorem matrix_mul_of_id {l m k : ℕ}
    (η : Matrix (Fin l) (Fin m) (SkewPowerSeries (RingHom.id R)))
    (θ : Matrix (Fin m) (Fin k) (SkewPowerSeries (RingHom.id R))) :
    (η * θ).map (fun f ↦ PowerSeries.mk f.coeff) =
      η.map (fun f ↦ PowerSeries.mk f.coeff) * θ.map (fun f ↦ PowerSeries.mk f.coeff) := by
  have hid : ∀ (j : ℕ) (x : R), ((RingHom.id R) ^ j) x = x := fun j x ↦ by
    rw [← RingHom.one_def, one_pow]; rfl
  ext a b n
  simp only [Matrix.map_apply, Matrix.mul_apply, PowerSeries.coeff_mk, coeff_sum, map_sum,
    PowerSeries.coeff_mul, coeff_mul, hid]

end Skew

/-- `η * f` twists the coefficients of `f` by `σⁱ` and leaves `Cᵢ` untwisted: over `ℂ` with
conjugation and `q = 2`, `(i T) * (i X) = i · conj(i) X² = X²`. -/
theorem starProd_I_T : MvPowerSeries.coeff (Finsupp.single 0 2)
    (starProd 2 (ofCoeffMatrix (σ := starRingEnd ℂ) fun i ↦ if i = 1 then !![Complex.I] else 0)
      (fun _ ↦ Complex.I • X 0 : Fin 1 → MvPowerSeries (Fin 1) ℂ) 0) = 1 := by
  have h42 : ¬ (4 ∣ 2) := by decide
  change ∑ i ∈ range ((Finsupp.single (0 : Fin 1) 2).degree + 1), _ = _
  rw [Finsupp.degree_single]
  simp [Finset.sum_range_succ, ofCoeffMatrix, Fin.forall_fin_one, Finsupp.mapRange_single,
    MvPowerSeries.coeff_X, h42]

/-- `η * f` evaluates at `X^{qⁱ}`, not `X^{qi}`: `T² * X = X^{q²}`, i.e. `X⁹` and not `X⁶` for
`q = 3`. -/
theorem starProd_T_sq :
    MvPowerSeries.coeff (Finsupp.single 0 9) (starProd 3 (ofCoeffMatrix (σ := RingHom.id ℚ)
      fun i ↦ if i = 2 then (1 : Matrix (Fin 1) (Fin 1) ℚ) else 0) X 0) = 1 ∧
    MvPowerSeries.coeff (Finsupp.single 0 6) (starProd 3 (ofCoeffMatrix (σ := RingHom.id ℚ)
      fun i ↦ if i = 2 then (1 : Matrix (Fin 1) (Fin 1) ℚ) else 0) X 0) = 0 := by
  have h96 : ¬ (9 ∣ 6) := by decide
  constructor
  · change ∑ i ∈ range ((Finsupp.single (0 : Fin 1) 9).degree + 1), _ = _
    rw [Finset.sum_eq_single 2]
    · simp [ofCoeffMatrix, Fin.forall_fin_one, Finsupp.mapRange_single, MvPowerSeries.coeff_X]
    · intro i _ hi
      simp [ofCoeffMatrix, hi]
    · intro h
      simp [Finsupp.degree_single] at h
  · change ∑ i ∈ range ((Finsupp.single (0 : Fin 1) 6).degree + 1), _ = _
    rw [Finset.sum_eq_single 2]
    · simp [Fin.forall_fin_one, h96]
    · intro i _ hi
      simp [ofCoeffMatrix, hi]
    · intro h
      simp [Finsupp.degree_single] at h

/-- `I * f = f`: the unit matrix acts trivially. -/
theorem starProd_one {K : Type*} [CommRing K] {σ : K →+* K} {m n : ℕ} (q : ℕ)
    (f : Fin m → MvPowerSeries (Fin n) K) :
    starProd q (ofCoeffMatrix (σ := σ) fun i ↦
      if i = 0 then (1 : Matrix (Fin m) (Fin m) K) else 0) f = f := by
  funext a
  ext e
  change ∑ i ∈ range (e.degree + 1), _ = _
  rw [Finset.sum_eq_single 0]
  · have he : ∀ h, e.mapRange (fun x ↦ x / q ^ 0) h = e := fun h ↦ by ext j; simp
    rw [he]
    simp [ofCoeffMatrix, Matrix.one_apply]
  · intro i _ hi
    simp [ofCoeffMatrix, hi]
  · intro h
    simp at h

/-- The constant `u = π I_m`. -/
def constU {K : Type*} [CommRing K] (σ : K →+* K) (m : ℕ) (π : K) :
    Matrix (Fin m) (Fin m) (SkewPowerSeries σ) :=
  ofCoeffMatrix fun n ↦ if n = 0 then π • (1 : Matrix (Fin m) (Fin m) K) else 0

/-- Agreement with the one-dimensional construction: at `m = 1`, `hondaCoeff u` is
`FormalGroup.hondaCoeff (u 0 0)`. -/
theorem hondaCoeff_fin_one {K : Type*} [Field K] {σ : K →+* K}
    (u : Matrix (Fin 1) (Fin 1) (SkewPowerSeries σ)) (n : ℕ) :
    hondaCoeff u n 0 0 = FormalGroup.hondaCoeff (u 0 0) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [hondaCoeff, FormalGroup.hondaCoeff]
    · rw [hondaCoeff, FormalGroup.hondaCoeff]
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.sum_apply, Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one,
        Matrix.adjugate_fin_one, Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv',
        Matrix.map_apply, neg_mul]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih (n - i) (by omega)]

/-- `u · Σ Bₙ Tⁿ = u₀` coefficientwise: `Σ_{i ≤ n} cᵢ σⁱ(Bₙ₋ᵢ) = c₀` for `n = 0` and `0` otherwise,
when `c₀` is invertible. -/
theorem sum_mul_hondaCoeff {K : Type*} [CommRing K] {σ : K →+* K} {m : ℕ}
    (u : Matrix (Fin m) (Fin m) (SkewPowerSeries σ)) (h : IsUnit (u.map fun x ↦ x.coeff 0).det)
    (n : ℕ) :
    ∑ i ∈ range (n + 1), (u.map fun x ↦ x.coeff i) * (hondaCoeff u (n - i)).map ⇑(σ ^ i) =
      if n = 0 then u.map fun x ↦ x.coeff 0 else 0 := by
  rcases n with _ | n
  · simp [hondaCoeff, Matrix.map_one]
  · have hb : hondaCoeff u (n + 1) = -(u.map fun x ↦ x.coeff 0)⁻¹ * ∑ i ∈ range (n + 1),
        (u.map fun x ↦ x.coeff (i + 1)) * (hondaCoeff u (n - i)).map ⇑(σ ^ (i + 1)) := by
      rw [hondaCoeff]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, RingHom.coe_one, Matrix.map_id,
      Nat.add_one_ne_zero, ↓reduceIte]
    rw [hb, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h,
      Matrix.one_mul, add_neg_cancel]

/-- `v₁ = (i)`, `vₖ = 0` for `k ≥ 2`, over `ℂ`. -/
def vI : ℕ+ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ if (k : ℕ) = 1 then !![Complex.I] else 0

/-- `η_v = 2 − i T` over `ℂ` with `σ` complex conjugation. -/
def uI : Matrix (Fin 1) (Fin 1) (SkewPowerSeries (starRingEnd ℂ)) := hondaEta 2 vI

/-- For `η_v = 2 − i T` over `ℂ` with conjugation, `η_v⁻¹ 2 = 1 + (i/2) T + (1/4) T² + ⋯`:
`B₂ = 2⁻¹ i σ(i/2) = 1/4` (without the twist it would be `-1/4`, with `+ i T` then `B₁ = -i/2`). -/
theorem hondaCoeff_uI : hondaCoeff uI 1 0 0 = Complex.I / 2 ∧ hondaCoeff uI 2 0 0 = 1 / 4 := by
  have c0 : (uI 0 0).coeff 0 = 2 := by simp [uI, hondaEta, ofCoeffMatrix]
  have c1 : (uI 0 0).coeff 1 = -Complex.I := by simp [uI, hondaEta, ofCoeffMatrix, vI]
  have c2 : (uI 0 0).coeff 2 = 0 := by simp [uI, hondaEta, ofCoeffMatrix, vI]
  have b0 : FormalGroup.hondaCoeff (uI 0 0) 0 = 1 := by rw [FormalGroup.hondaCoeff]
  have b1 : FormalGroup.hondaCoeff (uI 0 0) 1 = Complex.I / 2 := by
    rw [FormalGroup.hondaCoeff]
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, pow_one, c0, c1, b0, map_one]
    ring
  have b2 : FormalGroup.hondaCoeff (uI 0 0) 2 = 1 / 4 := by
    rw [FormalGroup.hondaCoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, Nat.sub_self, c0, c1, c2, b0, b1, pow_one, map_one, zero_mul, add_zero,
      map_div₀, Complex.conj_I, map_ofNat]
    linear_combination (-1 / 4 : ℂ) * Complex.I_mul_I
  rw [hondaCoeff_fin_one, hondaCoeff_fin_one]
  exact ⟨b1, b2⟩

/-- Degenerate case: for constant `u = π I_m`, `u⁻¹π = I` and the logarithm is `f(X) = X`. -/
theorem hondaLog_constU {K : Type*} [CommRing K] {σ : K →+* K} {m : ℕ} (π : K) (q : ℕ) :
    hondaLog (constU σ m π) q = X := by
  have hc (k : ℕ) : ((constU σ m π).map fun x ↦ x.coeff (k + 1)) = 0 := by
    ext a b
    simp [constU, ofCoeffMatrix]
  have hb : hondaCoeff (constU σ m π) = fun n ↦ if n = 0 then 1 else 0 := by
    funext n
    rcases n with _ | n
    · simp [hondaCoeff]
    · rw [hondaCoeff]
      simp [hc]
  rw [hondaLog, hb]
  exact starProd_one q X

/-- `v₁ = 1`, `vₖ = 0` for `k ≥ 2`, over `ℚ` (so `η_v = 2 − T`). -/
def vOne : ℕ+ → Matrix (Fin 1) (Fin 1) ℚ := fun k ↦ if (k : ℕ) = 1 then 1 else 0

/-- For `η_v = 2 − T`, `σ = id`, `q = 2`, the logarithm `(η_v⁻¹2) * i(X)` solves
`f(X) = X + 2⁻¹ f(X²)`, so `[X²] f = 1/2`. -/
theorem coeff_hondaLog_hondaEta :
    MvPowerSeries.coeff (Finsupp.single 0 2)
      (hondaLog (hondaEta (σ := RingHom.id ℚ) 2 vOne) 2 0) = 1 / 2 := by
  have h42 : ¬ (4 ∣ 2) := by decide
  have b1 : hondaCoeff (hondaEta (σ := RingHom.id ℚ) 2 vOne) 1 0 0 = 1 / 2 := by
    rw [hondaCoeff_fin_one, FormalGroup.hondaCoeff]
    norm_num [hondaEta, ofCoeffMatrix, vOne, FormalGroup.hondaCoeff]
  change ∑ i ∈ range ((Finsupp.single (0 : Fin 1) 2).degree + 1), _ = _
  rw [Finsupp.degree_single]
  simp [Finset.sum_range_succ, ofCoeffMatrix, Fin.forall_fin_one, Finsupp.mapRange_single,
    MvPowerSeries.coeff_X, b1, h42]

/-- For constant `u = π I_m` (`f = X`) the additive law `G_a^m` is the Honda law, over any
`A → K`. -/
theorem isHonda_additive {σ : K →+* K} {m : ℕ} (π : K) (q : ℕ) :
    IsHonda (constU σ m π) q (additive A m) := by
  intro i
  have h1 : HasSubst (fun j ↦ map (algebraMap A K) ((additive A m).toFun j)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by simp [additive]
  have h2 : HasSubst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) K)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by simp
  have h3 : HasSubst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) K)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by simp
  rw [hondaLog_constU, subst_X h1, subst_X h2, subst_X h3]
  simp [additive]

def heisenbergSeries : Fin 3 → MvPowerSeries (Fin 2 × Fin 3) ℤ := fun i ↦
  ((![MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0), MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1),
    MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) + MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1)] :
      Fin 3 → MvPolynomial (Fin 2 × Fin 3) ℤ) i : MvPowerSeries (Fin 2 × Fin 3) ℤ)

/-- The Heisenberg law evaluates as the Heisenberg group product. -/
theorem subst₂_heisenbergSeries {τ : Type} (a b : Fin 3 → MvPowerSeries τ ℤ) :
    subst₂ heisenbergSeries a b = ![a 0 + b 0, a 1 + b 1, a 2 + b 2 + a 0 * b 1] := by
  funext i
  simp only [subst₂, heisenbergSeries, subst_coe]
  fin_cases i <;> simp

/-- The Heisenberg law, a 3-dimensional formal group law over `ℤ`. -/
def heisenberg : MvFormalGroup ℤ 3 where
  toFun := heisenbergSeries
  truncTotal_two i := by
    have hXX : truncTotal 2 (X (0, 0) * X (1, 1) : MvPowerSeries (Fin 2 × Fin 3) ℤ) = 0 := by
      ext d
      rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
      split_ifs with h
      · rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
        rintro rfl
        simp [Finsupp.degree_single] at h
      · rfl
    fin_cases i
    · simp [heisenbergSeries]
    · simp [heisenbergSeries]
    · simp [heisenbergSeries, map_add, hXX]
  assoc := by
    simp only [subst₂_heisenbergSeries]
    funext i
    fin_cases i <;> simp <;> ring

/-- Non-instance: for constant `u` (`f = X`) the non-additive Heisenberg law over `ℤ ⊂ ℚ` is not
the Honda law (`f(F(X, Y)) ≠ f(X) + f(Y)` in the `X₀Y₁` coefficient of the third component). -/
theorem not_isHonda_heisenberg :
    ¬ IsHonda (A := ℤ) (constU (RingHom.id ℚ) 3 2) 2 heisenberg := by
  intro h
  have h1 : HasSubst (fun j ↦ map (algebraMap ℤ ℚ) (heisenberg.toFun j)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      fin_cases j <;> simp [heisenberg, heisenbergSeries]
  have h2 : HasSubst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin 3) ℚ)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by simp
  have h3 : HasSubst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin 3) ℚ)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by simp
  have e := h 2
  rw [hondaLog_constU, subst_X h1, subst_X h2, subst_X h3] at e
  have e' := congrArg (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
    Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1)) e
  have hne1 (s : Fin 2 × Fin 3) : Finsupp.single ((0 : Fin 2), (0 : Fin 3)) 1 +
      Finsupp.single ((1 : Fin 2), (1 : Fin 3)) 1 ≠ Finsupp.single s 1 := fun hs ↦ by
    simpa [Finsupp.degree_single] using congrArg Finsupp.degree hs
  simp [heisenberg, heisenbergSeries, X_def, monomial_mul_monomial, coeff_monomial, hne1] at e'

end MvFormalGroup.HondaSanity

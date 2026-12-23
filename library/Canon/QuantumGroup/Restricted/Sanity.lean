import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.RestrictedWeylKBinomial
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the restricted quantum group at a parameter value

The ring `ℤ[X, X⁻¹]` acts on the restricted quantum group at `ζ` through `X ↦ ζ`.  In it
`E_i^(0) = 1`, the `K_μ` multiply like the lattice, `K_μ E_i^(n) = ζ ^ (n ⟨μ, α_i⟩) E_i^(n) K_μ`,
the powers of `E_i = E_i^(1)` are `E_i ^ n = [n]! E_i^(n)` with the quantum factorial at
`ζ_i = ζ ^ d_i`, so that `E_i^(n)` is the divided power of `E_i` wherever `[n]!` is invertible
and `E_i ^ n = 0` wherever `[n]! = 0`; the commutator of `E_i` and `F_i` is the binomial element
`[K_i; 0 choose 1]`, and `(ζ_i - ζ_i⁻¹) [K_i; c choose 1] = ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹`;
the binomial elements obey
`[t + 1] [K_i; c choose t + 1] = [K_i; c choose t] [K_i; c - t choose 1]`.

In the Hopf structure that the restricted quantum group over an algebra over `ℚ` inherits from
the integral form, `Δ K_μ = K_μ ⊗ K_μ`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`; the counit sends `K_μ` to `1` and the divided powers `E_i^(n)`,
`F_i^(n)` with `n > 0` to `0`; the antipode sends `K_μ` to `K_(-μ)`, `E_i` to `-E_i K_i⁻¹` and
`F_i` to `-K_i F_i`.

Over a field, at a parameter `ζ` with `ζ_i ≠ ζ_i⁻¹`, the quantum group `U_ζ` given by
generators and relations, the form of De Concini and Kac, maps to the restricted quantum group by
`E_i ↦ E_i^(1)`, `F_i ↦ F_i^(1)`, `K_μ ↦ K_μ`; for quantum `sl₂` at the fourth root of unity `i`
this map is not injective: it sends `E ^ 2`, which is not zero, to `0`.

For quantum `sl₂` the Weyl module of highest weight `n` at `ζ` is the base change of the
integral form of the Weyl module; on it `E^(r)`, `F^(r)` act by matrices of Gaussian binomials
at `ζ`, `K_i` by the diagonal matrix with entries `ζ ^ (n - 2 j)`, `[K_i; c choose 1]` by the
quantum integers `[n - 2 j + c]` and `[K_i; c choose t]` by the Gaussian binomials
`[n - 2 j + c choose t]` with integer upper argument; on the trivial module `[K_i; 1 choose 2]`
acts by `0`, `[K_i; 2 choose 2]` and `[K_i; -1 choose 2]` by `1` and `[K_i; 3 choose 2]` by `[3]`.
Hence every `E^(r)` is nonzero.  At the fourth root of unity
`i` in the complex numbers, `E ^ 2 = 0` and `F ^ 2 = 0` while `E^(2) ≠ 0`, and `K_i ^ 2 ≠ 1`; at
the parameter `2` in the rational numbers no power of `E` vanishes.
-/

namespace QuantumGroup.RestrictedSanity

open TensorProduct RestrictedUq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The canonical ring homomorphism from Lusztig's integral form over `ℤ[X, X⁻¹]` to the
restricted quantum group at `ζ`, `x ↦ 1 ⊗ x`. -/
noncomputable def ofForm :
    Uq.lusztigForm ℤ ℚ R →+*
      RestrictedUq R B ζ :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.includeRight :
    Uq.lusztigForm ℤ ℚ R →ₐ[
      laurentSubalgebra ℤ ℚ] B ⊗[laurentSubalgebra ℤ ℚ]
        Uq.lusztigForm ℤ ℚ
          R).toRingHom

/-- The ring homomorphism `ℤ[X, X⁻¹] → B` with `X ↦ ζ` along which the integral form is
specialised. -/
noncomputable def spec : laurentSubalgebra ℤ ℚ →+* B :=
  (adjoinUnitEval (genericParameter ℚ) transcendental_int_ratFunc_X ζ).toRingHom

/-- The generic parameter `X` as a unit of `ℤ[X, X⁻¹]`. -/
noncomputable def qA : (laurentSubalgebra ℤ ℚ)ˣ :=
  unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
    genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra

/-- The specialisation sends `X` to `ζ`. -/
theorem map_qA : Units.map (spec B ζ : laurentSubalgebra ℤ ℚ →* B) qA = ζ :=
  map_adjoinUnitEval_unitOfMem (genericParameter ℚ) transcendental_int_ratFunc_X ζ _ _

/-- Scalars of `ℤ[X, X⁻¹]` act on the restricted quantum group through `X ↦ ζ`. -/
theorem ofForm_smul (a : laurentSubalgebra ℤ ℚ)
    (x : Uq.lusztigForm ℤ ℚ R) :
    ofForm R B ζ (a • x) = spec B ζ a • ofForm R B ζ x := by
  let _ := specializationAlgebra B ζ
  change (1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] (a • x) =
    (adjoinUnitEval (genericParameter ℚ) transcendental_int_ratFunc_X ζ a) •
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
  rfl

/-- `E_i^(0) = 1`. -/
theorem E_zero (i : I) : E R B ζ i 0 = 1 :=
  (congrArg (ofForm R B ζ) (Subtype.ext (dividedPower_zero _ _))).trans (map_one _)

/-- `F_i^(0) = 1`. -/
theorem F_zero (i : I) : F R B ζ i 0 = 1 :=
  (congrArg (ofForm R B ζ) (Subtype.ext (dividedPower_zero _ _))).trans (map_one _)

/-- `K_0 = 1`. -/
theorem K_zero : K R B ζ 0 = 1 :=
  (congrArg (ofForm R B ζ) (Subtype.ext Uq.K_zero)).trans (map_one _)

/-- `K_μ K_ν = K_(μ + ν)`. -/
theorem K_mul_K (μ ν : Λ) : K R B ζ μ * K R B ζ ν = K R B ζ (μ + ν) :=
  ((map_mul (ofForm R B ζ) _ _).symm.trans
    (congrArg (ofForm R B ζ) (Subtype.ext (Uq.K_mul_K μ ν))))

/-- The powers of `E_i = E_i^(1)` are the quantum factorial multiples of the divided powers:
`E_i ^ n = [n]! E_i^(n)`, the quantum factorial taken at `ζ_i = ζ ^ d_i`. -/
theorem E_one_pow (i : I) (n : ℕ) :
    E R B ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • E R B ζ i n := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) ^ n =
      qFactorial (qA ^ C.d i) n • ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 ^ n =
      ((qFactorial (qA ^ C.d i) n : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n
    rw [qA, coe_qFactorial_unitOfMem, dividedPower_one, qFactorial_smul_dividedPower _ _ hgen]
  have h2 := congrArg (ofForm R B ζ) h
  rw [map_pow, ofForm_smul, map_qFactorial, map_pow, map_qA] at h2
  exact h2


/-- The powers of `F_i = F_i^(1)` are the quantum factorial multiples of the divided powers:
`F_i ^ n = [n]! F_i^(n)`, the quantum factorial taken at `ζ_i = ζ ^ d_i`. -/
theorem F_one_pow (i : I) (n : ℕ) :
    F R B ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • F R B ζ i n := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) ^ n =
      qFactorial (qA ^ C.d i) n • ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 ^ n =
      ((qFactorial (qA ^ C.d i) n : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n
    rw [qA, coe_qFactorial_unitOfMem, dividedPower_one, qFactorial_smul_dividedPower _ _ hgen]
  have h2 := congrArg (ofForm R B ζ) h
  rw [map_pow, ofForm_smul, map_qFactorial, map_pow, map_qA] at h2
  exact h2

/-- At a parameter `ζ` with `[n]! = 0` at `ζ_i = ζ ^ d_i`, as happens at roots of unity, the
`n`-th power of `E_i` vanishes in the restricted quantum group. -/
theorem E_one_pow_eq_zero (i : I) (n : ℕ) (h : qFactorial (ζ ^ C.d i) n = 0) :
    E R B ζ i 1 ^ n = 0 := by
  rw [E_one_pow, h, zero_smul]

/-- At a parameter `ζ` with `[n]! = 0` at `ζ_i = ζ ^ d_i`, the `n`-th power of `F_i`
vanishes in the restricted quantum group. -/
theorem F_one_pow_eq_zero (i : I) (n : ℕ) (h : qFactorial (ζ ^ C.d i) n = 0) :
    F R B ζ i 1 ^ n = 0 := by
  rw [F_one_pow, h, zero_smul]

/-- Where the quantum factorial `[n]!` at `ζ_i` is a unit, for instance over a field in which it
does not vanish, `E_i^(n)` is the divided power `E_i ^ n / [n]!` of `E_i = E_i^(1)`. -/
theorem E_eq_dividedPower (i : I) (n : ℕ) (h : IsUnit (qFactorial (ζ ^ C.d i) n)) :
    E R B ζ i n = dividedPowerB (ζ ^ C.d i) (E R B ζ i 1) n := by
  rw [dividedPowerB, E_one_pow, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

/-- Where the quantum factorial `[n]!` at `ζ_i` is a unit, `F_i^(n)` is the divided power
`F_i ^ n / [n]!` of `F_i = F_i^(1)`. -/
theorem F_eq_dividedPower (i : I) (n : ℕ) (h : IsUnit (qFactorial (ζ ^ C.d i) n)) :
    F R B ζ i n = dividedPowerB (ζ ^ C.d i) (F R B ζ i 1) n := by
  rw [dividedPowerB, F_one_pow, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

/-- `K_μ E_i^(n) = (ζ ^ ⟨μ, α_i⟩) ^ n E_i^(n) K_μ`. -/
theorem K_mul_E (μ : Λ) (i : I) (n : ℕ) :
    K R B ζ μ * E R B ζ i n =
      ((ζ ^ R.pairing i μ : Bˣ) : B) ^ n • (E R B ζ i n * K R B ζ μ) := by
  have h : (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ =
      ((qA ^ R.pairing i μ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ n •
        (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ *
          ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
            Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) := by
    apply Subtype.ext
    change Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n =
      (((qA ^ R.pairing i μ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) ^ n •
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n *
            Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ)
    rw [qA, coe_unitOfMem_zpow]
    exact mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_E μ i) n
  have h2 := congrArg (ofForm R B ζ) h
  rw [map_mul, ofForm_smul, map_mul, map_pow, map_val_zpow, map_qA] at h2
  exact h2

/-- `K_μ F_i^(n) = (ζ ^ (-⟨μ, α_i⟩)) ^ n F_i^(n) K_μ`. -/
theorem K_mul_F (μ : Λ) (i : I) (n : ℕ) :
    K R B ζ μ * F R B ζ i n =
      ((ζ ^ (-R.pairing i μ) : Bˣ) : B) ^ n • (F R B ζ i n * K R B ζ μ) := by
  have h : (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ =
      ((qA ^ (-R.pairing i μ) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ n •
        (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ *
          ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
            Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) := by
    apply Subtype.ext
    change Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n =
      (((qA ^ (-R.pairing i μ) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) ^ n •
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n *
            Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ)
    rw [qA, coe_unitOfMem_zpow]
    exact mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_F μ i) n
  have h2 := congrArg (ofForm R B ζ) h
  rw [map_mul, ofForm_smul, map_mul, map_pow, map_val_zpow, map_qA] at h2
  exact h2

/-- The binomial element `[K_i; c choose 0]` is `1`. -/
theorem kBinomial_zero (i : I) (c : ℤ) : kBinomial R B ζ i c 0 = 1 :=
  (congrArg (ofForm R B ζ) (Subtype.ext rfl)).trans (map_one _)

/-- The commutator of `E_i` and `F_i` is the binomial element `[K_i; 0 choose 1]`, which stands
for `(K_i - K_i⁻¹) / (ζ_i - ζ_i⁻¹)`. -/
theorem E_mul_F_sub (i : I) :
    E R B ζ i 1 * F R B ζ i 1 - F R B ζ i 1 * E R B ζ i 1 = kBinomial R B ζ i 0 1 := by
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ -
      ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ =
      ⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 1,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') 0 1⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 *
          dividedPowerB (genericParameter ℚ ^ C.d i)
            (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 -
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 *
          dividedPowerB (genericParameter ℚ ^ C.d i)
            (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 =
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 1
    rw [dividedPower_one, dividedPower_one, Uq.E_mul_F_sub]
    simp [kBinom, kBracket]
  have h2 := congrArg (ofForm R B ζ) h
  rw [map_sub, map_mul, map_mul] at h2
  exact h2

/-- The binomial element `[K_i; c choose 1]` stands for
`(ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹) / (ζ_i - ζ_i⁻¹)`, with `ζ_i = ζ ^ d_i`:
`(ζ_i - ζ_i⁻¹) [K_i; c choose 1] = ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹`. -/
theorem sub_inv_smul_kBinomial_one (i : I) (c : ℤ) :
    (((ζ ^ C.d i : Bˣ) : B) - (((ζ ^ C.d i)⁻¹ : Bˣ) : B)) • kBinomial R B ζ i c 1 =
      (((ζ ^ C.d i) ^ c : Bˣ) : B) • K R B ζ (R.root i) -
        (((ζ ^ C.d i) ^ (-c) : Bˣ) : B) • K R B ζ (-R.root i) := by
  have hv : ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ ≠ 0 := by
    rw [← Units.val_inv_eq_inv_val]
    exact val_sub_val_inv_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne')
  have h : ((((qA ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) -
        (((qA ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ)) •
      (⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c 1⟩ :
        Uq.lusztigForm ℤ ℚ R)) =
      (((qA ^ C.d i) ^ c : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ -
      (((qA ^ C.d i) ^ (-c) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ := by
    apply Subtype.ext
    change ((((qA ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) -
        ((((qA ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ)) •
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1 =
      ((((qA ^ C.d i) ^ c : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) -
      ((((qA ^ C.d i) ^ (-c) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)
    have e1 : (((qA ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        (C.d i : ℤ)
      rwa [zpow_natCast, zpow_natCast] at this
    have e2 : ((((qA ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ := by
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        (-(C.d i : ℤ))
      rwa [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val] at this
    have e3 : ∀ a : ℤ, ((((qA ^ C.d i) ^ a : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ a := by
      intro a
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        ((C.d i : ℤ) * a)
      rwa [zpow_mul, zpow_natCast, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val] at this
    rw [e1, e2, e3, e3]
    have hk : kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1 =
      kBracket (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c := by
      simp [kBinom]
    rw [hk, kBracket, smul_smul, mul_inv_cancel₀ hv, one_smul]
  have h2 := congrArg (ofForm R B ζ) h
  rw [ofForm_smul, map_sub (ofForm R B ζ), ofForm_smul, ofForm_smul, map_sub (spec B ζ)] at h2
  simp only [← zpow_natCast qA, ← zpow_neg, ← zpow_mul, map_val_zpow, map_qA] at h2
  rw [← zpow_natCast ζ (C.d i), ← zpow_neg, ← zpow_mul, ← zpow_mul]
  exact h2

/-- Where `ζ_i = ζ_i⁻¹`, in particular at `ζ = 1`, the elements `K_i` and `K_i⁻¹` of the
restricted quantum group agree. -/
theorem K_root_eq_K_neg_root (i : I) (h : ((ζ ^ C.d i : Bˣ) : B) = (((ζ ^ C.d i)⁻¹ : Bˣ) : B)) :
    K R B ζ (R.root i) = K R B ζ (-R.root i) := by
  have h1 := sub_inv_smul_kBinomial_one R B ζ i 0
  rw [h, sub_self, zero_smul, zpow_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
    one_smul] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- The binomial elements obey the recursion
`[t + 1] [K_i; c choose t + 1] = [K_i; c choose t] [K_i; c - t choose 1]`, the quantum integer
taken at `ζ_i = ζ ^ d_i`: the factors of `[K_i; c choose t]` descend from `c`, and where the
quantum integers are invertible all binomial elements are determined by those with `t = 1`. -/
theorem qInt_smul_kBinomial_succ (i : I) (c : ℤ) (t : ℕ) :
    qInt (ζ ^ C.d i) ((t : ℤ) + 1) • kBinomial R B ζ i c (t + 1) =
      kBinomial R B ζ i c t * kBinomial R B ζ i (c - t) 1 := by
  have hgen : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have h : qInt (qA ^ C.d i) ((t : ℤ) + 1) •
      (⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c (t + 1),
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hgen c (t + 1)⟩ :
        Uq.lusztigForm ℤ ℚ R) =
      ⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hgen c t⟩ *
      ⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) (c - t) 1,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hgen (c - t) 1⟩ := by
    apply Subtype.ext
    change ((qInt (qA ^ C.d i) ((t : ℤ) + 1) : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        kBinom (genericParameter ℚ ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c (t + 1) =
      kBinom (genericParameter ℚ ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t *
        kBinom (genericParameter ℚ ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) (c - t) 1
    have h0 : qInt (genericParameter ℚ ^ C.d i) ((t : ℤ) + 1) ≠ 0 :=
      KBinomial.qInt_ne_zero hgen (by omega)
    rw [qA, coe_qInt_unitOfMem]
    simp only [kBinom, Nat.cast_zero, zero_add, sub_zero, qInt_one, inv_one, one_smul, one_mul,
      mul_smul_comm, smul_smul, mul_inv_cancel₀ h0]
  have h2 := congrArg (ofForm R B ζ) h
  rw [ofForm_smul, map_mul, map_qInt, map_pow, map_qA] at h2
  exact h2

/-- The commutation formula for divided powers holds at every parameter value, roots of unity
included: `E_i^(r) F_i^(s) = ∑ t, F_i^(s - t) [K_i; 2 t - r - s choose t] E_i^(r - t)`, the sum
over `0 ≤ t ≤ min r s`.  The binomial elements are the coefficients of this formula. -/
theorem E_mul_F_eq_sum (i : I) (r s : ℕ) :
    E R B ζ i r * F R B ζ i s =
      ∑ t ∈ Finset.range (min r s + 1),
        F R B ζ i (s - t) * kBinomial R B ζ i (2 * (t : ℤ) - r - s) t * E R B ζ i (r - t) :=
  RestrictedUq.E_mul_F R B ζ i r s

/-- The binomial elements move past the divided powers with a shift of their upper argument by
the weight: `[K_i; c choose t] E_i^(r) = E_i^(r) [K_i; c + 2 r choose t]` and
`[K_i; c choose t] F_i^(r) = F_i^(r) [K_i; c - 2 r choose t]`. -/
theorem kBinomial_mul_E_and_F (i : I) (c : ℤ) (t r : ℕ) :
    kBinomial R B ζ i c t * E R B ζ i r = E R B ζ i r * kBinomial R B ζ i (c + 2 * r) t ∧
      kBinomial R B ζ i c t * F R B ζ i r = F R B ζ i r * kBinomial R B ζ i (c - 2 * r) t :=
  ⟨RestrictedUq.kBinomial_mul_E R B ζ i c t r, RestrictedUq.kBinomial_mul_F R B ζ i c t r⟩

/-- The binomial elements with upper argument `c` in terms of those with upper argument `0`:
`[K_i; c choose t] = ∑ j, ζ_i^(-c (t - j)) [c choose j] K_i^j [K_i; 0 choose t - j]`, with the
Gaussian binomial coefficient `[c choose j]` at `ζ_i = ζ ^ d_i`. -/
theorem kBinomial_eq_sum_shift (i : I) (c : ℤ) (t : ℕ) :
    kBinomial R B ζ i c t =
      ∑ j ∈ Finset.range (t + 1),
        (((((ζ ^ C.d i) ^ c)⁻¹ : Bˣ) : B) ^ (t - j) * qBinomialInt (ζ ^ C.d i) c j) •
          (K R B ζ (R.root i) ^ j * kBinomial R B ζ i 0 (t - j)) :=
  RestrictedUq.kBinomial_eq_sum R B ζ i c t

end General

/-! ### The generators in the Hopf structure of the restricted quantum group -/

section Hopf

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- `K_μ` is group-like for the coproduct of the restricted quantum group:
`Δ K_μ = K_μ ⊗ K_μ`. -/
theorem hopf_comul_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.K R B ζ μ) =
      RestrictedUq.K R B ζ μ ⊗ₜ[B] RestrictedUq.K R B ζ μ :=
  RestrictedUq.comul_K R B ζ μ

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` for the coproduct of the restricted quantum group, with
`E_i = E_i^(1)` and `K_i = K_(α_i)`. -/
theorem hopf_comul_E (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i 1) =
      RestrictedUq.E R B ζ i 1 ⊗ₜ[B] RestrictedUq.K R B ζ (R.root i) +
        1 ⊗ₜ[B] RestrictedUq.E R B ζ i 1 :=
  RestrictedUq.comul_E_one R B ζ i

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` for the coproduct of the restricted quantum group, with
`F_i = F_i^(1)` and `K_i⁻¹ = K_(-α_i)`. -/
theorem hopf_comul_F (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.comul (R := B) (RestrictedUq.F R B ζ i 1) =
      RestrictedUq.F R B ζ i 1 ⊗ₜ[B] 1 +
        RestrictedUq.K R B ζ (-R.root i) ⊗ₜ[B] RestrictedUq.F R B ζ i 1 :=
  RestrictedUq.comul_F_one R B ζ i

/-- The counit of the restricted quantum group sends `K_μ` to `1`. -/
theorem hopf_counit_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.K R B ζ μ) = 1 :=
  RestrictedUq.counit_K R B ζ μ

/-- The counit of the restricted quantum group sends the divided powers `E_i^(n)` with `n > 0`
to `0`. -/
theorem hopf_counit_E (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.E R B ζ i n) = if n = 0 then 1 else 0 :=
  RestrictedUq.counit_E R B ζ i n

/-- The counit of the restricted quantum group sends the divided powers `F_i^(n)` with `n > 0`
to `0`. -/
theorem hopf_counit_F (i : I) (n : ℕ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    Coalgebra.counit (R := B) (RestrictedUq.F R B ζ i n) = if n = 0 then 1 else 0 :=
  RestrictedUq.counit_F R B ζ i n

/-- The antipode of the restricted quantum group sends `K_μ` to `K_(-μ)`. -/
theorem hopf_antipode_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
  RestrictedUq.antipode_K R B ζ μ

/-- `S E_i = -E_i K_i⁻¹` for the antipode of the restricted quantum group. -/
theorem hopf_antipode_E (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1) =
      -(RestrictedUq.E R B ζ i 1 * RestrictedUq.K R B ζ (-R.root i)) :=
  RestrictedUq.antipode_E_one R B ζ i

/-- `S F_i = -K_i F_i` for the antipode of the restricted quantum group. -/
theorem hopf_antipode_F (i : I) :
    letI := RestrictedUq.hopfAlgebra R B ζ
    HopfAlgebra.antipode B (RestrictedUq.F R B ζ i 1) =
      -(RestrictedUq.K R B ζ (R.root i) * RestrictedUq.F R B ζ i 1) :=
  RestrictedUq.antipode_F_one R B ζ i

end Hopf

/-! ### The map from the quantum group given by generators and relations -/

section OfUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (k : Type*) [Field k] (ζ : kˣ)

/-- Over a field, at a parameter `ζ` with `ζ_i ≠ ζ_i⁻¹` for all `i`, the quantum group `U_ζ`
given by generators and relations, the form of De Concini and Kac, maps to the restricted
quantum group at `ζ`: there is an algebra map sending `E_i` and `F_i` to the first divided
powers `E_i^(1)` and `F_i^(1)`, and `K_μ` to `K_μ`. -/
theorem exists_map_of_uq
    (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    ∃ φ : Uq k ζ R →ₐ[k] RestrictedUq R k ζ,
      (∀ i, φ (Uq.E k ζ R i) = E R k ζ i 1) ∧ (∀ i, φ (Uq.F k ζ R i) = F R k ζ i 1) ∧
        ∀ μ, φ (Uq.K k ζ R μ) = K R k ζ μ :=
  ⟨ofUq R k ζ hζ, ofUq_E R k ζ hζ, ofUq_F R k ζ hζ, ofUq_K R k ζ hζ⟩

end OfUq

/-! ### The Weyl modules of restricted quantum `sl₂` -/

section Weyl

/-- The root datum of quantum `sl₂`: the root lattice of the Cartan datum of type `A₁`. -/
noncomputable abbrev sl2 : LatticeDatum (CartanDatum.typeA 1) (Fin 1 →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.typeA 1)

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The Weyl module of highest weight `n` of the restricted quantum `sl₂` exists at every
parameter `ζ` of every commutative ring `B`: a representation on `B ^ (n + 1)` in which
`E^(r) e_j = [n - j + r choose r] e_(j - r)` and `F^(r) e_j = [j + r choose r] e_(j + r)` with
the Gaussian binomials at `ζ`, `K_i e_j = ζ ^ (n - 2 j) e_j`, the binomial element
`[K_i; c choose 1]` multiplies `e_j` by the quantum integer `[n - 2 j + c]` at `ζ`, and
`[K_i; c choose t]` multiplies `e_j` by the Gaussian binomial `[m choose t]` at `ζ` with the
integer upper argument `m = n - 2 j + c`: the Gaussian binomial of `m` and `t` for `m ≥ 0`, and
`(-1) ^ t [t - m - 1 choose t]` for `m < 0`. -/
theorem exists_weyl (n : ℕ) :
    ∃ ρ : RestrictedUq sl2 B ζ →ₐ[B] Matrix (Fin (n + 1)) (Fin (n + 1)) B,
      (∀ (r : ℕ) (a b : Fin (n + 1)), ρ (E sl2 B ζ 0 r) a b =
        if (a : ℕ) + r = (b : ℕ) then qBinomial ζ (n - (a : ℕ)) r else 0) ∧
      (∀ (r : ℕ) (a b : Fin (n + 1)), ρ (F sl2 B ζ 0 r) a b =
        if (a : ℕ) = (b : ℕ) + r then qBinomial ζ (a : ℕ) r else 0) ∧
      ρ (K sl2 B ζ (sl2.root 0)) =
        Matrix.diagonal (fun j : Fin (n + 1) => ((ζ ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B)) ∧
      (∀ c : ℤ, ρ (kBinomial sl2 B ζ 0 c 1) =
        Matrix.diagonal fun j : Fin (n + 1) => qInt ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)) ∧
      ∀ (c : ℤ) (t : ℕ), ρ (kBinomial sl2 B ζ 0 c t) =
        Matrix.diagonal fun j : Fin (n + 1) =>
          if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
            qBinomial ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
          else (-1) ^ t * qBinomial ζ ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t :=
  ⟨weylRep B ζ n,
    fun r a b => by rw [weylRep_E, Sl2Weyl.EDiv_apply],
    fun r a b => by rw [weylRep_F, Sl2Weyl.FDiv_apply],
    weylRep_K_root B ζ n, weylRep_kBinomial_one B ζ n, weylRep_kBinomial B ζ n⟩

/-- The restricted quantum `sl₂` has a one-dimensional representation, the Weyl module of
highest weight `0`, on which the binomial elements `[K_i; c choose 2]` take the values of the
Gaussian binomials `[c choose 2]` at `ζ`: `0` for `c = 1`, `1` for `c = 2`,
`[3] = ζ ^ 2 + 1 + ζ ^ (-2)` for `c = 3`, and `1` for `c = -1`.  So the factors of
`[K_i; c choose t]` descend from `c`: with factors ascending from `c` the first value would be
`1` and the last `0`. -/
theorem exists_trivial_kBinomial_two :
    ∃ ρ : RestrictedUq sl2 B ζ →ₐ[B] Matrix (Fin 1) (Fin 1) B,
      ρ (kBinomial sl2 B ζ 0 1 2) 0 0 = 0 ∧ ρ (kBinomial sl2 B ζ 0 2 2) 0 0 = 1 ∧
      ρ (kBinomial sl2 B ζ 0 3 2) 0 0 =
        ((ζ ^ 2 : Bˣ) : B) + 1 + ((ζ ^ (-2 : ℤ) : Bˣ) : B) ∧
      ρ (kBinomial sl2 B ζ 0 (-1) 2) 0 0 = 1 := by
  refine ⟨weylRep B ζ 0, ?_, ?_, ?_, ?_⟩
  · rw [weylRep_kBinomial]
    simp [qBinomial_eq_zero_of_lt]
  · rw [weylRep_kBinomial]
    simp [qBinomial_self]
  · rw [weylRep_kBinomial]
    have h3 : qBinomial ζ 3 2 = ((ζ ^ 2 : Bˣ) : B) + 1 + ((ζ ^ (-2 : ℤ) : Bˣ) : B) := by
      have h := qBinomial_symm ζ (show 1 ≤ 3 by norm_num)
      rw [show 3 - 1 = 2 from rfl] at h
      rw [h, qBinomial_one_right, qInt_natCast]
      simp [Finset.sum_range_succ]
    simpa using h3
  · rw [weylRep_kBinomial]
    simp [qBinomial_self]

/-- Over a nontrivial ring, every divided power `E^(r)` is nonzero in the restricted quantum
`sl₂`, whatever the parameter: it sends the lowest weight vector of the Weyl module of highest
weight `r` to the highest weight vector. -/
theorem E_ne_zero [Nontrivial B] (r : ℕ) : E sl2 B ζ 0 r ≠ 0 :=
  RestrictedUq.E_ne_zero B ζ r

/-- Over a nontrivial ring, every divided power `F^(r)` is nonzero in the restricted quantum
`sl₂`, whatever the parameter. -/
theorem F_ne_zero [Nontrivial B] (r : ℕ) : F sl2 B ζ 0 r ≠ 0 :=
  RestrictedUq.F_ne_zero B ζ r

/-- The restricted quantum `sl₂` over a nontrivial ring is not the zero ring. -/
theorem nontrivial [Nontrivial B] : Nontrivial (RestrictedUq sl2 B ζ) :=
  ⟨⟨E sl2 B ζ 0 0, 0, E_ne_zero B ζ 0⟩⟩

end Weyl

/-! ### Restricted quantum `sl₂` at the fourth root of unity `i` and at `2` -/

/-- The imaginary unit, a primitive fourth root of unity, as a unit of the complex numbers. -/
noncomputable abbrev zetaFour : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- At the fourth root of unity `i` the quantum integer `[2] = i + i⁻¹` vanishes. -/
theorem qFactorial_two_zetaFour : qFactorial zetaFour 2 = 0 := by
  rw [qFactorial_two, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, add_neg_cancel]

/-- In the restricted quantum `sl₂` at the fourth root of unity `i`, the square of `E` is
zero. -/
theorem E_sq_zetaFour : E sl2 ℂ zetaFour 0 1 ^ 2 = 0 :=
  E_one_pow_eq_zero sl2 ℂ zetaFour 0 2 (by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [hd, pow_one]
    exact qFactorial_two_zetaFour)

/-- In the restricted quantum `sl₂` at the fourth root of unity `i`, the square of `F` is
zero. -/
theorem F_sq_zetaFour : F sl2 ℂ zetaFour 0 1 ^ 2 = 0 :=
  F_one_pow_eq_zero sl2 ℂ zetaFour 0 2 (by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [hd, pow_one]
    exact qFactorial_two_zetaFour)

/-- In the restricted quantum `sl₂` at the fourth root of unity `i`, the second divided power
`E^(2)` is not a multiple of `E ^ 2`, which is zero: the divided powers are new elements. -/
theorem E_two_ne_smul_E_sq_zetaFour (c : ℂ) :
    E sl2 ℂ zetaFour 0 2 ≠ c • E sl2 ℂ zetaFour 0 1 ^ 2 := by
  rw [E_sq_zetaFour, smul_zero]
  exact E_ne_zero ℂ zetaFour 2

/-- In the restricted quantum `sl₂` at the fourth root of unity `i`, the element `K_i ^ 2` is
not `1`: on the Weyl module of highest weight `1` it is `-1`. -/
theorem K_sq_ne_one_zetaFour : K sl2 ℂ zetaFour (sl2.root 0) ^ 2 ≠ 1 := by
  intro h
  have h1 := congrArg (fun M => M 0 0) (congrArg (weylRep ℂ zetaFour 1) h)
  simp only [map_pow, map_one, weylRep_K_root, Sl2Weyl.K, Matrix.diagonal_pow,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h1
  norm_num at h1

/-- The number `2` as a unit of the rational numbers: a parameter that is not a root of
unity. -/
noncomputable abbrev two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- In the restricted quantum `sl₂` at the parameter `2` over the rational numbers, no power of
`E` vanishes, unlike at a root of unity. -/
theorem E_pow_ne_zero_two (n : ℕ) : E sl2 ℚ two 0 1 ^ n ≠ 0 := by
  intro h
  have hq : qFactorial two n ≠ 0 := by
    refine qFactorial_ne_zero two (fun m hm => ?_) n
    have h2 : ((2 : ℚ)) ^ m = 1 := by
      have := congrArg Units.val hm
      rwa [Units.val_zpow_eq_zpow_val] at this
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2
  have h1 := congrArg (fun M => M 0 (Fin.last n)) (congrArg (weylRep ℚ two n) h)
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  simp only [E_one_pow, hd, pow_one, map_smul, weylRep_E, map_zero, Matrix.zero_apply,
    Matrix.smul_apply, Sl2Weyl.EDiv_self_apply, smul_eq_mul, mul_one] at h1
  exact hq h1

/-- The fourth root of unity `i` squares to `-1`. -/
theorem zetaFour_sq : zetaFour ^ 2 = -1 := by
  ext
  simp [zetaFour, Units.val_pow_eq_pow_val]

/-- In the root datum of quantum `sl₂` the pairing with the simple root is twice the
coordinate. -/
theorem sl2_pairing (μ : Fin 1 →₀ ℤ) : sl2.pairing 0 μ = 2 * μ 0 := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply, mul_add]
  | single i n =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hd : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
    have ha : (CartanDatum.typeA 1).cartan 0 0 = 2 := rfl
    simp [sl2, RootDatum.rootLattice, hd, ha, mul_comm]

/-- At the fourth root of unity `i` the parameter `ζ_i = i` differs from its inverse `-i`. -/
theorem zetaFour_sub_inv_ne_zero (i : Fin 1) :
    ((zetaFour ^ (CartanDatum.typeA 1).d i : ℂˣ) : ℂ) -
      (((zetaFour ^ (CartanDatum.typeA 1).d i)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  have hd : (CartanDatum.typeA 1).d i = 1 := rfl
  rw [hd, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, sub_neg_eq_add]
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by rw [two_mul]; exact h
  simp at h2

/-- A representation of the quantum group `U_i(𝔰𝔩₂)` given by generators and relations, at the
fourth root of unity `i`, on a space of dimension two: `E` exchanges the two basis vectors,
`F` acts by `0` and `K_μ` by the diagonal matrix with entries `1` and `(-1) ^ μ`. -/
noncomputable def swapRep : Uq ℂ zetaFour sl2 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Uq.lift (fun _ => !![0, 1; 1, 0]) (fun _ => 0)
    (fun μ => Matrix.diagonal ![1, (((-1 : ℂˣ) ^ μ 0 : ℂˣ) : ℂ)])
    (by
      ext a b
      fin_cases a <;> fin_cases b <;> simp)
    (fun μ ν => by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      fin_cases a <;> simp [zpow_add])
    (fun μ i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [sl2_pairing, zpow_mul, zpow_ofNat, zetaFour_sq]
      have hu : ((((-1 : ℂˣ) ^ μ 0 : ℂˣ) : ℂ)) * ((((-1 : ℂˣ) ^ μ 0 : ℂˣ) : ℂ)) = 1 := by
        rw [← Units.val_mul, ← mul_zpow]
        simp
      have hd : ∀ u : ℂ, Matrix.diagonal ![1, u] = !![1, 0; 0, u] := fun u => by
        ext a b
        fin_cases a <;> fin_cases b <;> simp
      generalize ((((-1 : ℂˣ) ^ μ 0 : ℂˣ) : ℂ)) = u at hu ⊢
      rw [hd, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.smul_of]
      simp [hu])
    (fun μ i => by simp)
    (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have h1 : (sl2.root 0) 0 = 1 := by simp [sl2, RootDatum.rootLattice]
      have h2 : (-sl2.root 0) 0 = -1 := by simp [sl2, RootDatum.rootLattice]
      rw [h1, h2]
      simp)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- In the quantum group `U_i(𝔰𝔩₂)` given by generators and relations, at the fourth root of
unity `i`, the square of `E` is not zero: it acts by the identity in `swapRep`. -/
theorem uq_E_sq_ne_zero_zetaFour : Uq.E ℂ zetaFour sl2 0 ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg swapRep h
  rw [map_pow, map_zero, swapRep, Uq.lift_E, pow_two, Matrix.mul_fin_two] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- At the fourth root of unity `i` the map from the quantum group `U_i(𝔰𝔩₂)` given by
generators and relations to the restricted quantum group is not injective: it sends `E ^ 2`,
which is not zero, to the square of `E^(1)`, which is zero. -/
theorem not_injective_map_of_uq_zetaFour
    (φ : Uq ℂ zetaFour sl2 →ₐ[ℂ] RestrictedUq sl2 ℂ zetaFour)
    (hφ : φ (Uq.E ℂ zetaFour sl2 0) = E sl2 ℂ zetaFour 0 1) : ¬ Function.Injective φ := by
  intro h
  refine uq_E_sq_ne_zero_zetaFour (h ?_)
  rw [map_pow, hφ, E_sq_zetaFour, map_zero]

/-- At the fourth root of unity `i` there is an algebra map from the quantum group `U_i(𝔰𝔩₂)`
given by generators and relations to the restricted quantum group that sends `E` to `E^(1)`,
and it is not injective: the reduction of the inclusion of the form of De Concini and Kac into
the form with divided powers is not an inclusion. -/
theorem exists_map_of_uq_not_injective_zetaFour :
    ∃ φ : Uq ℂ zetaFour sl2 →ₐ[ℂ] RestrictedUq sl2 ℂ zetaFour,
      φ (Uq.E ℂ zetaFour sl2 0) = E sl2 ℂ zetaFour 0 1 ∧ ¬ Function.Injective φ := by
  obtain ⟨φ, hE, -, -⟩ := exists_map_of_uq sl2 ℂ zetaFour zetaFour_sub_inv_ne_zero
  exact ⟨φ, hE 0, not_injective_map_of_uq_zetaFour φ (hE 0)⟩

end QuantumGroup.RestrictedSanity

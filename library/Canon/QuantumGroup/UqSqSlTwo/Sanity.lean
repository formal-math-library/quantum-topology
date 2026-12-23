import Canon.QuantumGroup.UqSqSlTwo
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for the quantized enveloping algebra `U_{q²}(𝔰𝔩₂)`

The Hopf algebra `QuantumGroup.UqSqSlTwo` is tested.

* The presentation: the five relations hold; the four generators generate; four elements of an
  algebra that satisfy the five equations are the images of the generators under exactly one
  algebra map; the quantum Casimir element is central; the two-dimensional representation
  exists; at `q = 2` over `ℚ` the generators are distinct, `K² ≠ 1`, `K` is not central and
  `E`, `F` do not commute, and the classical assignment `K ↦ 1` does not extend; at `q = 1` the
  relations force `K² = 1`.
* The Hopf structure: the values of `Δ`, `ε` and `S` on the generators; `ε` is the only counit
  for `Δ`; `S² = K (·) K⁻¹`; through `Δ`, every element acts on the `q`-antisymmetric vector of
  the tensor square of the two-dimensional representation by its counit, and `E` has the matrix
  entries that tell `Δ` from its opposite; at `q = 2` over `ℚ` the comultiplication is not
  cocommutative and the antipode is not an involution.
* The source's setting: over `ℚ(q^{1/2})` the last relation is
  `E F - F E = (K - K⁻¹) / (q² - q⁻²)`.
-/

namespace QuantumGroup.UqSqSlTwoSanity

open TensorProduct Matrix UqSqSlTwo

open scoped Kronecker

section Presentation

variable {k : Type*} [CommRing k] {q : kˣ}

theorem q_pow_mul_inv_pow (n : ℕ) : (q : k) ^ n * ((q⁻¹ : kˣ) : k) ^ n = 1 := by
  rw [← mul_pow, q.mul_inv, one_pow]

theorem inv_pow_mul_q_pow (n : ℕ) : ((q⁻¹ : kˣ) : k) ^ n * (q : k) ^ n = 1 := by
  rw [← mul_pow, q.inv_mul, one_pow]

theorem K_mul_E_pow : (K * E : Carrier k q) = (q : k) ^ 4 • (E * K) := by
  simpa [weightScalar] using K_mul_E (k := k) (q := q)

theorem K_mul_F_pow : (K * F : Carrier k q) = ((q⁻¹ : kˣ) : k) ^ 4 • (F * K) := by
  simpa [weightScalar] using K_mul_F (k := k) (q := q)

theorem smul_E_mul_F_sub_pow :
    ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) • (E * F - F * E : Carrier k q) = K - Kinv :=
  smul_E_mul_F_sub

theorem E_mul_Kinv_pow : (E * Kinv : Carrier k q) = (q : k) ^ 4 • (Kinv * E) := by
  simpa [weightScalar] using E_mul_Kinv (k := k) (q := q)

/-- The five defining relations hold in the algebra. -/
theorem relations :
    (K * Kinv : Carrier k q) = 1 ∧ (Kinv * K : Carrier k q) = 1 ∧
      (K * E : Carrier k q) = (q : k) ^ 4 • (E * K) ∧
      (K * F : Carrier k q) = ((q⁻¹ : kˣ) : k) ^ 4 • (F * K) ∧
      ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) • (E * F - F * E : Carrier k q) = K - Kinv :=
  ⟨K_mul_Kinv, Kinv_mul_K, K_mul_E_pow, K_mul_F_pow, smul_E_mul_F_sub_pow⟩

/-- Four elements of a `k`-algebra respect the defining relations if and only if they satisfy
the five equations. -/
theorem respects_iff_pow {A : Type*} [Ring A] [Algebra k A] (x : Fin 4 → A) :
    (∀ p ∈ relators k q, FreeAlgebra.lift k x p.1 = FreeAlgebra.lift k x p.2) ↔
      x 0 * x 1 = 1 ∧ x 1 * x 0 = 1 ∧ x 0 * x 2 = (q : k) ^ 4 • (x 2 * x 0) ∧
        x 0 * x 3 = ((q⁻¹ : kˣ) : k) ^ 4 • (x 3 * x 0) ∧
        ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) • (x 2 * x 3 - x 3 * x 2) = x 0 - x 1 := by
  rw [respects_iff]
  simp [weightScalar, bracketScalar]

/-- The four generators generate the algebra. -/
theorem adjoin_gens : Algebra.adjoin k {(K : Carrier k q), Kinv, E, F} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using induction_on with
  | scalar r => exact Subalgebra.algebraMap_mem _ r
  | hK => exact Algebra.subset_adjoin (by simp)
  | hKinv => exact Algebra.subset_adjoin (by simp)
  | hE => exact Algebra.subset_adjoin (by simp)
  | hF => exact Algebra.subset_adjoin (by simp)
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

/-- The universal property of the presentation: four elements `a`, `a'`, `e`, `f` of a
`k`-algebra with `a a' = a' a = 1`, `a e = q⁴ e a`, `a f = q⁻⁴ f a` and
`(q² - q⁻²) (e f - f e) = a - a'` are the images of `K`, `K⁻¹`, `E`, `F` under exactly one
algebra map. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra k A] (a a' e f : A)
    (h₁ : a * a' = 1) (h₂ : a' * a = 1) (h₃ : a * e = (q : k) ^ 4 • (e * a))
    (h₄ : a * f = ((q⁻¹ : kˣ) : k) ^ 4 • (f * a))
    (h₅ : ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) • (e * f - f * e) = a - a') :
    ∃! φ : Carrier k q →ₐ[k] A, φ K = a ∧ φ Kinv = a' ∧ φ E = e ∧ φ F = f := by
  have hx : ∀ p ∈ relators k q,
      FreeAlgebra.lift k ![a, a', e, f] p.1 = FreeAlgebra.lift k ![a, a', e, f] p.2 :=
    (respects_iff_pow _).2 ⟨h₁, h₂, h₃, h₄, h₅⟩
  refine ⟨lift _ hx, ⟨lift_K _ hx, lift_Kinv _ hx, lift_E _ hx, lift_F _ hx⟩, fun φ hφ => ?_⟩
  exact algHom_ext (hφ.1.trans (lift_K _ hx).symm) (hφ.2.1.trans (lift_Kinv _ hx).symm)
    (hφ.2.2.1.trans (lift_E _ hx).symm) (hφ.2.2.2.trans (lift_F _ hx).symm)

theorem Kinv_mul_F : (Kinv * F : Carrier k q) = (q : k) ^ 4 • (F * Kinv) := by
  have h : (F * K : Carrier k q) = (q : k) ^ 4 • (K * F) := by
    rw [K_mul_F_pow, smul_smul, q_pow_mul_inv_pow, one_smul]
  calc (Kinv * F : Carrier k q) = Kinv * (F * K) * Kinv := by
        rw [mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
    _ = (q : k) ^ 4 • (F * Kinv) := by
        rw [h, mul_smul_comm, smul_mul_assoc, ← mul_assoc, Kinv_mul_K, one_mul]

variable (k q) in
/-- The quantum Casimir element `(q² - q⁻²)² E F + q⁻² K + q² K⁻¹`. -/
noncomputable def casimir : Carrier k q :=
  ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) ^ 2 • (E * F) + ((q⁻¹ : kˣ) : k) ^ 2 • K +
    (q : k) ^ 2 • Kinv

theorem casimir_mul_E : casimir k q * E = E * casimir k q := by
  have h1 := K_mul_E_pow (k := k) (q := q)
  have h2 := E_mul_Kinv_pow (k := k) (q := q)
  have h3 : ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) •
      ((E : Carrier k q) * (E * F) - E * (F * E)) = E * K - (q : k) ^ 4 • (Kinv * E) := by
    rw [← h2, ← mul_sub, ← mul_sub, ← mul_smul_comm, smul_E_mul_F_sub_pow]
  have hq := q_pow_mul_inv_pow (k := k) (q := q) 2
  simp only [casimir, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [h1, h2]
  set c := (q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2 with hc
  set A : Carrier k q := E * (F * E)
  set B : Carrier k q := E * (E * F)
  set X : Carrier k q := E * K
  set Y : Carrier k q := Kinv * E
  have key : c ^ 2 • A = c ^ 2 • B - c • (X - (q : k) ^ 4 • Y) := by
    rw [← h3]; module
  have e1 : ((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 4 - ((q⁻¹ : kˣ) : k) ^ 2 - c = 0 := by
    rw [hc]; linear_combination (q : k) ^ 2 * hq
  have e2 : c * (q : k) ^ 4 + (q : k) ^ 2 - (q : k) ^ 2 * (q : k) ^ 4 = 0 := by
    rw [hc]; linear_combination (-(q : k) ^ 2) * hq
  have : c ^ 2 • A + ((q⁻¹ : kˣ) : k) ^ 2 • (q : k) ^ 4 • X + (q : k) ^ 2 • Y -
      (c ^ 2 • B + ((q⁻¹ : kˣ) : k) ^ 2 • X + (q : k) ^ 2 • (q : k) ^ 4 • Y) =
      (((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 4 - ((q⁻¹ : kˣ) : k) ^ 2 - c) • X +
        (c * (q : k) ^ 4 + (q : k) ^ 2 - (q : k) ^ 2 * (q : k) ^ 4) • Y := by
    rw [key]; module
  rw [e1, e2, zero_smul, zero_smul, add_zero] at this
  exact sub_eq_zero.mp this

theorem casimir_mul_F : casimir k q * F = F * casimir k q := by
  have h1 := K_mul_F_pow (k := k) (q := q)
  have h2 := Kinv_mul_F (k := k) (q := q)
  have h3 : ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2) •
      ((E : Carrier k q) * (F * F) - F * (E * F)) =
      ((q⁻¹ : kˣ) : k) ^ 4 • (F * K) - (q : k) ^ 4 • (F * Kinv) := by
    rw [← h1, ← h2, ← sub_mul, ← mul_assoc, ← mul_assoc, ← sub_mul, ← smul_mul_assoc,
      smul_E_mul_F_sub_pow]
  have hq := q_pow_mul_inv_pow (k := k) (q := q) 2
  simp only [casimir, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [h1, h2]
  set c := (q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2 with hc
  set A : Carrier k q := E * (F * F)
  set B : Carrier k q := F * (E * F)
  set X : Carrier k q := F * K
  set Y : Carrier k q := F * Kinv
  have key : c ^ 2 • A = c ^ 2 • B + c • (((q⁻¹ : kˣ) : k) ^ 4 • X - (q : k) ^ 4 • Y) := by
    rw [← h3]; module
  have e1 : c * ((q⁻¹ : kˣ) : k) ^ 4 + ((q⁻¹ : kˣ) : k) ^ 2 * ((q⁻¹ : kˣ) : k) ^ 4 -
      ((q⁻¹ : kˣ) : k) ^ 2 = 0 := by
    rw [hc]; linear_combination ((q⁻¹ : kˣ) : k) ^ 2 * hq
  have e2 : (q : k) ^ 2 * (q : k) ^ 4 - c * (q : k) ^ 4 - (q : k) ^ 2 = 0 := by
    rw [hc]; linear_combination (q : k) ^ 2 * hq
  have : c ^ 2 • A + ((q⁻¹ : kˣ) : k) ^ 2 • ((q⁻¹ : kˣ) : k) ^ 4 • X +
        (q : k) ^ 2 • (q : k) ^ 4 • Y -
      (c ^ 2 • B + ((q⁻¹ : kˣ) : k) ^ 2 • X + (q : k) ^ 2 • Y) =
      (c * ((q⁻¹ : kˣ) : k) ^ 4 + ((q⁻¹ : kˣ) : k) ^ 2 * ((q⁻¹ : kˣ) : k) ^ 4 -
        ((q⁻¹ : kˣ) : k) ^ 2) • X +
        ((q : k) ^ 2 * (q : k) ^ 4 - c * (q : k) ^ 4 - (q : k) ^ 2) • Y := by
    rw [key]; module
  rw [e1, e2, zero_smul, zero_smul, add_zero] at this
  exact sub_eq_zero.mp this

theorem casimir_mul_K : casimir k q * K = K * casimir k q := by
  have h : (K : Carrier k q) * (E * F) = E * F * K := by
    rw [← mul_assoc, K_mul_E_pow, smul_mul_assoc, mul_assoc, K_mul_F_pow, mul_smul_comm, smul_smul,
      q_pow_mul_inv_pow, one_smul, mul_assoc]
  simp only [casimir, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h, K_mul_Kinv,
    Kinv_mul_K]

/-- The quantum Casimir element `(q² - q⁻²)² E F + q⁻² K + q² K⁻¹` is central: a consequence of
all the relations together, with their exponents `q^{±4}` and the factor `q² - q⁻²`. -/
theorem casimir_central (x : Carrier k q) : casimir k q * x = x * casimir k q := by
  induction x using induction_on with
  | scalar r => exact (Algebra.commutes r _).symm
  | hK => exact casimir_mul_K
  | hKinv =>
    calc casimir k q * Kinv = Kinv * (K * casimir k q) * Kinv := by
          rw [← mul_assoc, Kinv_mul_K, one_mul]
      _ = Kinv * casimir k q := by
          rw [← casimir_mul_K, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
  | hE => exact casimir_mul_E
  | hF => exact casimir_mul_F
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- At `q = 1` the relations force `K = K⁻¹`, so that `K² = 1`. -/
theorem K_mul_K_of_q_eq_one : (K * K : Carrier k 1) = 1 := by
  have h := smul_E_mul_F_sub_pow (k := k) (q := 1)
  simp only [inv_one, Units.val_one, one_pow, sub_self, zero_smul] at h
  have h2 : (K : Carrier k 1) = Kinv := sub_eq_zero.mp h.symm
  nth_rewrite 2 [h2]
  exact K_mul_Kinv

end Presentation

section Hopf

variable {k : Type*} [CommRing k] {q : kˣ}

/-- The Hopf algebra `UqSqSlTwo k q` has the presented algebra `UqSqSlTwo.Carrier k q` as its
underlying algebra, and its comultiplication, counit and antipode are the maps `comul`, `counit`
and `antipode`. -/
theorem hopfAlgebra_maps (x : UqSqSlTwo k q) :
    Coalgebra.comul (R := k) x = comul k q x ∧ Coalgebra.counit (R := k) x = counit k q x ∧
      HopfAlgebra.antipode k x = antipode k q x :=
  ⟨rfl, rfl, rfl⟩

/-- The source's values of `Δ` on the generators. -/
theorem comul_gen :
    Coalgebra.comul (R := k) (K : Carrier k q) = K ⊗ₜ K ∧
      Coalgebra.comul (R := k) (Kinv : Carrier k q) = Kinv ⊗ₜ Kinv ∧
      Coalgebra.comul (R := k) (E : Carrier k q) = 1 ⊗ₜ E + E ⊗ₜ K ∧
      Coalgebra.comul (R := k) (F : Carrier k q) = Kinv ⊗ₜ F + F ⊗ₜ 1 :=
  ⟨comul_K, comul_Kinv, comul_E, comul_F⟩

/-- The values of `ε` on the generators. -/
theorem counit_gen :
    Coalgebra.counit (R := k) (K : Carrier k q) = 1 ∧
      Coalgebra.counit (R := k) (Kinv : Carrier k q) = 1 ∧
      Coalgebra.counit (R := k) (E : Carrier k q) = 0 ∧
      Coalgebra.counit (R := k) (F : Carrier k q) = 0 :=
  ⟨counit_K, counit_Kinv, counit_E, counit_F⟩

/-- The source's values of `S` on the generators. -/
theorem antipode_gen :
    HopfAlgebra.antipode k (K : Carrier k q) = Kinv ∧
      HopfAlgebra.antipode k (Kinv : Carrier k q) = K ∧
      HopfAlgebra.antipode k (E : Carrier k q) = -(E * Kinv) ∧
      HopfAlgebra.antipode k (F : Carrier k q) = -(K * F) :=
  ⟨antipode_K, antipode_Kinv, antipode_E, antipode_F⟩

/-- The counit is determined by the comultiplication: a linear form `χ` with
`(χ ⊗ id) Δ = id` is `ε`. -/
theorem counit_unique (χ : Carrier k q →ₗ[k] k)
    (h : ∀ x, TensorProduct.lid k (Carrier k q)
      (χ.rTensor (Carrier k q) (Coalgebra.comul (R := k) x)) = x) :
    χ = Coalgebra.counit (R := k) := by
  have key (t : Carrier k q ⊗[k] Carrier k q) :
      χ (TensorProduct.rid k (Carrier k q)
        ((Coalgebra.counit (R := k)).lTensor (Carrier k q) t)) =
      Coalgebra.counit (R := k) (TensorProduct.lid k (Carrier k q)
        (χ.rTensor (Carrier k q) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  ext x
  have h1 := key (Coalgebra.comul (R := k) x)
  rw [h x, Coalgebra.lTensor_counit_comul] at h1
  simpa using h1

/-- The square of the antipode is conjugation by `K`: `S² x = K x K⁻¹`. -/
theorem antipode_antipode (x : Carrier k q) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K * x * Kinv := by
  have hnm (x y : Carrier k q) : -x * y = -(x * y) := neg_mul x y
  have hmn (x y : Carrier k q) : x * -y = -(x * y) := mul_neg x y
  change antipode k q (antipode k q x) = K * x * Kinv
  induction x using induction_on with
  | scalar r =>
    rw [antipode_algebraMap, antipode_algebraMap, ← Algebra.commutes, mul_assoc, K_mul_Kinv,
      mul_one]
  | hK => rw [antipode_K, antipode_Kinv, mul_assoc, K_mul_Kinv, mul_one]
  | hKinv => rw [antipode_Kinv, antipode_K, K_mul_Kinv, one_mul]
  | hE => rw [antipode_E, map_neg, antipode_mul, antipode_E, antipode_Kinv, hmn, neg_neg, mul_assoc]
  | hF => rw [antipode_F, map_neg, antipode_mul, antipode_F, antipode_K, hnm, neg_neg]
  | mul a b ha hb =>
    rw [antipode_mul, antipode_mul, ha, hb]
    simp only [mul_assoc]
    rw [Kinv_mul_K_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]

end Hopf

section StandardRep

variable {k : Type*} [Field k] (q : kˣ)

/-- The matrices of `K`, `K⁻¹`, `E`, `F` in the two-dimensional representation. -/
noncomputable def stdGen : Fin 4 → Matrix (Fin 2) (Fin 2) k :=
  ![!![(q : k) ^ 2, 0; 0, ((q⁻¹ : kˣ) : k) ^ 2], !![((q⁻¹ : kˣ) : k) ^ 2, 0; 0, (q : k) ^ 2],
    !![0, 1; 0, 0], !![0, 0; 1, 0]]

theorem stdGen_respects : ∀ p ∈ relators k q,
    FreeAlgebra.lift k (stdGen q) p.1 = FreeAlgebra.lift k (stdGen q) p.2 := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  refine (respects_iff_pow _).2 ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp [stdGen, Matrix.mul_apply, Fin.sum_univ_two]; try field_simp; try ring)

/-- The two-dimensional representation of `U_{q²}(𝔰𝔩₂)`: `K ↦ diag(q², q⁻²)`, `E ↦ E₁₂`,
`F ↦ E₂₁`. -/
noncomputable def stdRep : Carrier k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  lift (stdGen q) (stdGen_respects q)

/-- The two-dimensional representation has the stated values on the generators. -/
theorem stdRep_gen :
    stdRep q K = !![(q : k) ^ 2, 0; 0, ((q⁻¹ : kˣ) : k) ^ 2] ∧
      stdRep q Kinv = !![((q⁻¹ : kˣ) : k) ^ 2, 0; 0, (q : k) ^ 2] ∧
      stdRep q E = !![0, 1; 0, 0] ∧ stdRep q F = !![0, 0; 1, 0] :=
  ⟨lift_K _ _, lift_Kinv _ _, lift_E _ _, lift_F _ _⟩

/-- The two-dimensional representation exists: `K ↦ diag(q², q⁻²)`, `K⁻¹ ↦ diag(q⁻², q²)`,
`E ↦ E₁₂`, `F ↦ E₂₁` extends to an algebra map. With other exponents of `q` in the relations,
another factor than `q² - q⁻²`, or a further relation such as `K² = 1`, it does not. -/
theorem exists_stdRep :
    ∃ ρ : Carrier k q →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      ρ K = !![(q : k) ^ 2, 0; 0, ((q⁻¹ : kˣ) : k) ^ 2] ∧
        ρ Kinv = !![((q⁻¹ : kˣ) : k) ^ 2, 0; 0, (q : k) ^ 2] ∧
        ρ E = !![0, 1; 0, 0] ∧ ρ F = !![0, 0; 1, 0] :=
  ⟨stdRep q, stdRep_gen q⟩

variable (k) in
/-- `a ↦ a ⊗ₖ 1`, an algebra map from the `2 × 2` to the `4 × 4` matrices. -/
noncomputable def kroneckerLeft : Matrix (Fin 2) (Fin 2) k →ₐ[k] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  AlgHom.ofLinearMap
    { toFun := fun a => a ⊗ₖ 1
      map_add' := fun a b => add_kronecker a b 1
      map_smul' := fun c a => smul_kronecker c a 1 }
    one_kronecker_one fun a b => by
      change (a * b) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) = a ⊗ₖ 1 * b ⊗ₖ 1
      rw [← mul_kronecker_mul, mul_one]

variable (k) in
/-- `a ↦ 1 ⊗ₖ a`, an algebra map from the `2 × 2` to the `4 × 4` matrices. -/
noncomputable def kroneckerRight : Matrix (Fin 2) (Fin 2) k →ₐ[k] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  AlgHom.ofLinearMap
    { toFun := fun a => 1 ⊗ₖ a
      map_add' := fun a b => kronecker_add 1 a b
      map_smul' := fun c a => kronecker_smul c 1 a }
    one_kronecker_one fun a b => by
      change (1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ (a * b) = 1 ⊗ₖ a * 1 ⊗ₖ b
      rw [← mul_kronecker_mul, mul_one]

/-- The tensor square of the two-dimensional representation, as an algebra map on
`U_{q²}(𝔰𝔩₂) ⊗ U_{q²}(𝔰𝔩₂)`: `a ⊗ b ↦ ρ(a) ⊗ₖ ρ(b)`. -/
noncomputable def tensorSquare : Carrier k q ⊗[k] Carrier k q →ₐ[k]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  Algebra.TensorProduct.lift ((kroneckerLeft k).comp (stdRep q)) ((kroneckerRight k).comp (stdRep q))
    fun a b => by
      change stdRep q a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) * 1 ⊗ₖ stdRep q b =
        1 ⊗ₖ stdRep q b * stdRep q a ⊗ₖ 1
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

theorem tensorSquare_tmul (a b : Carrier k q) :
    tensorSquare q (a ⊗ₜ b) = stdRep q a ⊗ₖ stdRep q b := by
  change stdRep q a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) k) * 1 ⊗ₖ stdRep q b = _
  rw [← mul_kronecker_mul, mul_one, one_mul]

/-- How `E` acts on the tensor square of the two-dimensional representation, through `Δ`: the
entry `e₀ ⊗ e₁ ↦ e₀ ⊗ e₀` comes from `1 ⊗ E` and is `1`; the entry `e₁ ⊗ e₀ ↦ e₀ ⊗ e₀` comes
from `E ⊗ K` and is `q²`. For the opposite comultiplication the two values are exchanged. -/
theorem tensorSquare_comul_E :
    tensorSquare q (Coalgebra.comul (R := k) (E : Carrier k q)) (0, 0) (0, 1) = 1 ∧
      tensorSquare q (Coalgebra.comul (R := k) (E : Carrier k q)) (0, 0) (1, 0) =
        (q : k) ^ 2 := by
  obtain ⟨hK, -, hE, -⟩ := stdRep_gen q
  rw [(comul_gen (k := k) (q := q)).2.2.1]
  simp [tensorSquare_tmul, hK, hE]

/-- The `q`-antisymmetric vector `e₀ ⊗ e₁ - q⁻² e₁ ⊗ e₀` of the tensor square. -/
noncomputable def antisymmVec : Fin 2 × Fin 2 → k :=
  fun r => ![![0, 1], ![-((q⁻¹ : kˣ) : k) ^ 2, 0]] r.1 r.2

/-- Through `Δ`, every element acts on the `q`-antisymmetric vector `e₀ ⊗ e₁ - q⁻² e₁ ⊗ e₀` of
the tensor square of the two-dimensional representation by its counit: the vector spans a copy
of the trivial representation. -/
theorem tensorSquare_comul_mulVec (x : Carrier k q) :
    tensorSquare q (Coalgebra.comul (R := k) x) *ᵥ antisymmVec q =
      Coalgebra.counit (R := k) x • antisymmVec q := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  obtain ⟨hK, hKi, hE, hF⟩ := stdRep_gen q
  change tensorSquare q (comul k q x) *ᵥ antisymmVec q = counit k q x • antisymmVec q
  induction x using induction_on with
  | scalar r => simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | hK =>
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [tensorSquare_tmul, hK, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, antisymmVec]
  | hKinv =>
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [tensorSquare_tmul, hKi, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, antisymmVec]
  | hE =>
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [tensorSquare_tmul, hK, hE, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, antisymmVec]
  | hF =>
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [tensorSquare_tmul, hKi, hF, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, antisymmVec]
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, map_mul, smul_smul,
      mul_comm]
  | add a b ha hb => rw [map_add, map_add, Matrix.add_mulVec, ha, hb, map_add, add_smul]

/-- Over a field with `q⁴ ≠ 1` the last relation takes the source's form
`E F - F E = (K - K⁻¹) / (q² - q⁻²)`. -/
theorem E_mul_F_sub_F_mul_E {q : kˣ} (hq : (q : k) ^ 4 ≠ 1) :
    (E * F - F * E : Carrier k q) =
      ((q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2)⁻¹ • (K - Kinv) := by
  have hc : (q : k) ^ 2 - ((q⁻¹ : kˣ) : k) ^ 2 ≠ 0 := fun h => hq <| by
    linear_combination (q : k) ^ 2 * h + q_pow_mul_inv_pow (k := k) (q := q) 2
  rw [← smul_E_mul_F_sub_pow, smul_smul, inv_mul_cancel₀ hc, one_smul]

end StandardRep

section AtTwo

/-- The parameter `q = 2` of the rational numbers. -/
noncomputable def two : ℚˣ :=
  Units.mk0 2 two_ne_zero

/-- At `q = 2` over `ℚ` the four generators are distinct elements. -/
theorem gens_ne_at_two :
    (K : Carrier ℚ two) ≠ Kinv ∧ (K : Carrier ℚ two) ≠ E ∧ (K : Carrier ℚ two) ≠ F ∧ (Kinv : Carrier ℚ two) ≠ E ∧ (Kinv : Carrier ℚ two) ≠ F ∧
      (E : Carrier ℚ two) ≠ F := by
  obtain ⟨hK, hKi, hE, hF⟩ := stdRep_gen two
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [hK, hKi] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [hK, hE] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [hK, hF] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [hKi, hE] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [hKi, hF] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 1
    rw [hE, hF] at h'
    norm_num [two] at h'

/-- No relation beyond the stated ones: at `q = 2` over `ℚ`, `K² ≠ 1` (at `q = 1` it is `1`),
`K` is not central and `E`, `F` do not commute. -/
theorem no_more_relations_at_two :
    (K * K : Carrier ℚ two) ≠ 1 ∧ (K * E : Carrier ℚ two) ≠ E * K ∧ (E * F : Carrier ℚ two) ≠ F * E := by
  obtain ⟨hK, -, hE, hF⟩ := stdRep_gen two
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [map_mul, map_one, hK] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 1
    rw [map_mul, map_mul, hK, hE] at h'
    norm_num [two] at h'
  · have h' := congrFun (congrFun (congrArg (stdRep two) h) 0) 0
    rw [map_mul, map_mul, hE, hF] at h'
    norm_num [two] at h'

/-- The relations are not empty: at `q = 2` over `ℚ` the classical assignment `K ↦ 1`,
`E ↦ E₁₂`, `F ↦ E₂₁` does not extend to the algebra, because `(q² - q⁻²) (E F - F E) = K - K⁻¹`
fails for it. -/
theorem not_exists_algHom_at_two :
    ¬ ∃ ρ : Carrier ℚ two →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ρ K = 1 ∧ ρ E = !![0, 1; 0, 0] ∧ ρ F = !![0, 0; 1, 0] := by
  rintro ⟨ρ, hK, hE, hF⟩
  have hKi : ρ Kinv = 1 := by
    have h := congrArg ρ (Kinv_mul_K (k := ℚ) (q := two))
    rwa [map_mul, hK, mul_one, map_one] at h
  have h := congrArg ρ (smul_E_mul_F_sub_pow (k := ℚ) (q := two))
  rw [map_smul, map_sub, map_sub, map_mul, map_mul, hK, hKi, hE, hF] at h
  have h' := congrFun (congrFun h 0) 0
  norm_num [two, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- At `q = 2` over `ℚ` the comultiplication is not cocommutative. -/
theorem comul_E_ne_comm_at_two :
    TensorProduct.comm ℚ (Carrier ℚ two) (Carrier ℚ two) (Coalgebra.comul (R := ℚ) (E : Carrier ℚ two)) ≠
      Coalgebra.comul (R := ℚ) (E : Carrier ℚ two) := by
  obtain ⟨hK, -, hE, -⟩ := stdRep_gen two
  intro h
  rw [(comul_gen (k := ℚ) (q := two)).2.2.1] at h
  have h' := congrFun (congrFun (congrArg (tensorSquare two) h) (0, 0)) (0, 1)
  norm_num [two, tensorSquare_tmul, hK, hE] at h'

/-- At `q = 2` over `ℚ` the antipode is not an involution: `S² E = q⁴ E = 16 E ≠ E`. -/
theorem antipode_antipode_E_at_two :
    HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (E : Carrier ℚ two)) = (16 : ℚ) • (E : Carrier ℚ two) ∧
      HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (E : Carrier ℚ two)) ≠ E := by
  have h16 : HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (E : Carrier ℚ two)) = (16 : ℚ) • (E : Carrier ℚ two) := by
    rw [antipode_antipode, K_mul_E_pow, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
    norm_num [two]
  refine ⟨h16, fun h => ?_⟩
  have h' := congrFun (congrFun (congrArg (stdRep two) (h16.symm.trans h)) 0) 1
  rw [map_smul, (stdRep_gen two).2.2.1] at h'
  norm_num at h'

end AtTwo

section Source

/-- The source's parameter `q = (q^{1/2})²` in its ground field `ℚ(q^{1/2})`: the square root
`q^{1/2}` is the variable of `RatFunc ℚ`. -/
noncomputable def sourceParam : (RatFunc ℚ)ˣ :=
  Units.mk0 (RatFunc.X ^ 2) (pow_ne_zero 2 RatFunc.X_ne_zero)

theorem sourceParam_pow_four_ne_one : ((sourceParam : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 4 ≠ 1 := by
  intro h
  have h8 : (RatFunc.X : RatFunc ℚ) ^ 8 = 1 := by
    rw [← h, sourceParam, Units.val_mk0, ← pow_mul]
  have hp : (Polynomial.X ^ 8 : Polynomial ℚ) = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_pow, RatFunc.algebraMap_X, map_one]
    exact h8
  simpa using congrArg (Polynomial.coeff · 0) hp

/-- Over the source's field `ℚ(q^{1/2})` the algebra is the source's: the last relation reads
`E F - F E = (K - K⁻¹) / (q² - q⁻²)`. -/
theorem source_E_mul_F_sub_F_mul_E :
    (E * F - F * E : Carrier (RatFunc ℚ) sourceParam) =
      ((sourceParam : RatFunc ℚ) ^ 2 - ((sourceParam⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2)⁻¹ •
        (K - Kinv) :=
  E_mul_F_sub_F_mul_E sourceParam_pow_four_ne_one

/-- Over the source's field `E` and `F` do not commute. -/
theorem source_E_mul_F_ne_F_mul_E :
    (E * F : Carrier (RatFunc ℚ) sourceParam) ≠ F * E := by
  obtain ⟨-, -, hE, hF⟩ := stdRep_gen sourceParam
  intro h
  have h' := congrFun (congrFun (congrArg (stdRep sourceParam) h) 0) 0
  rw [map_mul, map_mul, hE, hF] at h'
  simp at h'

end Source

end QuantumGroup.UqSqSlTwoSanity

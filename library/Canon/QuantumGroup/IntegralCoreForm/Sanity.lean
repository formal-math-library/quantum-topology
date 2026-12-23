/-
Tests for the integral core form of a quantum group.
-/
import Canon.QuantumGroup.IntegralCoreForm
import Canon.Lemmas.QuantumGroup.CartanQValues
import Canon.Lemmas.QuantumGroup.IntegralCoreForm.DividedBasis
import Canon.Lemmas.QuantumGroup.KBinomialLusztig
import Canon.Lemmas.QuantumGroup.PBW.TypeAOne
import Canon.Lemmas.QuantumGroup.UhIntegral.Generic
import Canon.Lemmas.RootSystem.LongestWords
import Canon.QuantumGroup.CyclotomicSqrtExtension.Sanity
import Canon.QuantumGroup.RootVector.Sanity

/-!
# The integral core form: tests

* The root: its square is `∏ (q ^ (d j) - 1)`; for `d = m = 1` it is `s_1`, for `d = 2`, `m = 1` it
  is `s_1 s_2`.
* The source's setting, any Cartan datum with a longest word over a field of characteristic `0`: the
  form is free over `Ã` with the basis `√((q; q)_n) e(n, δ)`, and a multiple of a generator
  `e(n, δ)` or of a root vector is in the form exactly when its coefficient is divisible by the
  root.
* Examples: in type `A₂` the root vector `E_0 E_1 - v⁻¹ E_1 E_0`; in type `B₂` the vector `E_1` of
  the long simple root, which needs `s_1 s_2`; in type `A₁` the elements `F K_α`, `E` and `Q(1)`,
  which are not in the form, so each block of `n` needs its root.
* In type `A₁` the form lies in `Ã ⊗ U_ℤ` and contains the product of `s_1 E` and `s_1 F K_α`.
-/

noncomputable section

open TensorProduct

namespace QuantumGroup

namespace IntegralCoreFormSanity

attribute [local instance] RatFunc.intLaurentAlgebra

open CyclotomicSqrtExtension

/-- The square of the root is `∏_{j = 1}^m (q ^ (d j) - 1)`, with `q = v²`. -/
theorem sqrtQPochhammer_sq {d : ℕ} (hd : 0 < d) (m : ℕ) :
    sqrtQPochhammer d m ^ 2 = algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
      (∏ j ∈ Finset.range m, ((LaurentPolynomial.T 2) ^ (d * (j + 1)) - 1)) := by
  rw [sqrtQPochhammer, ← Finset.prod_pow, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : ((LaurentPolynomial.T 2 : LaurentPolynomial ℤ)) ^ (d * (j + 1)) - 1 =
      ∏ e ∈ (d * (j + 1)).divisors, LaurentPolynomial.qCyclotomic e.toPNat' := by
    have := congrArg (Polynomial.aeval (LaurentPolynomial.T 2 : LaurentPolynomial ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < d * (j + 1) by positivity) ℤ)
    rw [map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one] at this
    refine this.symm.trans (Finset.prod_congr rfl fun e he => ?_)
    rw [LaurentPolynomial.qCyclotomic, Nat.toPNat'_coe, if_pos (Nat.pos_of_mem_divisors he)]
  rw [h, map_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun e _ => sqrtCyclotomic_sq _

/-- Value: the root of `q - 1` is `s_1`. -/
theorem sqrtQPochhammer_one_one : sqrtQPochhammer 1 1 = sqrtCyclotomic 1 := by
  simp [sqrtQPochhammer]
  rfl

/-- Value: the root of `q² - 1` is `s_1 s_2`. -/
theorem sqrtQPochhammer_two_one : sqrtQPochhammer 2 1 = sqrtCyclotomic 1 * sqrtCyclotomic 2 := by
  simp [sqrtQPochhammer, Nat.Prime.divisors Nat.prime_two]
  rfl

/-- The root of the empty product is `1`. -/
theorem sqrtQPochhammer_zero (d : ℕ) : sqrtQPochhammer d 0 = 1 := by simp [sqrtQPochhammer]

variable {I : Type} [Fintype I] [DecidableEq I] (k : Type) [Field k] (C : CartanDatum I)
  (w : List I)

/-- A scaled basis element is in the form. -/
theorem smul_tmul_mem (p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)))
    (δ : I → Fin 2) :
    ((∏ r, sqrtQPochhammer (C.d (w.get r)) (p.1 r)) *
          (∏ j, sqrtQPochhammer (C.d j) (p.2.1 j)) *
        ∏ r, sqrtQPochhammer (C.d (w.get r)) (p.2.2 r)) •
      ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Uq.pbwDividedElement k C w p δ) ∈
      Uq.integralCoreForm k C w :=
  Submodule.subset_span ⟨(p, δ), rfl⟩

/-- The unit is in the form. -/
theorem one_tmul_one_mem :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        (1 : Uq (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)) ∈
      Uq.integralCoreForm k C w := by
  have h := smul_tmul_mem k C w (0, 0, 0) 0
  have h1 : Uq.pbwDividedElement k C w (0, 0, 0) 0 = 1 := by
    have hQ : HabiroLe.cartanQ k C.d 0 0 = 1 := by
      rw [HabiroLe.cartanQ_zero]
      rfl
    simp [Uq.pbwDividedElement, hQ, Uq.negDividedMonomial, Uq.posDividedMonomial, Uq.pbwCartan,
      dividedPowerB]
  simpa [sqrtQPochhammer_zero, h1] using h

/-- The dilated elements `(q; q)_n e(n, δ)` are in the form. -/
theorem sq_smul_tmul_mem (p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)))
    (δ : I → Fin 2) :
    (((∏ r, sqrtQPochhammer (C.d (w.get r)) (p.1 r)) *
          (∏ j, sqrtQPochhammer (C.d j) (p.2.1 j)) *
        ∏ r, sqrtQPochhammer (C.d (w.get r)) (p.2.2 r)) ^ 2) •
      ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Uq.pbwDividedElement k C w p δ) ∈
      Uq.integralCoreForm k C w := by
  rw [sq, ← smul_smul]
  exact Submodule.smul_mem _ _ (smul_tmul_mem k C w p δ)

section Basis

/-! In the source's setting the elements `√((q; q)_n) e(n, δ)` are a basis of the form. -/

/-- The image of a power of `v`. -/
theorem algebraMap_T (n : ℤ) :
    algebraMap (LaurentPolynomial ℤ) (RatFunc k) (LaurentPolynomial.T n) = RatFunc.X ^ n :=
  (LaurentPolynomial.eval₂_T _ _ n).trans (by simp)

/-- In characteristic `0` the ring `A` lies in `k(v)`. -/
theorem algebraMap_injective [CharZero k] :
    Function.Injective (algebraMap (LaurentPolynomial ℤ) (RatFunc k)) :=
  Uq.eval₂_X_injective k

/-- A square root of a nonzero element of `A` is not a zero divisor. -/
theorem eq_zero_of_mul_eq_zero {a : LaurentPolynomial ℤ} (ha : a ≠ 0)
    {s x : CyclotomicSqrtExtension} (hs : s ^ 2 = algebraMap _ CyclotomicSqrtExtension a)
    (h : x * s = 0) : x = 0 := by
  have := CyclotomicSqrtExtension.free
  have h1 : algebraMap _ CyclotomicSqrtExtension a * x = 0 := by
    rw [← hs]
    linear_combination s * h
  exact (smul_eq_zero.1 ((Algebra.smul_def a x).trans h1)).resolve_left ha

/-- The factors `q ^ m - 1` are not `0`. -/
theorem T_pow_sub_one_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ^ m - 1 ≠ 0 := by
  intro h
  have h1 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h
  rw [map_sub, map_pow, LaurentPolynomial.eval₂_T, map_one, map_zero, sub_eq_zero,
    Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1
  exact (one_lt_pow₀ (by norm_num) hm).ne' h1

variable {k C w}

omit [Fintype I] [DecidableEq I] in
/-- Products of the factors `q ^ (d j) - 1` are not `0`. -/
theorem factorial_ne_zero {ι : Type} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) (n : ι → ℕ) :
    ∏ i, ∏ j ∈ Finset.range (n i),
      ((LaurentPolynomial.T 2 : LaurentPolynomial ℤ) ^ (d i * (j + 1)) - 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
    T_pow_sub_one_ne_zero (Nat.mul_pos (hd i) j.succ_pos).ne'

/-- **The source's definition.** For a longest word, over a field of characteristic `0`, the form is
free over `Ã` with the basis `√((q; q)_n) e(n, δ)`, where `√((q; q)_n)` is a square root of
`(q; q)_n` up to sign. -/
theorem exists_basis [CharZero k] (hw : C.IsLongestWord w) :
    ∃ (s : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) → CyclotomicSqrtExtension)
      (b : Module.Basis (((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2))
        CyclotomicSqrtExtension (Uq.integralCoreForm k C w)),
      (∀ n, s n ^ 2 = algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
        ((∏ r, ∏ j ∈ Finset.range (n.1 r),
            (LaurentPolynomial.T 2 ^ (C.d (w.get r) * (j + 1)) - 1)) *
          (∏ i, ∏ j ∈ Finset.range (n.2.1 i), (LaurentPolynomial.T 2 ^ (C.d i * (j + 1)) - 1)) *
          ∏ r, ∏ j ∈ Finset.range (n.2.2 r),
            (LaurentPolynomial.T 2 ^ (C.d (w.get r) * (j + 1)) - 1))) ∧
      ∀ n δ, (b (n, δ)).1 = s n •
        ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Uq.pbwDividedElement k C w n δ) := by
  have hli := Uq.linearIndependent_one_tmul_pbwDividedElement (k := k) two_ne_zero
    (algebraMap_injective k) hw
  let s : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) → CyclotomicSqrtExtension := fun n =>
    (∏ r, sqrtQPochhammer (C.d (w.get r)) (n.1 r)) * (∏ j, sqrtQPochhammer (C.d j) (n.2.1 j)) *
      ∏ r, sqrtQPochhammer (C.d (w.get r)) (n.2.2 r)
  have hs : ∀ n, s n ^ 2 = algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension
        ((∏ r, ∏ j ∈ Finset.range (n.1 r),
            (LaurentPolynomial.T 2 ^ (C.d (w.get r) * (j + 1)) - 1)) *
          (∏ i, ∏ j ∈ Finset.range (n.2.1 i), (LaurentPolynomial.T 2 ^ (C.d i * (j + 1)) - 1)) *
          ∏ r, ∏ j ∈ Finset.range (n.2.2 r),
            (LaurentPolynomial.T 2 ^ (C.d (w.get r) * (j + 1)) - 1)) := fun n => by
    rw [map_mul, map_mul, map_prod, map_prod, map_prod,
      Finset.prod_congr rfl fun r _ => (sqrtQPochhammer_sq (C.d_pos (w.get r)) (n.1 r)).symm,
      Finset.prod_congr rfl fun i _ => (sqrtQPochhammer_sq (C.d_pos i) (n.2.1 i)).symm,
      Finset.prod_congr rfl fun r _ => (sqrtQPochhammer_sq (C.d_pos (w.get r)) (n.2.2 r)).symm,
      Finset.prod_pow, Finset.prod_pow, Finset.prod_pow]
    ring
  have h : LinearIndependent CyclotomicSqrtExtension
      fun p : ((Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) × (I → Fin 2) => s p.1 •
        ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
          Uq.pbwDividedElement k C w p.1 p.2) := by
    rw [linearIndependent_iff'] at hli ⊢
    intro t g hg i hi
    refine eq_zero_of_mul_eq_zero (mul_ne_zero (mul_ne_zero
      (factorial_ne_zero (fun _ => C.d_pos _) _) (factorial_ne_zero C.d_pos _))
      (factorial_ne_zero (fun _ => C.d_pos _) _)) (hs i.1) (hli t (fun i => g i * s i.1) ?_ i hi)
    rw [← hg]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
  exact ⟨s, Module.Basis.span h, hs, fun n δ =>
    congrArg Subtype.val (Module.Basis.span_apply h (n, δ))⟩

/-- **Membership.** A multiple of a generator `e(n, δ)` is in the form exactly when its coefficient
is divisible by the root of `(q; q)_n`. -/
theorem smul_tmul_mem_iff [CharZero k] (hw : C.IsLongestWord w)
    (n : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) (δ : I → Fin 2)
    (c : CyclotomicSqrtExtension) :
    c • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] Uq.pbwDividedElement k C w n δ) ∈
        Uq.integralCoreForm k C w ↔
      (∏ r, sqrtQPochhammer (C.d (w.get r)) (n.1 r)) * (∏ j, sqrtQPochhammer (C.d j) (n.2.1 j)) *
        (∏ r, sqrtQPochhammer (C.d (w.get r)) (n.2.2 r)) ∣ c :=
  (Uq.linearIndependent_one_tmul_pbwDividedElement two_ne_zero
    (algebraMap_injective k) hw).smul_mem_span_smul_iff _ (n, δ) c

/-- Root vectors: a multiple `c E_γ` is in the form exactly when `c` is divisible by the root of
`q_γ - 1`. -/
theorem smul_posRootVector_mem_iff [CharZero k] (hw : C.IsLongestWord w) (r : Fin w.length)
    (c : CyclotomicSqrtExtension) :
    c • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        Uq.posRootVector (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r) ∈
        Uq.integralCoreForm k C w ↔ sqrtQPochhammer (C.d (w.get r)) 1 ∣ c := by
  have h : Uq.pbwDividedElement k C w (0, 0, Pi.single r 1) 0 =
      Uq.posRootVector (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C w r :=
    (Uq.pbwDividedElement_pos k C w _).trans (pbwDividedE_single _ _ _ _ _ _ _ _)
  have h1 : ∏ i, sqrtQPochhammer (C.d (w.get i)) (Pi.single (M := fun _ => ℕ) r 1 i) =
      sqrtQPochhammer (C.d (w.get r)) 1 := by
    rw [Finset.prod_eq_single r (fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, sqrtQPochhammer_zero]) (by simp), Pi.single_eq_same]
  rw [← h, smul_tmul_mem_iff hw, h1]
  simp [sqrtQPochhammer_zero]

/-- **Type `A₂`**, the word `[0, 1, 0]`: a multiple of the root vector
`E_(α_0 + α_1) = E_0 E_1 - v⁻¹ E_1 E_0` is in the form exactly when its coefficient is divisible by
the root `s_1` of `q - 1`. -/
theorem typeA_two_mem_iff [CharZero k] (c : CyclotomicSqrtExtension) :
    c • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        (Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
              (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
            Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
              (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 -
          (RatFunc.X : RatFunc k)⁻¹ •
            (Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
                (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
              Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
                (RootDatum.rootLattice (CartanDatum.typeA 2)) 0))) ∈
        Uq.integralCoreForm k (CartanDatum.typeA 2) [0, 1, 0] ↔ sqrtCyclotomic 1 ∣ c := by
  have h := smul_posRootVector_mem_iff (k := k) CartanDatum.isLongestWord_typeA_two ⟨1, by simp⟩ c
  have h1 : sqrtQPochhammer ((CartanDatum.typeA 2).d ([0, 1, 0].get ⟨1, by simp⟩)) 1 =
      sqrtCyclotomic 1 := sqrtQPochhammer_one_one
  have h2 : Uq.posRootVector (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      (CartanDatum.typeA 2) [0, 1, 0] ⟨1, by simp⟩ = _ :=
    RootVectorSanity.rootVectorE_one_of_cartan_eq_neg_one (i := (0 : Fin 2)) (j := 1) _ _ _ _ _ _
      (by decide) (by decide) [0]
  rw [h1, h2] at h
  simpa [show (CartanDatum.typeA 2).d 0 = 1 from rfl] using h

/-- **Type `B₂`**, the word `[1, 0, 1, 0]` that begins with the long root `α_1`, `q_1 = q²`:
a multiple of `E_1` is in the form exactly when its coefficient is divisible by `s_1 s_2`, a root of
`q² - 1`. -/
theorem typeB_two_mem_iff [CharZero k] (c : CyclotomicSqrtExtension) :
    c • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice CartanDatum.typeB2) 1) ∈
        Uq.integralCoreForm k CartanDatum.typeB2 [1, 0, 1, 0] ↔
      sqrtCyclotomic 1 * sqrtCyclotomic 2 ∣ c := by
  have hw : CartanDatum.typeB2.IsLongestWord [1, 0, 1, 0] :=
    CartanDatum.RankTwo.isLongestWord_of_forall _ _
      (CartanDatum.RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)
  have h := smul_posRootVector_mem_iff (k := k) hw ⟨0, by simp⟩ c
  have h1 : sqrtQPochhammer (CartanDatum.typeB2.d ([1, 0, 1, 0].get ⟨0, by simp⟩)) 1 =
      sqrtCyclotomic 1 * sqrtCyclotomic 2 := sqrtQPochhammer_two_one
  rwa [h1, Uq.posRootVector, RootVectorSanity.rootVectorE_zero] at h

/-- Not a member in type `B₂`: `s_1 E_1` for the long root `α_1`. -/
theorem typeB_two_notMem :
    sqrtCyclotomic 1 • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice CartanDatum.typeB2) 1) ∉
      Uq.integralCoreForm ℚ CartanDatum.typeB2 [1, 0, 1, 0] := by
  rw [typeB_two_mem_iff]
  rintro ⟨c, hc⟩
  refine not_sqrtCyclotomic_dvd_one 2 ⟨c, ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero (qCyclotomic_ne_zero 1) (sqrtCyclotomic_sq 1) ?_)
  linear_combination hc

end Basis

section TypeAOne


/-- In type `A₁` the element `e((1, 0, 0), 0)` is `F K_α`. -/
theorem typeA_one_pbwDividedElement :
    Uq.pbwDividedElement k (CartanDatum.typeA 1) [0] (fun _ => 1, 0, 0) 0 =
      Uq.F (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        Uq.K (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
              (RootDatum.rootLattice (CartanDatum.typeA 1))
          (Finsupp.single 0 1) := by
  have hQ : HabiroLe.cartanQ k (CartanDatum.typeA 1).d 0 0 = 1 := by
    rw [HabiroLe.cartanQ_zero]
    rfl
  rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
    (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan]
  simp [hQ, dividedPowerB]

/-- Real example: `s_1 F K_α` is in the form of type `A₁`. -/
theorem sqrt_smul_mem :
    sqrtCyclotomic 1 • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
      (Uq.F (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        Uq.K (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
              (RootDatum.rootLattice (CartanDatum.typeA 1))
          (Finsupp.single 0 1))) ∈ Uq.integralCoreForm k (CartanDatum.typeA 1) [0] := by
  rw [← typeA_one_pbwDividedElement k]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h := smul_tmul_mem k (CartanDatum.typeA 1) [0] (fun _ => 1, 0, 0) 0
  simpa [hd, sqrtQPochhammer_zero, sqrtQPochhammer_one_one] using h

end TypeAOne

/-- `v` is not a root of unity. -/
theorem v_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) ^ n ≠ 1 := by
  simpa using Uq.pow_pow_ne_one_of_eq_X (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)
    rfl one_ne_zero n hn

section Containment

open AddMonoidAlgebra

/-- A product of the factors `1 - q ^ (c - i) K²` over the factors `1 - q ^ (i + 1)` is
`v ^ e K ^ n [K; c choose n]`. -/
theorem exists_kBinom_eq (c : ℤ) (n : ℕ) : ∃ e : ℤ,
    (∏ i ∈ Finset.range n, ((1 : AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) -
        single (Pi.single 0 2) ((RatFunc.X ^ 2) ^ (c - i)))) *
      single 0 (∏ i ∈ Finset.range n,
        (1 - (RatFunc.X : RatFunc k) ^ 2 * (RatFunc.X ^ 2) ^ i))⁻¹ =
      single (Pi.single 0 (n : ℤ)) (RatFunc.X ^ e) *
        kBinom (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) (single (Pi.single 0 1) 1)
          (single (Pi.single 0 (-1)) 1) c n := by
  induction n with
  | zero => exact ⟨0, by simp [kBinom, ← one_def]⟩
  | succ t ih =>
    obtain ⟨e, he⟩ := ih
    set v : RatFunc k := RatFunc.X
    have hv0 : v ≠ 0 := RatFunc.X_ne_zero
    set a : ℤ := c - t
    set b : ℤ := (t : ℤ) + 1
    refine ⟨e + (a - b), ?_⟩
    have hd := KBinomial.sub_inv_ne_zero (v_pow_ne_one k)
    have hb : (1 - v ^ 2 * (v ^ 2) ^ t) ≠ 0 := by
      rw [← pow_succ', ← pow_mul, sub_ne_zero]
      intro h
      exact v_pow_ne_one k (2 * (t + 1)) (by omega) (Units.ext (by simpa using h.symm))
    have hstep : single (Pi.single (0 : Fin 1) (1 : ℤ)) (v ^ (a - b)) *
        ((qInt (Units.mk0 v hv0) b)⁻¹ • kBracket (Units.mk0 v hv0)
          (single (Pi.single 0 1) (1 : RatFunc k)) (single (Pi.single 0 (-1)) 1) a) =
        ((1 : AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) -
            single (Pi.single 0 2) ((v ^ 2) ^ a)) *
          single 0 (1 - v ^ 2 * (v ^ 2) ^ t)⁻¹ := by
      have hs : ∀ x, (qInt (Units.mk0 v hv0) b)⁻¹ * ((v - v⁻¹)⁻¹ * x) =
          (v ^ b - v ^ (-b))⁻¹ * x := fun x => by
        rw [qInt_eq_div _ hd, zpow_neg, Units.val_mk0, ← mul_assoc, ← mul_inv,
          div_mul_cancel₀ _ (show v - v⁻¹ ≠ 0 from hd), ← zpow_neg]
      have hpow : v ^ b - v ^ (-b) = -(v ^ (-b)) * (1 - v ^ 2 * (v ^ 2) ^ t) := by
        have hsq : v ^ 2 * (v ^ 2) ^ t = v ^ b * v ^ b := by
          rw [← pow_succ', ← pow_mul, ← zpow_natCast, ← zpow_add₀ hv0]
          congr 1
          push_cast [b]
          ring
        rw [hsq]
        have : v ^ (-b) * v ^ b = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
        linear_combination (-(v ^ b)) * this
      simp only [kBracket, Units.val_mk0, hs, smul_sub, smul_single, mul_sub, sub_mul,
        single_mul_single, one_mul, smul_eq_mul, mul_one]
      rw [← Pi.single_add, ← Pi.single_add, show (1 : ℤ) + 1 = 2 from rfl, add_neg_cancel,
        Pi.single_zero, add_zero, hpow]
      have h2 : (v ^ 2) ^ a = v ^ a * v ^ a := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv0]
        congr 1
        omega
      have h3 : v ^ (a - b) * ((-(v ^ (-b)) * (1 - v ^ 2 * (v ^ 2) ^ t))⁻¹ * v ^ a) =
          -((v ^ 2) ^ a * (1 - v ^ 2 * (v ^ 2) ^ t)⁻¹) := by
        rw [h2, zpow_sub₀ hv0, zpow_neg]
        field_simp
      have h4 : v ^ (a - b) * ((-(v ^ (-b)) * (1 - v ^ 2 * (v ^ 2) ^ t))⁻¹ * v ^ (-a)) =
          -(1 - v ^ 2 * (v ^ 2) ^ t)⁻¹ := by
        rw [zpow_sub₀ hv0, zpow_neg, zpow_neg]
        field_simp
      rw [h3, h4, AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_neg]
      abel
    rw [Finset.prod_range_succ, Finset.prod_range_succ, kBinom, mul_inv,
      show single (0 : Fin 1 → ℤ) ((∏ i ∈ Finset.range t, (1 - v ^ 2 * (v ^ 2) ^ i))⁻¹ *
          (1 - v ^ 2 * (v ^ 2) ^ t)⁻¹) =
        single 0 (∏ i ∈ Finset.range t, (1 - v ^ 2 * (v ^ 2) ^ i))⁻¹ *
          single 0 (1 - v ^ 2 * (v ^ 2) ^ t)⁻¹ by rw [single_mul_single, add_zero],
      mul_mul_mul_comm, he, ← hstep, zpow_add₀ hv0, Nat.cast_succ, Pi.single_add,
      ← single_mul_single]
    ring

/-- In type `A₁` the elements `Q^ev(n)` are multiples `v ^ e K ^ j [K; c choose n]`. -/
theorem exists_cartanQEv_eq (n : Fin 1 → ℕ) : ∃ (e j c : ℤ),
    HabiroLe.cartanQEv k (CartanDatum.typeA 1).d n =
      single (Pi.single 0 j) (RatFunc.X ^ e) *
        kBinom (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) (single (Pi.single 0 1) 1)
          (single (Pi.single 0 (-1)) 1) c (n 0) := by
  set f : ℤ := ⌊((n 0 : ℚ) - 1) / 2⌋
  obtain ⟨e, he⟩ := exists_kBinom_eq k ((n 0 : ℤ) - 1 - f) (n 0)
  refine ⟨e, -(2 * ⌊(n 0 : ℚ) / 2⌋) + n 0, (n 0 : ℤ) - 1 - f, ?_⟩
  have hprod : ∏ i ∈ Finset.range (n 0), ((1 : AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) -
        single (Pi.single 0 2) ((RatFunc.X ^ 2) ^ (-f) * (RatFunc.X ^ 2) ^ i)) =
      ∏ i ∈ Finset.range (n 0), ((1 : AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) -
        single (Pi.single 0 2) ((RatFunc.X ^ 2) ^ ((n 0 : ℤ) - 1 - f - i))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← zpow_natCast _ (n 0 - 1 - i), ← zpow_add₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    congr 3
    rw [Finset.mem_range] at hi
    omega
  rw [HabiroLe.cartanQEv, Fin.prod_univ_one, show (CartanDatum.typeA 1).d 0 = 1 from rfl, mul_one,
    hprod, mul_assoc, he, ← mul_assoc, single_mul_single, one_mul, ← Pi.single_add]

/-- In type `A₁` the elements `e(n, δ)` lie in Lusztig's integral form `U_ℤ`. -/
theorem typeA_one_pbwDividedElement_mem (p : (Fin 1 → ℕ) × (Fin 1 → ℕ) × (Fin 1 → ℕ))
    (δ : Fin 1 → Fin 2) :
    Uq.pbwDividedElement k (CartanDatum.typeA 1) [0] p δ ∈
      Uq.lusztigFormOver (LaurentPolynomial ℤ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) := by
  set v : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set R := RootDatum.rootLattice (CartanDatum.typeA 1)
  have hd : v ^ (CartanDatum.typeA 1).d 0 = v := pow_one v
  have hK : ∀ μ, Uq.K (RatFunc k) v R μ ∈ Uq.lusztigFormOver (LaurentPolynomial ℤ) v R :=
    fun μ => Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  have hsingle : ∀ μ : Fin 1 → ℤ, Uq.ofLaurent (RatFunc k) v (CartanDatum.typeA 1) (single μ 1) =
      Uq.K (RatFunc k) v R ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).symm μ) := fun μ => by
    rw [Uq.ofLaurent, lift_single, one_smul]
    rfl
  have hQ : Uq.ofLaurent (RatFunc k) v (CartanDatum.typeA 1)
      (HabiroLe.cartanQ k (CartanDatum.typeA 1).d p.2.1 δ) ∈
        Uq.lusztigFormOver (LaurentPolynomial ℤ) v R := by
    rw [HabiroLe.cartanQ, Fin.prod_univ_one, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ?_ _)
    · obtain ⟨e, j, c, h⟩ := exists_cartanQEv_eq k p.2.1
      rw [h, map_mul, map_kBinom, hsingle, hsingle,
        show (single (Pi.single (0 : Fin 1) j) ((RatFunc.X : RatFunc k) ^ e) :
            AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) =
          (algebraMap (LaurentPolynomial ℤ) (RatFunc k) (LaurentPolynomial.T e)) •
            single (Pi.single (0 : Fin 1) j) (1 : RatFunc k) by
          rw [smul_single, smul_eq_mul, mul_one, algebraMap_T],
        map_smul, hsingle, algebraMap_smul]
      refine mul_mem (Subalgebra.smul_mem _ (hK _) _) ?_
      simp only [Finsupp.linearEquivFunOnFinite_symm_single]
      have := Uq.kBinom_mem_lusztigForm v R (LaurentPolynomial ℤ)
        ⟨LaurentPolynomial.T 1, (algebraMap_T k 1).trans (zpow_one _)⟩
        ⟨LaurentPolynomial.T (-1), (algebraMap_T k (-1)).trans (zpow_neg_one _)⟩ 0
        (by rw [hd]; exact v_pow_ne_one k) c (p.2.1 0)
      rw [hd] at this
      simpa [R, RootDatum.rootLattice, Finsupp.single_neg] using this
    · rw [hsingle]
      exact hK _
  rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
    (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan]
  refine mul_mem (mul_mem (mul_mem ?_ (hK _)) hQ) ?_
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨0, p.1 0, by rw [hd]⟩))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨0, p.2.2 0, by rw [hd]⟩))

/-- The form lies in `Ã ⊗ U_ℤ` in type `A₁`. -/
theorem typeA_one_le_integralForm :
    Uq.integralCoreForm k (CartanDatum.typeA 1) [0] ≤
      Submodule.span CyclotomicSqrtExtension
        ((fun u : Uq (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) =>
          (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ] u) ''
          SetLike.coe (Uq.lusztigFormOver (LaurentPolynomial ℤ) (k := RatFunc k)
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨p, δ⟩, rfl⟩
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, typeA_one_pbwDividedElement_mem k p δ, rfl⟩)

/-- In type `A₁` the product of the members `s_1 E` and `s_1 F K_α` is in the form: the
commutator term is a multiple of `s_1 Q(1)`. -/
theorem typeA_one_mul_mem :
    (sqrtCyclotomic 1 • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        Uq.E (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0)) *
      (sqrtCyclotomic 1 • ((1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
        (Uq.F (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
          Uq.K (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1)))) ∈
      Uq.integralCoreForm k (CartanDatum.typeA 1) [0] := by
  set v : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set R := RootDatum.rootLattice (CartanDatum.typeA 1)
  set K₁ := Uq.K (RatFunc k) v R (Finsupp.single 0 1)
  set E₀ := Uq.E (RatFunc k) v R 0
  set F₀ := Uq.F (RatFunc k) v R 0
  have hv : (v : RatFunc k) = RatFunc.X := rfl
  have hv0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hne : 1 - (RatFunc.X : RatFunc k) ^ 2 ≠ 0 := sub_ne_zero.2 fun h =>
    v_pow_ne_one k 2 two_ne_zero (Units.ext (by simpa using h.symm))
  have hne' : (RatFunc.X : RatFunc k) ^ 2 - 1 ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have hroot : R.root 0 = Finsupp.single 0 1 := rfl
  have hKE : K₁ * E₀ = ((RatFunc.X : RatFunc k) ^ 2) • (E₀ * K₁) := by
    have := Uq.K_root_mul_E v R 0
    rwa [hroot, hd, pow_one, hv, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at this
  have hEF : E₀ * F₀ - F₀ * E₀ = ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ •
      (K₁ - Uq.K (RatFunc k) v R (-Finsupp.single 0 1)) := by
    have := Uq.E_mul_F_sub' v R 0
    rwa [hroot, hd, pow_one] at this
  have hQ : Uq.pbwDividedElement k (CartanDatum.typeA 1) [0] (0, fun _ => 1, 0) 0 =
      (1 - (RatFunc.X : RatFunc k) ^ 2)⁻¹ • (1 - K₁ * K₁) := by
    rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
      (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan, HabiroLe.cartanQ,
      show (fun _ => 1 : Fin 1 → ℕ) = Pi.single 0 1 from funext fun i => by
        simp [Subsingleton.elim i 0], HabiroLe.cartanQEv_unit, hd, mul_one,
      show ((1 : AddMonoidAlgebra (RatFunc k) (Fin 1 → ℤ)) - single (Pi.single 0 2) 1) *
          single 0 (1 - (RatFunc.X : RatFunc k) ^ 2)⁻¹ =
        (1 - (RatFunc.X : RatFunc k) ^ 2)⁻¹ • (1 - single (Pi.single (0 : Fin 1) (1 : ℤ)) 1 *
          single (Pi.single (0 : Fin 1) (1 : ℤ)) 1) by
        rw [single_mul_single, one_mul, ← Pi.single_add, mul_comm, Algebra.smul_def]
        norm_num]
    simp [dividedPowerB, Uq.ofLaurent, lift_single, Uq.laurentMonomial, K₁, v, R, Uq.K_mul_K]
  have hFKE : Uq.pbwDividedElement k (CartanDatum.typeA 1) [0] (fun _ => 1, 0, fun _ => 1) 0 =
      F₀ * K₁ * E₀ := by
    have hQ0 : HabiroLe.cartanQ k (CartanDatum.typeA 1).d 0 0 = 1 := by
      rw [HabiroLe.cartanQ_zero]
      rfl
    rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
      (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan]
    simp [hQ0, dividedPowerB, F₀, K₁, E₀, v, R]
  -- the two terms, with the scalars in `A`
  have key : (LaurentPolynomial.qCyclotomic 1) • (E₀ * (F₀ * K₁)) =
      (LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) •
          ((LaurentPolynomial.qCyclotomic 1) • (F₀ * K₁ * E₀)) +
        ((LaurentPolynomial.qCyclotomic 1) * LaurentPolynomial.T 1) •
          ((1 - (RatFunc.X : RatFunc k) ^ 2)⁻¹ • (1 - K₁ * K₁)) := by
    have hs : ∀ (a : LaurentPolynomial ℤ) (u : Uq (RatFunc k) v R),
        a • u = algebraMap (LaurentPolynomial ℤ) (RatFunc k) a • u := fun a u =>
      (algebraMap_smul (RatFunc k) a u).symm
    have hq : algebraMap (LaurentPolynomial ℤ) (RatFunc k) (LaurentPolynomial.qCyclotomic 1) =
        RatFunc.X ^ 2 - 1 := by
      rw [LaurentPolynomial.qCyclotomic, PNat.one_coe, Polynomial.cyclotomic_one, map_sub,
        Polynomial.aeval_X, map_one, map_sub, map_one, algebraMap_T, zpow_ofNat]
    have hKK : Uq.K (RatFunc k) v R (-Finsupp.single 0 1) * K₁ = 1 := Uq.K_neg_mul_K _
    have hmove : F₀ * E₀ * K₁ = ((RatFunc.X : RatFunc k) ^ 2)⁻¹ • (F₀ * K₁ * E₀) := by
      rw [mul_assoc F₀ K₁, hKE, mul_smul_comm, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hv0),
        one_smul, mul_assoc]
    rw [hs, hs, hs, hs, hq, map_mul, hq, algebraMap_T, algebraMap_T, ← mul_assoc,
      show E₀ * F₀ = F₀ * E₀ + (E₀ * F₀ - F₀ * E₀) by abel, hEF, add_mul, smul_mul_assoc, sub_mul,
      hKK, hmove, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, zpow_one,
      zpow_neg, zpow_ofNat, ← neg_sub (K₁ * K₁) 1, smul_neg, ← neg_smul]
    congr 1
    · rw [mul_comm]
    · congr 1
      field_simp
      ring
  rw [smul_tmul', smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, ← sq,
    sqrtCyclotomic_sq, Algebra.algebraMap_eq_smul_one, smul_tmul, key, tmul_add, tmul_smul,
    tmul_smul, tmul_smul,
    ← algebraMap_smul CyclotomicSqrtExtension (LaurentPolynomial.T (-2)),
    ← algebraMap_smul CyclotomicSqrtExtension (LaurentPolynomial.qCyclotomic 1),
    ← algebraMap_smul CyclotomicSqrtExtension
      (LaurentPolynomial.qCyclotomic 1 * LaurentPolynomial.T 1),
    map_mul, ← sqrtCyclotomic_sq, ← hFKE, ← hQ]
  have hr : ∀ x y z : Fin 1 → ℕ,
      (∏ r : Fin [(0 : Fin 1)].length,
          sqrtQPochhammer ((CartanDatum.typeA 1).d ([(0 : Fin 1)].get r)) (x r)) *
          (∏ j, sqrtQPochhammer ((CartanDatum.typeA 1).d j) (y j)) *
        (∏ r : Fin [(0 : Fin 1)].length,
          sqrtQPochhammer ((CartanDatum.typeA 1).d ([(0 : Fin 1)].get r)) (z r)) =
      sqrtQPochhammer 1 (x 0) * sqrtQPochhammer 1 (y 0) * sqrtQPochhammer 1 (z 0) := fun x y z => by
    simp [hd]
  refine add_mem (Submodule.smul_mem _ _ ?_) ?_
  · have h := smul_tmul_mem k (CartanDatum.typeA 1) [0] (fun _ => 1, 0, fun _ => 1) 0
    rw [hr] at h
    simp only [Pi.zero_apply, sqrtQPochhammer_zero, sqrtQPochhammer_one_one, mul_one, ← sq] at h
    exact h
  · rw [sq, mul_assoc (sqrtCyclotomic 1), mul_comm (sqrtCyclotomic 1) _, ← smul_smul]
    refine Submodule.smul_mem _ _ ?_
    have h := smul_tmul_mem k (CartanDatum.typeA 1) [0] (0, fun _ => 1, 0) 0
    rw [hr] at h
    simp only [Pi.zero_apply, sqrtQPochhammer_zero, sqrtQPochhammer_one_one, mul_one, one_mul] at h
    exact h

end Containment

section NonMembers

/-! Over `ℚ`, in type `A₁` with the longest word, the three blocks of `n` each need their root:
none of `F K_α`, `Q(1)`, `E` is in the form. -/

/-- In type `A₁` a generator `e(n, δ)` with a root that is not a unit is not in the form. -/
theorem typeA_one_tmul_notMem {a m b : ℕ}
    (h : sqrtQPochhammer 1 a * sqrtQPochhammer 1 m * sqrtQPochhammer 1 b = sqrtCyclotomic 1) :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
      Uq.pbwDividedElement ℚ (CartanDatum.typeA 1) [0] (fun _ => a, fun _ => m, fun _ => b) 0 ∉
      Uq.integralCoreForm ℚ (CartanDatum.typeA 1) [0] := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [← one_smul CyclotomicSqrtExtension (1 ⊗ₜ[LaurentPolynomial ℤ] _),
    smul_tmul_mem_iff CartanDatum.isLongestWord_typeA_one]
  convert not_sqrtCyclotomic_dvd_one 1 using 2
  rw [← h]
  simp [hd]

/-- Non-member: `F K_α` is not in the form. -/
theorem tmul_notMem :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
      (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 *
        Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 1)) ∉
      Uq.integralCoreForm ℚ (CartanDatum.typeA 1) [0] := by
  rw [← typeA_one_pbwDividedElement ℚ]
  exact typeA_one_tmul_notMem (a := 1) (m := 0) (b := 0)
    (by simp [sqrtQPochhammer_zero, sqrtQPochhammer_one_one])

/-- Non-member: `E` is not in the form. -/
theorem tmul_E_notMem :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 ∉
      Uq.integralCoreForm ℚ (CartanDatum.typeA 1) [0] := by
  have he : Uq.pbwDividedElement ℚ (CartanDatum.typeA 1) [0] (fun _ => 0, 0, fun _ => 1) 0 =
      Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) 0 := by
    have hQ : HabiroLe.cartanQ ℚ (CartanDatum.typeA 1).d 0 0 = 1 := by
      rw [HabiroLe.cartanQ_zero]
      rfl
    rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
      (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan]
    simp [hQ, dividedPowerB]
  rw [← he]
  exact typeA_one_tmul_notMem (a := 0) (m := 0) (b := 1)
    (by simp [sqrtQPochhammer_zero, sqrtQPochhammer_one_one])

open AddMonoidAlgebra in
/-- Non-member: the Cartan element `Q(1) = (1 - K²) / (1 - q)` is not in the form. -/
theorem tmul_cartan_notMem :
    (1 : CyclotomicSqrtExtension) ⊗ₜ[LaurentPolynomial ℤ]
      Uq.ofLaurent (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (CartanDatum.typeA 1)
        ((1 - single (Pi.single 0 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ∉
      Uq.integralCoreForm ℚ (CartanDatum.typeA 1) [0] := by
  have he : Uq.pbwDividedElement ℚ (CartanDatum.typeA 1) [0]
        (fun _ => 0, fun _ => 1, fun _ => 0) 0 =
      Uq.ofLaurent (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (CartanDatum.typeA 1)
        ((1 - single (Pi.single 0 2) 1) * single 0 (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) := by
    rw [Uq.pbwDividedElement, (Uq.typeA_one_dividedMonomial _).1,
      (Uq.typeA_one_dividedMonomial _).2, Uq.typeA_one_pbwCartan, HabiroLe.cartanQ,
      show (fun _ => 1 : Fin 1 → ℕ) = Pi.single 0 1 from funext fun i => by
        simp [Subsingleton.elim i 0], HabiroLe.cartanQEv_unit,
      show (CartanDatum.typeA 1).d 0 = 1 from rfl]
    simp [dividedPowerB]
  rw [← he]
  exact typeA_one_tmul_notMem (a := 0) (m := 1) (b := 0)
    (by simp [sqrtQPochhammer_zero, sqrtQPochhammer_one_one])

end NonMembers

end IntegralCoreFormSanity

end QuantumGroup

end

import Canon.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule.GeneralizedLubinTateSanity

/-- `X_i(a) = a_i`. -/
theorem subst_X' {R τ σ : Type*} [CommRing R] (i : σ) (a : σ → MvPowerSeries τ R) :
    (X i : MvPowerSeries σ R).subst a = a i := by
  rw [← MvPolynomial.coe_X, subst_coe, MvPolynomial.aeval_X]

/-- `(X_i^n)(a) = a_i^n`. -/
theorem subst_X_pow {R τ σ : Type*} [CommRing R] (i : σ) (n : ℕ) (a : σ → MvPowerSeries τ R) :
    (X i ^ n : MvPowerSeries σ R).subst a = a i ^ n := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, subst_coe, map_pow, MvPolynomial.aeval_X]

/-- `G_a^m(a, b) = a + b`. -/
theorem subst₂_additive {B τ : Type*} [CommRing B] {m : ℕ} (a b : Fin m → MvPowerSeries τ B) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive B m).toFun a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) B) :
        MvPowerSeries (Fin 2 × Fin m) B) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst _ = _
  rw [e, subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- `(r X_i)(a) = r a_i`. -/
theorem subst_smul_X {B τ : Type*} [CommRing B] {m : ℕ} (r : B) (i : Fin m)
    (a : Fin m → MvPowerSeries τ B) : (r • X i : MvPowerSeries (Fin m) B).subst a = r • a i := by
  have e : (r • X i : MvPowerSeries (Fin m) B) =
      ((MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin m) B) :
        MvPowerSeries (Fin m) B) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, smul_eq_C_mul]
  rw [e, subst_coe]
  simp [MvPolynomial.aeval_X, smul_eq_C_mul]
  rfl

/-- The additive formal `A`-module `G_a^m`, `ρ(a)(X) = aX`. -/
def additiveModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    MvFormalAModule A B m where
  law := MvFormalGroup.additive B m
  comm := ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩
  smul a i := algebraMap A B a • X i
  constantCoeff_smul a i := by simp
  smul_map_add a := by
    rw [subst₂_additive]
    funext i
    simp only [subst_smul_X, Pi.add_apply]
    exact smul_add _ _ _
  smul_add a b := by
    rw [subst₂_additive]
    funext i
    simp [add_smul]
  smul_mul a b := by
    funext i
    rw [subst_smul_X, smul_smul, map_mul]
  smul_one := by funext i; simp
  coeff_smul a i j := by
    rw [MvPowerSeries.coeff_smul, coeff_X]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' ↦ h ((Finsupp.single_left_inj one_ne_zero).mp h').symm), if_neg h,
        mul_zero]

/-- The zero-dimensional formal `A`-module. -/
def zeroDim (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] : MvFormalAModule A B 0 where
  law := MvFormalGroup.additive B 0
  comm := ⟨funext fun i ↦ i.elim0⟩
  smul _ := fun i ↦ i.elim0
  constantCoeff_smul _ i := i.elim0
  smul_map_add _ := funext fun i ↦ i.elim0
  smul_add _ _ := funext fun i ↦ i.elim0
  smul_mul _ _ := funext fun i ↦ i.elim0
  smul_one := funext fun i ↦ i.elim0
  coeff_smul _ i := i.elim0

/-- `ε p = a` when `a` is the unique solution of `p`. -/
theorem epsilon_eq {α : Type*} [Nonempty α] {p : α → Prop} (a : α) (ha : p a)
    (huniq : ∀ b, p b → b = a) : Classical.epsilon p = a :=
  huniq _ (Classical.epsilon_spec ⟨a, ha⟩)

/-- Characterisation: `ℱ(X) = X^q` has no linear term (`Lie(ℱ) = 0`) when `q ≥ 2`. -/
theorem coeff_single_one_frobeniusSeries {R : Type*} [CommRing R] {q m : ℕ} (hq : 2 ≤ q)
    (i j : Fin m) : coeff (Finsupp.single j 1) (frobeniusSeries R q m i) = 0 := by
  change coeff _ (X i ^ q : MvPowerSeries (Fin m) R) = 0
  rw [coeff_X_pow, if_neg]
  intro h
  rcases (Finsupp.single_eq_single_iff _ _ _ _).mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

/-- Over `𝔽_3`, `ℱ(X) = X^3` is a homomorphism `𝔾_a → 𝔾_a`:
`ℱ(X + Y) = ℱ(X) + ℱ(Y)`. -/
theorem frobeniusSeries_additive :
    (frobeniusSeries (ZMod 3) 3 1 0).subst (MvFormalGroup.additive (ZMod 3) 1).toFun =
      MvFormalGroup.subst₂ (MvFormalGroup.additive (ZMod 3) 1).toFun
        (fun j ↦ (frobeniusSeries (ZMod 3) 3 1 j).subst
          fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin 1) (ZMod 3)))
        (fun j ↦ (frobeniusSeries (ZMod 3) 3 1 j).subst
          fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin 1) (ZMod 3))) 0 := by
  have : CharP (MvPowerSeries (Fin 2 × Fin 1) (ZMod 3)) 3 :=
    charP_of_injective_ringHom (f := C) C_injective 3
  rw [subst₂_additive]
  simp only [frobeniusSeries, subst_X_pow, Pi.add_apply, MvFormalGroup.additive]
  exact add_pow_char _ _ _

/-- Characterisation: `𝒱(X_i^q) = X_i` (so `[π] = X^q` has `𝒱 = X`), `q ≥ 1`. -/
theorem verschiebungSeries_X_pow {R : Type*} [CommRing R] {m q : ℕ} (hq : 1 ≤ q) (i : Fin m) :
    verschiebungSeries q (X i ^ q : MvPowerSeries (Fin m) R) = X i := by
  ext n
  change coeff (q • n) (X i ^ q : MvPowerSeries (Fin m) R) = coeff n (X i)
  rw [coeff_X_pow, coeff_X]
  by_cases h : n = Finsupp.single i 1
  · subst h
    rw [if_pos (by rw [Finsupp.smul_single, smul_eq_mul, mul_one]), if_pos rfl]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    ext k
    have hk := DFunLike.congr_fun h' k
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hk ⊢
    split_ifs at hk ⊢
    · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by rw [mul_one]; exact hk)
    · exact (mul_eq_zero.mp hk).resolve_left (by omega)

/-- Non-instance: a linear series `c X_i` has no part in `X^q`, so `𝒱(c X_i) = 0` for `q ≥ 2`. -/
theorem verschiebungSeries_smul_X {R : Type*} [CommRing R] {m q : ℕ} (hq : 2 ≤ q) (c : R)
    (i : Fin m) : verschiebungSeries q (c • X i : MvPowerSeries (Fin m) R) = 0 := by
  ext n
  change coeff (q • n) (c • X i : MvPowerSeries (Fin m) R) = coeff n 0
  rw [MvPowerSeries.coeff_smul, coeff_X, map_zero, if_neg, mul_zero]
  intro h
  have hi := DFunLike.congr_fun h i
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hi
  have := Nat.le_of_dvd one_pos ⟨n i, hi.symm⟩
  omega

/-- Degenerate case `q = 1`: `𝒱 = [π]`; on `𝔾_a` over `ℤ`, `𝒱 = 2X` for `π = 2`. -/
theorem verschiebung_additive_one :
    (additiveModule ℤ ℤ 1).verschiebung 2 1 0 = (2 : ℤ) • X 0 := by
  ext n
  change coeff (1 • n) (algebraMap ℤ ℤ 2 • X 0 : MvPowerSeries (Fin 1) ℤ) = _
  rw [one_smul]
  rfl

/-- Computation: on `𝔾_a` over `ℤ` (`[2] = 2X`, no `X^2`-part), `𝒱 = 0` at `q = 2`. -/
theorem verschiebung_additive_two : (additiveModule ℤ ℤ 1).verschiebung 2 2 0 = 0 :=
  verschiebungSeries_smul_X le_rfl _ _

/-- `𝔽_3` over itself, `π = 0`, `q = 3`, `σ = id` (`b^3 = b`). -/
def setting3 : LubinTateSetting (ZMod 3) 0 3 (ZMod 3) where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by
    rw [IsLocalRing.maximalIdeal_eq_bot, map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  sub_pow_mem b := by
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, AlgHom.id_apply,
      ZMod.pow_card, sub_self]

/-- Instance: `(𝔽_3, π = 0, q = 3, σ = id)` is a generalized Lubin–Tate setting. -/
theorem nonempty_setting3 : Nonempty (LubinTateSetting (ZMod 3) 0 3 (ZMod 3)) := ⟨setting3⟩

/-- Non-instance: over `𝔽_3` with `π = 0`, `q = 2` admits no `σ`: `σ(2) = 2 ≠ 2^2`. -/
theorem isEmpty_setting_q_two : IsEmpty (LubinTateSetting (ZMod 3) 0 2 (ZMod 3)) :=
  ⟨fun S ↦ by
    have h := S.sub_pow_mem 2
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, map_ofNat] at h
    exact absurd h (by decide)⟩

/-- Non-instance: `π = 1` fails, the maximal ideal `0` of `𝔽_3` is not `1 · 𝔽_3`. -/
theorem isEmpty_setting_pi_one : IsEmpty (LubinTateSetting (ZMod 3) 1 3 (ZMod 3)) :=
  ⟨fun S ↦ by
    have h := S.maximalIdeal_eq
    rw [IsLocalRing.maximalIdeal_eq_bot, map_one, Ideal.span_singleton_one] at h
    exact bot_ne_top h⟩

/-- Characterisation: the coordinates of `η(x)` are `D σ(x)` (column convention of `D`). -/
theorem repr_semilinear {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M] {h : ℕ}
    {σ : B →+* B} (e : Module.Basis (Fin h) B M) (η : M →ₛₗ[σ] M) (x : M) (i : Fin h) :
    e.repr (η x) i = ∑ j, semilinearMatrix e η i j * σ (e.repr x j) := by
  conv_lhs => rw [← e.sum_repr x]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- `σ = id` in `setting3`. -/
theorem setting3_σ (c : ZMod 3) : (setting3.σ : ZMod 3 →+* ZMod 3) c = c := rfl

/-- The shift `e_0 ↦ e_1`, `e_1 ↦ 0` on `𝔽_3^2`. -/
def shift3 : (Fin 2 → ZMod 3) →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] (Fin 2 → ZMod 3) where
  toFun v := ![0, v 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [setting3_σ]

/-- Computation: `D(shift)` has `D_{10} = 1` (coordinate `1` of `η(e_0)`), `D_{01} = 0`. -/
theorem semilinearMatrix_shift3 (i j : Fin 2) :
    semilinearMatrix (Pi.basisFun (ZMod 3) (Fin 2)) shift3 i j =
      if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [semilinearMatrix, shift3]

variable {A B : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [CommRing B]
  [Algebra A B] {h : ℕ}

/-- Characterisation: `a_1 = π⁻¹ D`. -/
theorem lubinTateLogCoeff_one (π : A) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLogCoeff K π σ D 1 =
      ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) • D.map (· ⊗ₜ[A] (1 : K)) := by
  have e : lubinTateLogCoeff K π σ D 1 = ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) •
      (D.map (· ⊗ₜ[A] (1 : K)) * (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)).map
        (Algebra.TensorProduct.map σ (AlgHom.id A K))) := rfl
  rw [e, Matrix.map_one _ (map_zero _) (map_one _), mul_one]

/-- Characterisation: `a_2 = π⁻² D σ(D)` (`σ` applied to the entries of the second factor). -/
theorem lubinTateLogCoeff_two (π : A) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLogCoeff K π σ D 2 = ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) ^ 2 •
      (D.map (· ⊗ₜ[A] (1 : K)) * (D.map σ).map (· ⊗ₜ[A] (1 : K))) := by
  have e : lubinTateLogCoeff K π σ D 2 = ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) •
      (D.map (· ⊗ₜ[A] (1 : K)) * (lubinTateLogCoeff K π σ D 1).map
        (Algebra.TensorProduct.map σ (AlgHom.id A K))) := rfl
  have hD : (((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) • D.map (· ⊗ₜ[A] (1 : K))).map
      (Algebra.TensorProduct.map σ (AlgHom.id A K)) =
        ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) • (D.map σ).map (· ⊗ₜ[A] (1 : K)) := by
    ext i j
    simp [Algebra.TensorProduct.map_tmul]
  rw [e, lubinTateLogCoeff_one, hD, Matrix.mul_smul, smul_smul, sq]

/-- The coefficient of `X_j^{q^k}` in `g_i` is `(a_k)_{ij}` (`q ≥ 2`). -/
theorem coeff_lubinTateLog (π : A) {q : ℕ} (hq : 2 ≤ q) (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (i j : Fin h) (k : ℕ) :
    coeff (Finsupp.single j (q ^ k)) (lubinTateLog K π q σ D i) =
      lubinTateLogCoeff K π σ D k i j := by
  change (∑ l : Fin h, _) = _
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same, Nat.log_pow (by omega), if_pos rfl]
  · intro l _ hl
    rw [if_neg]
    intro hc
    rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hc with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hl h1.symm
    · exact pow_ne_zero _ (by omega) h2
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Characterisation: `g(X) ≡ X` modulo degree `2`. -/
theorem coeff_single_one_lubinTateLog (π : A) {q : ℕ} (hq : 2 ≤ q) (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (i j : Fin h) :
    coeff (Finsupp.single j 1) (lubinTateLog K π q σ D i) = if i = j then 1 else 0 := by
  rw [← pow_zero q, coeff_lubinTateLog K π hq]
  exact Matrix.one_apply

/-- Characterisation: the coefficient of `X_j^q` in `g_i` is `π⁻¹ D_{ij}`, i.e.
`g(X) = X + π⁻¹ D X^q + ⋯`. -/
theorem coeff_single_q_lubinTateLog (π : A) {q : ℕ} (hq : 2 ≤ q) (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (i j : Fin h) :
    coeff (Finsupp.single j q) (lubinTateLog K π q σ D i) =
      ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) * (D i j ⊗ₜ[A] (1 : K)) := by
  have e := coeff_lubinTateLog K π hq σ D i j 1
  rw [pow_one] at e
  rw [e, lubinTateLogCoeff_one]
  rfl

/-- If `a_k = 0` for `k ≥ 2`, then `g(X) = a_0 X + a_1 X^q`. -/
theorem lubinTateLog_eq_of_coeff (π : A) {q : ℕ} (hq : 2 ≤ q) (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (hD : ∀ k, lubinTateLogCoeff K π σ D (k + 2) = 0)
    (i : Fin h) :
    lubinTateLog K π q σ D i = ∑ j, (C (lubinTateLogCoeff K π σ D 0 i j) * X j +
      C (lubinTateLogCoeff K π σ D 1 i j) * X j ^ q) := by
  ext n
  rw [map_sum]
  change (∑ l : Fin h, _) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  have hq1 : (1 : ℕ) ≠ q := by omega
  by_cases h1 : n = Finsupp.single j 1
  · subst h1
    rw [Finsupp.single_eq_same, Nat.log_one_right, pow_zero, if_pos rfl, if_pos rfl,
      if_neg fun h ↦ hq1 ((Finsupp.single_injective j) h)]
    ring
  by_cases h2 : n = Finsupp.single j q
  · subst h2
    have hl : Nat.log q q = 1 := by simpa using Nat.log_pow (b := q) (by omega) 1
    rw [Finsupp.single_eq_same, hl, pow_one, if_pos rfl,
      if_pos rfl, if_neg fun h ↦ hq1 ((Finsupp.single_injective j) h).symm]
    ring
  rw [if_neg h1, if_neg h2, mul_zero, mul_zero, add_zero]
  split_ifs with h
  · rcases hk : Nat.log q (n j) with _ | _ | k
    · rw [hk, pow_zero] at h
      exact absurd h h1
    · rw [hk, pow_one] at h
      exact absurd h h2
    · rw [hD k, Matrix.zero_apply]
  · rfl

/-- Degenerate case `π = 0` over `𝔽_3` (`π⁻¹ = 0`): `g(M, η) = X` for every `σ`, `D`. -/
theorem lubinTateLog_zmod3 (σ : ZMod 3 →ₐ[ZMod 3] ZMod 3) (D : Matrix (Fin h) (Fin h) (ZMod 3))
    (i : Fin h) : lubinTateLog (ZMod 3) (0 : ZMod 3) 3 σ D i = X i := by
  have hzero : ∀ k, lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (k + 1) = 0 := fun k ↦ by
    show ((1 : ZMod 3) ⊗ₜ[ZMod 3] (algebraMap (ZMod 3) (ZMod 3) 0)⁻¹) • _ = _
    rw [map_zero, inv_zero, TensorProduct.tmul_zero]
    ext a b
    simp
  ext n
  change (∑ l : Fin h, _) = _
  have key : ∀ l, (if n = Finsupp.single l (3 ^ Nat.log 3 (n l)) then
      lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (Nat.log 3 (n l)) i l else 0) =
      if n = Finsupp.single l 1 then (1 : Matrix (Fin h) (Fin h) _) i l else 0 := by
    intro l
    rcases hk : Nat.log 3 (n l) with _ | k
    · rw [pow_zero]; rfl
    · rw [hzero k, Matrix.zero_apply, ite_self, if_neg]
      rintro rfl
      simp at hk
  simp only [key]
  rw [coeff_X, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq]
  · intro l _ hl
    rw [Matrix.one_apply_ne (Ne.symm hl), ite_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `G(M, η)` over `𝔽_3` with `π = 0` (one-dimensional): `𝔾_a` with `ρ(a)(X) = aX`. -/
def additiveLT (η : ZMod 3 →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] ZMod 3) :
    GeneralizedLubinTate (ZMod 3) setting3 (Module.Basis.singleton (Fin 1) (ZMod 3)) η where
  toMvFormalAModule := additiveModule (ZMod 3) (ZMod 3) 1
  log_law i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (X (0, i) + X (1, i)) = _
    rw [map_add, map_X, map_X]
  log_smul a i := by
    simp only [lubinTateLog_zmod3, subst_X']
    show MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i) = _
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_X,
      Algebra.TensorProduct.algebraMap_apply]
    rfl

/-- Instance: over `𝔽_3` with `π = 0`, `G(𝔽_3, η)` exists for every `η` (it is `𝔾_a`). -/
theorem nonempty_generalizedLubinTate_zmod3
    (η : ZMod 3 →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] ZMod 3) :
    Nonempty (GeneralizedLubinTate (ZMod 3) setting3
      (Module.Basis.singleton (Fin 1) (ZMod 3)) η) :=
  ⟨{ toMvFormalAModule := additiveModule (ZMod 3) (ZMod 3) 1
     log_law := fun i ↦ by
       simp only [lubinTateLog_zmod3, subst_X']
       show MvPowerSeries.map _ (X (0, i) + X (1, i)) = _
       rw [map_add, map_X, map_X]
     log_smul := fun a i ↦ by
       simp only [lubinTateLog_zmod3, subst_X']
       show MvPowerSeries.map _ (algebraMap (ZMod 3) (ZMod 3) a • X i) = _
       rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_X,
         Algebra.TensorProduct.algebraMap_apply]
       rfl }⟩

/-- Degenerate witness: `G(𝔽_3, 0)` over `𝔽_3` with `π = 0` and `η = 0` (`g = X`, it is `𝔾_a`).
The fields are jointly satisfiable; `π = 0` is no uniformiser, so this is not a model. -/
def additiveLTZero :
    GeneralizedLubinTate (ZMod 3) setting3 (Module.Basis.singleton (Fin 1) (ZMod 3)) 0 :=
  additiveLT 0

/-- Degenerate case `M = 0` (`h = 0`): `G(0, η)` is the zero-dimensional formal `A`-module. -/
theorem nonempty_generalizedLubinTate_zero [IsDomain A] [IsFractionRing A K] {M : Type*}
    [AddCommGroup M] [Module B M] {π : A} {q : ℕ} [IsLocalRing B] [Module.IsTorsionFree A B]
    (S : LubinTateSetting A π q B)
    (e : Module.Basis (Fin 0) B M) (η : M →ₛₗ[(S.σ : B →+* B)] M) :
    Nonempty (GeneralizedLubinTate K S e η) :=
  ⟨{ toMvFormalAModule := zeroDim A B, log_law := fun i ↦ i.elim0, log_smul := fun _ i ↦ i.elim0 }⟩

/-- The curve `t^n` in `𝔾_a` over `𝔽_3`. -/
def powCurve (n : ℕ) (hn : 0 < n) : (MvFormalGroup.additive (ZMod 3) 1).Curve :=
  ⟨fun _ ↦ PowerSeries.X ^ n, fun _ ↦ by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hn.ne']⟩

/-- Computation: on `𝔾_a` over `𝔽_3`, `γ(t) = t` has ghost components `x_0 = 1`, `x_1 = 0`. -/
theorem ghost_powCurve_one :
    (additiveLT 0).ghost (powCurve 1 one_pos) 0 0 = 1 ∧
      (additiveLT 0).ghost (powCurve 1 one_pos) 1 0 = 0 := by
  simp only [GeneralizedLubinTate.ghost, lubinTateLog_zmod3, subst_X', PowerSeries.coeff_map,
    powCurve, PowerSeries.coeff_X_pow]
  constructor <;> simp [← Algebra.TensorProduct.one_def]

/-- Computation: on `𝔾_a` over `𝔽_3`, `γ(t) = t^3` has ghost components `x_0 = 0`, `x_1 = 1`. -/
theorem ghost_powCurve_three :
    (additiveLT 0).ghost (powCurve 3 (by norm_num)) 0 0 = 0 ∧
      (additiveLT 0).ghost (powCurve 3 (by norm_num)) 1 0 = 1 := by
  simp only [GeneralizedLubinTate.ghost, lubinTateLog_zmod3, subst_X', PowerSeries.coeff_map,
    powCurve, PowerSeries.coeff_X_pow]
  constructor <;> simp [← Algebra.TensorProduct.one_def]

/-- `1 ⊗ 1/2 ∈ ℤ_2 ⊗_{ℤ_2} ℚ_2`. -/
def halfTwo : ℤ_[2] ⊗[ℤ_[2]] ℚ_[2] :=
  (1 : ℤ_[2]) ⊗ₜ[ℤ_[2]] (algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]))⁻¹

section witt

variable (S : LubinTateSetting ℤ_[2] ((2 : ℕ) : ℤ_[2]) 2 ℤ_[2])
  {η : (Fin 2 → ℤ_[2]) →ₛₗ[(S.σ : ℤ_[2] →+* ℤ_[2])] (Fin 2 → ℤ_[2])}

/-- The shift `η e_0 = e_1`, `η e_1 = 0` has `D_{10} = 1` and zeros elsewhere. -/
theorem semilinearMatrix_shiftTwo (hη : ∀ x, η x = ![0, x 0]) (i j : Fin 2) :
    semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) η i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [semilinearMatrix, hη]

/-- For the shift over `ℤ_2` (`π = q = 2`), `g(X) = (X_0, X_1 + X_0²/2)`. -/
theorem lubinTateLog_shiftTwo (hη : ∀ x, η x = ![0, x 0]) :
    lubinTateLog ℚ_[2] ((2 : ℕ) : ℤ_[2]) 2 S.σ (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) η) =
      ![X 0, X 1 + C halfTwo * X 0 ^ 2] := by
  have hD : ∀ k, lubinTateLogCoeff ℚ_[2] ((2 : ℕ) : ℤ_[2]) S.σ
      (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) η) (k + 2) = 0 := by
    intro k
    induction k with
    | zero =>
      rw [lubinTateLogCoeff_two ℚ_[2]]
      have h0 : (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) η).map (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) *
          ((semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) η).map S.σ).map
            (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, semilinearMatrix_shiftTwo S hη]
      rw [h0, smul_zero]
    | succ k ih =>
      rw [lubinTateLogCoeff, ih, Matrix.map_zero _ (map_zero _), mul_zero, smul_zero]
  funext i
  rw [lubinTateLog_eq_of_coeff ℚ_[2] _ le_rfl _ _ hD, Fin.sum_univ_two, lubinTateLogCoeff_one ℚ_[2]]
  fin_cases i <;> simp [lubinTateLogCoeff, Matrix.one_apply, semilinearMatrix_shiftTwo S hη,
    halfTwo, ← Algebra.TensorProduct.one_def]
  ring

/-- `(X_1 + c X_0²)(a) = a_1 + c a_0²`. -/
theorem subst_X_one_add_C_mul_X_zero_sq {R τ : Type*} [CommRing R] (c : R)
    (a : Fin 2 → MvPowerSeries τ R) :
    (X 1 + C c * X 0 ^ 2 : MvPowerSeries (Fin 2) R).subst a = a 1 + C c * a 0 ^ 2 := by
  have e : (X 1 + C c * X 0 ^ 2 : MvPowerSeries (Fin 2) R) =
      ((MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 2) R) : MvPowerSeries _ _) := by
    simp
  rw [e, subst_coe]
  simp [MvPowerSeries.algebraMap_apply]

/-- Computation at the witness datum: for `G(ℤ_2², η)` (`π = q = 2`, `K = ℚ_2`, `η` the shift,
`g = (X_0, X_1 + X_0²/2)`), the curve `γ(t) = (t, 0)` has ghost components `x_0 = (1, 0)` and
`x_1 = (0, 1 ⊗ 1/2)`. -/
theorem ghost_shiftTwo (hη : ∀ x, η x = ![0, x 0])
    (G : GeneralizedLubinTate ℚ_[2] S (Pi.basisFun ℤ_[2] (Fin 2)) η) (γ : G.law.Curve)
    (hγ : γ.toFun = ![PowerSeries.X, 0]) :
    G.ghost γ 0 = ![1, 0] ∧ G.ghost γ 1 = ![0, halfTwo] := by
  unfold GeneralizedLubinTate.ghost
  rw [lubinTateLog_shiftTwo S hη, hγ]
  have h0 : ∀ n, PowerSeries.coeff n
      ((X 0 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])).subst fun k ↦
        PowerSeries.map Algebra.TensorProduct.includeLeftRingHom
          (![PowerSeries.X, 0] k : PowerSeries ℤ_[2])) = if n = 1 then 1 else 0 := fun n ↦ by
    rw [subst_X']
    simp [PowerSeries.coeff_X]
  have h1 : ∀ n, PowerSeries.coeff n
      ((X 1 + C halfTwo * X 0 ^ 2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])).subst fun k ↦
        PowerSeries.map Algebra.TensorProduct.includeLeftRingHom
          (![PowerSeries.X, 0] k : PowerSeries ℤ_[2])) = if n = 2 then halfTwo else 0 :=
    fun n ↦ by
    rw [subst_X_one_add_C_mul_X_zero_sq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, map_zero,
      zero_add, PowerSeries.map_X]
    rw [show (C halfTwo : MvPowerSeries Unit (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) =
      PowerSeries.C halfTwo from rfl,
      PowerSeries.coeff_C_mul_X_pow]
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩ <;> fin_cases j
  · exact (h0 1).trans (if_pos rfl)
  · exact (h1 1).trans (if_neg (by norm_num))
  · exact (h0 2).trans (if_neg (by norm_num))
  · exact (h1 2).trans (if_pos rfl)

/-- `2 · (1 ⊗ 1/2) = 1`. -/
theorem two_mul_halfTwo : (2 : ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]) * halfTwo = 1 := by
  have e : halfTwo = Algebra.TensorProduct.includeRight
      ((algebraMap ℤ_[2] ℚ_[2] ((2 : ℕ) : ℤ_[2]))⁻¹) := rfl
  rw [e, ← map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ_[2]) (A := ℤ_[2])
    (B := ℚ_[2])) 2, ← map_mul, Nat.cast_ofNat, map_ofNat, mul_inv_cancel₀ (by norm_num),
    map_one]

/-- Exclusion at the witness datum `G(ℤ_2², η)` (`π = q = 2`, `K = ℚ_2`, `η` the shift,
`g = (X_0, X_1 + X_0²/2)`): `g(G(X, Y)) = g(X) + g(Y)` forces the second component of every
`G` to be the Witt law `X_1 + Y_1 - X_0 Y_0` (read back along the injective `ℤ_2 → ℤ_2 ⊗ ℚ_2`). -/
theorem law_one_shiftTwo (hη : ∀ x, η x = ![0, x 0])
    (G : GeneralizedLubinTate ℚ_[2] S (Pi.basisFun ℤ_[2] (Fin 2)) η) :
    G.law.toFun 1 = X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0) := by
  have h0 := G.log_law 0
  have h1 := G.log_law 1
  rw [lubinTateLog_shiftTwo S hη] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, subst_X',
    subst_X_one_add_C_mul_X_zero_sq] at h0 h1
  have h2 : (2 : MvPowerSeries (Fin 2 × Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) * C halfTwo = 1 := by
    rw [← map_ofNat C 2, ← map_mul, two_mul_halfTwo, map_one]
  have key : MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        ℤ_[2] →+* ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]) (G.law.toFun 1) =
      MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        ℤ_[2] →+* ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]) (X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0)) := by
    rw [map_sub, map_add, map_mul, map_X, map_X, map_X, map_X]
    linear_combination h1 - C halfTwo * (MvPowerSeries.map
      Algebra.TensorProduct.includeLeftRingHom (G.law.toFun 0) + X (0, 0) + X (1, 0)) * h0 -
      X (0, 0) * X (1, 0) * h2
  ext n
  have hn := congrArg (coeff n) key
  rw [coeff_map, coeff_map] at hn
  have h5 := congrArg (Algebra.TensorProduct.lid ℤ_[2] ℚ_[2]) hn
  simp only [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one] at h5
  exact IsFractionRing.injective ℤ_[2] ℚ_[2] h5

/-- Non-instance at the witness datum: the additive law is no `G(ℤ_2², η)`, the second component
of every `G` differs from `X_1 + Y_1`. -/
theorem law_one_ne_additive_shiftTwo (hη : ∀ x, η x = ![0, x 0])
    (G : GeneralizedLubinTate ℚ_[2] S (Pi.basisFun ℤ_[2] (Fin 2)) η) :
    G.law.toFun 1 ≠ X (0, 1) + X (1, 1) := by
  intro h
  have e := congrArg (coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1))
    ((law_one_shiftTwo S hη G).symm.trans h)
  rw [map_sub, map_add] at e
  have e' : coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1)
      (X (0, 0) * X (1, 0) : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2]) = 0 := by
    linear_combination -e
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial_same, one_mul] at e'
  exact one_ne_zero e'

end witt

variable {M : Type*} [AddCommGroup M] [Module B M]

/-- Degenerate case `i = 0`: `x_0 = x ∈ M` (coordinates of `x`). -/
theorem canonicalGhost_zero (π : A) {σ : B →+* B} (e : Module.Basis (Fin h) B M)
    (η : M →ₛₗ[σ] M) (x : M) (j : Fin h) :
    canonicalGhost K π e η x 0 j = e.repr x j ⊗ₜ[A] (1 : K) := by
  simp [canonicalGhost]

/-- Characterisation (`β₀(ηx) = F_π β₀(x)` on ghost components): `π^{-i} η^i(ηx)` is `π` times
`π^{-(i+1)} η^{i+1}(x)`. -/
theorem canonicalGhost_map (π : A) (hπ : algebraMap A K π ≠ 0) {σ : B →+* B}
    (e : Module.Basis (Fin h) B M) (η : M →ₛₗ[σ] M) (x : M) (i : ℕ) (j : Fin h) :
    canonicalGhost K π e η (η x) i j =
      ((1 : B) ⊗ₜ[A] algebraMap A K π) * canonicalGhost K π e η x (i + 1) j := by
  have hu : ((1 : B) ⊗ₜ[A] algebraMap A K π) * ((1 : B) ⊗ₜ[A] (algebraMap A K π)⁻¹) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_inv_cancel₀ hπ,
      Algebra.TensorProduct.one_def]
  simp only [canonicalGhost, Function.iterate_succ_apply, pow_succ']
  rw [← mul_assoc, ← mul_assoc, hu, one_mul]

variable [IsDomain A] [IsFractionRing A K] {π : A} {q : ℕ} [IsLocalRing B]
  [Module.IsTorsionFree A B] {S : LubinTateSetting A π q B} {e : Module.Basis (Fin h) B M}
  {η : M →ₛₗ[(S.σ : B →+* B)] M}

/-- Characterisation: whenever a q-typical curve with ghost components `π^{-i} η^i(x)` exists,
`β₀(x)` is q-typical with those ghost components. -/
theorem canonicalCurve_spec (G : GeneralizedLubinTate K S e η) (hq : 2 ≤ q) (x : M)
    (hx : ∃ γ, γ ∈ G.toMvFormalAModule.qTypicalCurves K π hq ∧
      G.ghost γ = canonicalGhost K π e η x) :
    G.canonicalCurve hq x ∈ G.toMvFormalAModule.qTypicalCurves K π hq ∧
      G.ghost (G.canonicalCurve hq x) = canonicalGhost K π e η x :=
  Classical.epsilon_spec hx

/-- Characterisation: `β₀(ηx)` and `β₀(x)` satisfy `x'_i = π x_{i+1}` on ghost components (the
ghost form of `β₀(ηx) = F_π β₀(x)`), when both curves exist. -/
theorem ghost_canonicalCurve_map (G : GeneralizedLubinTate K S e η) (hq : 2 ≤ q)
    (hπ : algebraMap A K π ≠ 0) (x : M)
    (hx : ∃ γ, γ ∈ G.toMvFormalAModule.qTypicalCurves K π hq ∧
      G.ghost γ = canonicalGhost K π e η x)
    (hηx : ∃ γ, γ ∈ G.toMvFormalAModule.qTypicalCurves K π hq ∧
      G.ghost γ = canonicalGhost K π e η (η x)) (i : ℕ) (j : Fin h) :
    G.ghost (G.canonicalCurve hq (η x)) i j =
      ((1 : B) ⊗ₜ[A] algebraMap A K π) * G.ghost (G.canonicalCurve hq x) (i + 1) j := by
  rw [(canonicalCurve_spec K G hq _ hηx).2, (canonicalCurve_spec K G hq _ hx).2,
    canonicalGhost_map K π hπ]

/-- Computation (a concrete `β₀(x)`): on `G(𝔽_3, η) = 𝔾_a` over `𝔽_3` (`π = 0`, `g = X`), whenever
`β₀(x)` exists its `t`-coefficient is `x` (its ghost component `x_0 = x` read through `g = X`). -/
theorem coeff_one_canonicalCurve_additiveLT
    (η : ZMod 3 →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] ZMod 3) (x : ZMod 3)
    (hx : ∃ γ,
      γ ∈ (additiveLT η).toMvFormalAModule.qTypicalCurves (ZMod 3) 0 (by norm_num : 2 ≤ 3) ∧
      (additiveLT η).ghost γ = canonicalGhost (ZMod 3) 0 (Module.Basis.singleton (Fin 1) (ZMod 3))
        η x) :
    PowerSeries.coeff 1 (((additiveLT η).canonicalCurve (by norm_num) x).toFun 0) = x := by
  have h := congrFun (congrFun (canonicalCurve_spec (ZMod 3) (additiveLT η) _ x hx).2 0) 0
  rw [canonicalGhost_zero] at h
  unfold GeneralizedLubinTate.ghost at h
  rw [lubinTateLog_zmod3, subst_X', pow_zero, PowerSeries.coeff_map] at h
  have := congrArg (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (ZMod 3)) h
  change Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (ZMod 3) (_ ⊗ₜ[ZMod 3] (1 : ZMod 3)) = _
    at this
  rwa [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul, one_smul, one_smul,
    Module.Basis.singleton_repr] at this

/-- Computation (`Lie β₀ = id`, at `g ≠ X`): at the witness datum `G(ℤ_2², η)` (`π = q = 2`,
`K = ℚ_2`, `η` the shift, `g = (X_0, X_1 + X_0²/2)`), whenever `β₀(x)` exists its `t`-coefficients
are the coordinates of `x` (the ghost component `x_0 = x`; the `X_0²` term has no `t`-part). -/
theorem coeff_one_canonicalCurve_shiftTwo (S : LubinTateSetting ℤ_[2] ((2 : ℕ) : ℤ_[2]) 2 ℤ_[2])
    {η : (Fin 2 → ℤ_[2]) →ₛₗ[(S.σ : ℤ_[2] →+* ℤ_[2])] (Fin 2 → ℤ_[2])}
    (hη : ∀ x, η x = ![0, x 0])
    (G : GeneralizedLubinTate ℚ_[2] S (Pi.basisFun ℤ_[2] (Fin 2)) η) (x : Fin 2 → ℤ_[2])
    (hx : ∃ γ, γ ∈ G.toMvFormalAModule.qTypicalCurves ℚ_[2] ((2 : ℕ) : ℤ_[2]) le_rfl ∧
      G.ghost γ = canonicalGhost ℚ_[2] ((2 : ℕ) : ℤ_[2]) (Pi.basisFun ℤ_[2] (Fin 2)) η x)
    (j : Fin 2) :
    PowerSeries.coeff 1 ((G.canonicalCurve le_rfl x).toFun j) = x j := by
  have h := congrFun (congrFun (canonicalCurve_spec ℚ_[2] G le_rfl x hx).2 0) j
  rw [canonicalGhost_zero] at h
  unfold GeneralizedLubinTate.ghost at h
  rw [lubinTateLog_shiftTwo S hη, pow_zero] at h
  set γ := G.canonicalCurve le_rfl x
  have key : (Algebra.TensorProduct.includeLeftRingHom : ℤ_[2] →+* ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])
      (PowerSeries.coeff 1 (γ.toFun j)) = Algebra.TensorProduct.includeLeftRingHom (x j) := by
    fin_cases j <;> dsimp only at h ⊢ <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢
    · rw [show (![X 0, X 1 + C halfTwo * X 0 ^ 2] (0 : Fin 2) :
          MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) = X 0 from rfl, subst_X',
        PowerSeries.coeff_map] at h
      simpa using h
    · rw [show (![X 0, X 1 + C halfTwo * X 0 ^ 2] (1 : Fin 2) :
          MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) = X 1 + C halfTwo * X 0 ^ 2 from rfl,
        subst_X_one_add_C_mul_X_zero_sq] at h
      obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff
        (PowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
          ℤ_[2] →+* ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]) (γ.toFun 0)) = 0 by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero, map_zero])
      simp only [Fin.isValue, hw] at h
      rw [show (C halfTwo : MvPowerSeries Unit (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) =
        PowerSeries.C halfTwo from rfl, mul_pow, ← mul_assoc, mul_comm (PowerSeries.C halfTwo),
        mul_assoc, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by norm_num), add_zero,
        PowerSeries.coeff_map] at h
      simpa using h
  have h5 := congrArg (Algebra.TensorProduct.lid ℤ_[2] ℚ_[2]) key
  simp only [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one] at h5
  exact IsFractionRing.injective ℤ_[2] ℚ_[2] h5

/-- Characterisation: `η`, a `σ`-semilinear endomorphism of `M`, is `B`-linear `M^σ → M`. -/
theorem exists_linearMap_twist {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (σ : B ≃+* B) (η : M →ₛₗ[(σ : B →+* B)] M) :
    ∃ f : SemilinearTwist σ M →ₗ[B] M, ∀ m, f m = η m :=
  ⟨{ toFun := fun m ↦ η m
     map_add' := fun x y ↦ η.map_add x y
     map_smul' := fun b m ↦ by
       show η (@HSMul.hSMul B M M _ ((σ.symm : B →+* B) b) m) = b • η m
       exact (η.map_smulₛₗ ((σ.symm : B →+* B) b) m).trans (by simp) }, fun _ ↦ rfl⟩

/-- Characterisation: the identity `M → M^σ` is `σ`-semilinear (`b m = σ(b) * m` in `M^σ`). -/
theorem exists_semilinearMap_twist {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (σ : B ≃+* B) : ∃ f : M →ₛₗ[(σ : B →+* B)] SemilinearTwist σ M, ∀ m, f m = m :=
  ⟨{ toFun := fun m ↦ m
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun b m ↦ by
       show b • m = (σ.symm : B →+* B) ((σ : B →+* B) b) • m
       simp }, fun _ ↦ rfl⟩

/-- `f⁻¹ = X` for `f = X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (X : Fin m → MvPowerSeries (Fin m) R) = X := by
  have hF : (fun (g : Fin m → MvPowerSeries (Fin m) R) j ↦
      (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g) X = X := by
    funext j
    show (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst
      (X : Fin m → MvPowerSeries (Fin m) R) = X j
    rw [sub_self, ← MvPolynomial.coe_zero, subst_coe, map_zero, sub_zero]
  funext i
  ext n
  show coeff n ((fun (g : Fin m → MvPowerSeries (Fin m) R) j ↦
      (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g)^[n.degree]
        X i) = coeff n (X i)
  rw [Function.iterate_fixed hF]

/-- `b ↦ b ⊗ 1`, `𝔽_3 → 𝔽_3 ⊗ 𝔽_3`, is injective on power series. -/
theorem map_includeLeft_injective {f g : MvPowerSeries (Fin h) (ZMod 3)}
    (hfg : MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom f =
      MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        ZMod 3 →+* ZMod 3 ⊗[ZMod 3] ZMod 3) g) : f = g := by
  ext n
  have hn := congrArg (coeff n) hfg
  rw [coeff_map, coeff_map] at hn
  change coeff n f ⊗ₜ[ZMod 3] (1 : ZMod 3) = coeff n g ⊗ₜ[ZMod 3] (1 : ZMod 3) at hn
  have := congrArg (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (ZMod 3)) hn
  rwa [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul, one_smul, one_smul] at this

/-- Characterisation (`Lie(v) = η`, exactly, where `g = X`): over `𝔽_3` with `π = 0`,
`v(M, η)(X) = D X`. -/
theorem lubinTateVerschiebung_zmod3 {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    (e : Module.Basis (Fin h) (ZMod 3) M)
    (η : M →ₛₗ[(setting3.σ : ZMod 3 →+* ZMod 3)] M) :
    lubinTateVerschiebung (ZMod 3) setting3 e η =
      fun i ↦ ∑ k, semilinearMatrix e η i k • (X k : MvPowerSeries (Fin h) (ZMod 3)) := by
  have hl : lubinTateLog (ZMod 3) (0 : ZMod 3) 3 setting3.σ (semilinearMatrix e η) = X :=
    funext (lubinTateLog_zmod3 _ _)
  rw [lubinTateVerschiebung]
  refine epsilon_eq _ (fun i ↦ ?_) fun b hb ↦ funext fun i ↦ map_includeLeft_injective ?_
  · rw [hl, compInv_X, subst_X']
    simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
    rfl
  · rw [hb i, hl, compInv_X, subst_X']
    simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_X]
    rfl

/-- Computation: for the shift `e_0 ↦ e_1` on `𝔽_3^2` (`π = 0`), `v = (0, X_0)`. -/
theorem lubinTateVerschiebung_shift3 :
    lubinTateVerschiebung (ZMod 3) setting3 (Pi.basisFun (ZMod 3) (Fin 2)) shift3 = ![0, X 0] := by
  rw [lubinTateVerschiebung_zmod3]
  funext i
  fin_cases i <;> simp [semilinearMatrix_shift3]

section trunc

variable {R : Type*} [CommRing R]

/-- The step `g ↦ X − (f − X)(g)` of the iteration defining `compInv f`. -/
def step {m : ℕ} (f : Fin m → MvPowerSeries (Fin m) R)
    (g : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin m) R :=
  fun j ↦ X j - (f j - X j).subst g

/-- The iterates of `step f` have no constant term when `f` has none. -/
theorem constantCoeff_step_iterate {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) R}
    (hf : ∀ j, constantCoeff (f j) = 0) (d : ℕ) (i : Fin m) :
    constantCoeff ((step f)^[d] X i) = 0 := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simp only [step, map_sub, constantCoeff_X, zero_sub, neg_eq_zero]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih (by simp [hf])

/-- Agreement modulo degree `k` is agreement of the coefficients of degree `< k`. -/
theorem truncTotal_eq_iff {σ : Type*} [Finite σ] {k : ℕ} {f g : MvPowerSeries σ R} :
    truncTotal k f = truncTotal k g ↔ ∀ n : σ →₀ ℕ, n.degree < k → coeff n f = coeff n g := by
  constructor
  · intro h n hn
    rw [← coeff_truncTotal f hn, ← coeff_truncTotal g hn, h]
  · intro h
    ext n
    by_cases hn : n.degree < k
    · rw [coeff_truncTotal f hn, coeff_truncTotal g hn, h n hn]
    · rw [coeff_truncTotal_eq_zero _ (not_lt.mp hn), coeff_truncTotal_eq_zero _ (not_lt.mp hn)]

/-- Substitution respects congruence modulo degree `k`. -/
theorem truncTotal_subst_congr {σ τ : Type*} [Finite σ] [Finite τ] {k : ℕ}
    {f f' : MvPowerSeries σ R} {a a' : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (hf : truncTotal k f = truncTotal k f') (haa : ∀ i, truncTotal k (a i) = truncTotal k (a' i)) :
    truncTotal k (f.subst a) = truncTotal k (f'.subst a') := by
  rw [truncTotal_subst ha, truncTotal_subst ha', hf]
  simp_rw [haa]

/-- `f ≡ f'` modulo degree `k` gives `f⁻¹ ≡ f'⁻¹` modulo degree `k`. -/
theorem truncTotal_compInv_congr {m k : ℕ} {f f' : Fin m → MvPowerSeries (Fin m) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0) (hf0' : ∀ j, constantCoeff (f' j) = 0)
    (hf : ∀ j, truncTotal k (f j) = truncTotal k (f' j)) (i : Fin m) :
    truncTotal k (compInv f i) = truncTotal k (compInv f' i) := by
  have hit : ∀ d i, truncTotal k ((step f)^[d] X i) = truncTotal k ((step f')^[d] X i) := by
    intro d
    induction d with
    | zero => intro i; rfl
    | succ d ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [step, map_sub]
      rw [truncTotal_subst_congr (f' := f' i - X i) (constantCoeff_step_iterate hf0 d)
        (constantCoeff_step_iterate hf0' d) (by rw [map_sub, map_sub, hf i]) ih]
  refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
  change coeff n ((step f)^[n.degree] X i) = coeff n ((step f')^[n.degree] X i)
  exact truncTotal_eq_iff.mp (hit _ i) n hn

/-- `X⁴ h` vanishes modulo degree `4` (one variable). -/
theorem truncTotal_X_pow_four_mul (h : MvPowerSeries (Fin 1) R) :
    truncTotal 4 (X 0 ^ 4 * h) = 0 := by
  rw [← map_zero (truncTotal (σ := Fin 1) (R := R) 4)]
  refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
  rw [X_pow_eq, coeff_monomial_mul, if_neg, map_zero]
  intro h4
  have : n.degree = n 0 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
  have := (Finsupp.single_le_iff).mp h4
  omega

/-- `(c X^3)(a) = c a^3`. -/
theorem subst_C_mul_X_pow_three {τ : Type*} (c : R) (a : Fin 1 → MvPowerSeries τ R) :
    (C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R).subst a = C c * a 0 ^ 3 := by
  have e : (C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R) =
      ((MvPolynomial.C c * MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) R) :
        MvPowerSeries _ _) := by
    simp
  rw [e, subst_coe]
  simp [MvPowerSeries.algebraMap_apply]

/-- `(X - c X^3)(a) = a - c a^3`. -/
theorem subst_X_sub_C_mul_X_pow_three {τ : Type*} (c : R) (a : Fin 1 → MvPowerSeries τ R) :
    (X 0 - C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R).subst a = a 0 - C c * a 0 ^ 3 := by
  have e : (X 0 - C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R) =
      ((MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) R) :
        MvPowerSeries _ _) := by
    rw [show (MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 0 ^ 3 :
      MvPolynomial (Fin 1) R) = MvPolynomial.X 0 + MvPolynomial.C (-c) * MvPolynomial.X 0 ^ 3 by
        rw [map_neg]; ring]
    simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
      MvPolynomial.coe_X, MvPolynomial.coe_C]
    rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [e, subst_coe]
  simp [MvPowerSeries.algebraMap_apply]

/-- `(X + c X³)⁻¹ ≡ X - c X³` modulo degree `4`. -/
theorem truncTotal_compInv_X_add_C_mul_X_pow_three (c : R) :
    truncTotal 4 (compInv (fun _ : Fin 1 ↦ X 0 + C c * X 0 ^ 3) 0) =
      truncTotal 4 (X 0 - C c * X 0 ^ 3) := by
  set p : Fin 1 → MvPowerSeries (Fin 1) R := fun _ ↦ X 0 + C c * X 0 ^ 3 with hp
  have hp0 : ∀ j, constantCoeff (p j) = 0 := fun _ ↦ by simp [hp]
  have hP0 : ∀ _ : Fin 1, constantCoeff (X 0 - C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R) = 0 :=
    fun _ ↦ by simp
  have hstep : ∀ w : Fin 1 → MvPowerSeries (Fin 1) R, step p w 0 = X 0 - C c * w 0 ^ 3 := by
    intro w
    show X 0 - ((X 0 + C c * X 0 ^ 3 - X 0 : MvPowerSeries (Fin 1) R)).subst w = _
    rw [add_sub_cancel_left, subst_C_mul_X_pow_three]
  have hcube : C c * (X 0 - C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R) ^ 3 =
      C c * X 0 ^ 3 + X 0 ^ 4 * (C c * (-3 * C c * X 0 + 3 * C c ^ 2 * X 0 ^ 3 -
        C c ^ 3 * X 0 ^ 5)) := by
    ring
  have hL : ∀ w : Fin 1 → MvPowerSeries (Fin 1) R, (∀ i, constantCoeff (w i) = 0) →
      truncTotal 4 (w 0) = truncTotal 4 (X 0 - C c * X 0 ^ 3) →
      truncTotal 4 (step p w 0) = truncTotal 4 (X 0 - C c * X 0 ^ 3) := by
    intro w hw0 hw
    have h := truncTotal_subst_congr (k := 4) (f := (C c * X 0 ^ 3 : MvPowerSeries (Fin 1) R))
      (f' := C c * X 0 ^ 3) hw0 hP0 rfl (fun i ↦ by rw [Subsingleton.elim i 0, hw])
    rw [subst_C_mul_X_pow_three, subst_C_mul_X_pow_three, hcube] at h
    rw [hstep, map_sub, h, map_add, truncTotal_X_pow_four_mul, add_zero, map_sub]
  have hit : ∀ d, truncTotal 4 ((step p)^[d + 1] X 0) = truncTotal 4 (X 0 - C c * X 0 ^ 3) := by
    intro d
    induction d with
    | zero =>
      rw [Function.iterate_one, hstep]
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact hL _ (constantCoeff_step_iterate hp0 _) ih
  refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
  change coeff n ((step p)^[n.degree] X 0) = _
  rcases hd : n.degree with _ | d
  · have hn0 : n = 0 := by
      rwa [Finsupp.degree_eq_zero_iff] at hd
    subst hn0
    rw [Function.iterate_zero_apply, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_X, hP0 0]
  · exact truncTotal_eq_iff.mp (hit d) n (hd ▸ hn)

end trunc

/-- `u = 1 ⊗ 1/3 ∈ ℤ_3 ⊗_{ℤ_3} ℚ_3`, the `π⁻¹` of the logarithm for `π = 3`. -/
def thirdThree : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3] :=
  (1 : ℤ_[3]) ⊗ₜ[ℤ_[3]] (algebraMap ℤ_[3] ℚ_[3] 3)⁻¹

/-- `3 · (1 ⊗ 1/3) = 1`. -/
theorem three_mul_thirdThree : (3 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) * thirdThree = 1 := by
  have e : thirdThree = Algebra.TensorProduct.includeRight ((algebraMap ℤ_[3] ℚ_[3] 3)⁻¹) := rfl
  rw [e, ← map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ_[3]) (A := ℤ_[3])
    (B := ℚ_[3])) 3, ← map_mul, map_ofNat, mul_inv_cancel₀ (by norm_num), map_one]

/-- Computation (`g ≠ X`, `v ≠ D X`): for `h = 1`, `A = B = ℤ_3`, `π = q = 3`, `σ = id`, `K = ℚ_3`
and `η = 2`, `g(X) = Σ_k (2/3)^k X^{3^k}` and `v = g⁻¹(2 g(X)) = 2X - 4X³ + ⋯`: whenever the lift
to `ℤ_3` exists, the `X³`-coefficient of `v(M, η)` is `-4`. -/
theorem coeff_three_lubinTateVerschiebung_two (S : LubinTateSetting ℤ_[3] 3 3 ℤ_[3])
    (η : ℤ_[3] →ₛₗ[(S.σ : ℤ_[3] →+* ℤ_[3])] ℤ_[3]) (hη : ∀ x, η x = 2 * x)
    (hv : ∃ v : Fin 1 → MvPowerSeries (Fin 1) ℤ_[3], ∀ i,
      MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (v i) =
        (compInv (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 3 S.σ
          (semilinearMatrix (Module.Basis.singleton (Fin 1) ℤ_[3]) η)) i).subst fun j ↦ ∑ k,
          (semilinearMatrix (Module.Basis.singleton (Fin 1) ℤ_[3]) η j k ⊗ₜ[ℤ_[3]] (1 : ℚ_[3])) •
            MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id ℤ_[3] ℚ_[3])).toRingHom
              (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 3 S.σ
                (semilinearMatrix (Module.Basis.singleton (Fin 1) ℤ_[3]) η) k)) :
    coeff (Finsupp.single 0 3)
      (lubinTateVerschiebung ℚ_[3] S (Module.Basis.singleton (Fin 1) ℤ_[3]) η 0) = -4 := by
  have hspec : ∀ i, MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom
      (lubinTateVerschiebung ℚ_[3] S (Module.Basis.singleton (Fin 1) ℤ_[3]) η i) = _ :=
    Classical.epsilon_spec hv
  have h0 := hspec 0
  generalize lubinTateVerschiebung ℚ_[3] S (Module.Basis.singleton (Fin 1) ℤ_[3]) η = v at h0
  have hD : semilinearMatrix (Module.Basis.singleton (Fin 1) ℤ_[3]) η = .of fun _ _ ↦ 2 := by
    ext i j
    simp [semilinearMatrix, hη]
  have hσ : S.σ = AlgHom.id ℤ_[3] ℤ_[3] := Subsingleton.elim _ _
  rw [hD, hσ, Algebra.TensorProduct.map_id] at h0
  simp only [Fin.sum_univ_one, Matrix.of_apply, AlgHom.toRingHom_eq_coe] at h0
  set D : Matrix (Fin 1) (Fin 1) ℤ_[3] := .of fun _ _ ↦ 2 with hDdef
  set g := lubinTateLog ℚ_[3] (3 : ℤ_[3]) 3 (AlgHom.id ℤ_[3] ℤ_[3]) D with hgdef
  set c := lubinTateLogCoeff ℚ_[3] (3 : ℤ_[3]) (AlgHom.id ℤ_[3] ℤ_[3]) D 1 0 0 with hcdef
  have hg : truncTotal 4 (g 0) = truncTotal 4 (X 0 + C c * X 0 ^ 3) := by
    refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single 0 k := ⟨n 0, Finsupp.ext fun i ↦ by fin_cases i; simp⟩
    rw [Finsupp.degree_single] at hn
    change (∑ l : Fin 1, _) = _
    simp only [Fin.sum_univ_one, Fin.zero_eta, Finsupp.single_eq_same]
    interval_cases k
    · simp only [Nat.log_zero_right, pow_zero, map_add, coeff_X, coeff_C_mul, coeff_X_pow]
      rw [if_neg (fun h ↦ absurd (Finsupp.single_injective 0 h) (by norm_num)),
        if_neg (fun h ↦ absurd (Finsupp.single_injective 0 h) (by norm_num)),
        if_neg (fun h ↦ absurd (Finsupp.single_injective 0 h) (by norm_num)), mul_zero, add_zero]
    · simp [coeff_X, coeff_X_pow, show Nat.log 3 1 = 0 by decide, lubinTateLogCoeff]
    · simp [coeff_X, coeff_X_pow, show Nat.log 3 2 = 0 by decide]
    · simp [coeff_X, coeff_X_pow, show Nat.log 3 3 = 1 by decide, hcdef]
  have hp0 : ∀ _ : Fin 1,
      constantCoeff (X 0 + C c * X 0 ^ 3 : MvPowerSeries (Fin 1) (ℤ_[3] ⊗[ℤ_[3]] ℚ_[3])) = 0 :=
    fun _ ↦ by simp
  have hg0 : ∀ j, constantCoeff (g j) = 0 := fun j ↦ by
    have h := truncTotal_eq_iff.mp hg 0 (by simp)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at h
    rw [Subsingleton.elim j 0, h, hp0 0]
  have hmap : MvPowerSeries.map (↑(AlgHom.id ℤ_[3] (ℤ_[3] ⊗[ℤ_[3]] ℚ_[3])) :
      ℤ_[3] ⊗[ℤ_[3]] ℚ_[3] →+* ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) (g 0) = g 0 := by
    ext n
    simp
  have h2 : (2 : ℤ_[3]) ⊗ₜ[ℤ_[3]] (1 : ℚ_[3]) = 2 :=
    map_ofNat (Algebra.TensorProduct.includeLeftRingHom (R := ℤ_[3]) (A := ℤ_[3])
      (B := ℚ_[3])) 2
  simp only [hmap, h2] at h0
  have hcong := truncTotal_subst_congr (k := 4) (f := compInv g 0)
    (f' := X 0 - C c * X 0 ^ 3) (a := fun _ : Fin 1 ↦ (2 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) • g 0)
    (a' := fun _ ↦ (2 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) • (X 0 + C c * X 0 ^ 3))
    (fun _ ↦ by rw [smul_eq_C_mul, map_mul, hg0 0, mul_zero])
    (fun _ ↦ by rw [smul_eq_C_mul, map_mul, hp0 0, mul_zero])
    ((truncTotal_compInv_congr (f' := fun _ ↦ X 0 + C c * X 0 ^ 3) hg0 hp0
      (fun j ↦ by rw [Subsingleton.elim j 0]; exact hg) 0).trans
      (truncTotal_compInv_X_add_C_mul_X_pow_three c))
    (fun _ ↦ by rw [map_smul, map_smul, hg])
  have hc3 := truncTotal_eq_iff.mp hcong (Finsupp.single 0 3) (by simp)
  rw [← h0, subst_X_sub_C_mul_X_pow_three] at hc3
  have hy : ((2 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) • (X 0 + C c * X 0 ^ 3) :
      MvPowerSeries (Fin 1) (ℤ_[3] ⊗[ℤ_[3]] ℚ_[3])) -
        C c * ((2 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) • (X 0 + C c * X 0 ^ 3)) ^ 3 =
      C 2 * X 0 + C (2 * c - 8 * c) * X 0 ^ 3 + X 0 ^ 4 * (-(C c * C 8) *
        (3 * C c * X 0 + 3 * C c ^ 2 * X 0 ^ 3 + C c ^ 3 * X 0 ^ 5)) := by
    rw [smul_eq_C_mul]
    simp only [map_sub, map_mul, map_ofNat]
    ring
  rw [hy, map_add, map_add, coeff_C_mul, coeff_X,
    if_neg (fun h ↦ absurd (Finsupp.single_injective 0 h) (by norm_num)), mul_zero, zero_add,
    coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, X_pow_eq, coeff_monomial_mul,
    if_neg (by rw [Finsupp.single_le_iff]; simp), add_zero, coeff_map] at hc3
  have hc : c = thirdThree * 2 := by
    rw [hcdef, lubinTateLogCoeff_one ℚ_[3], ← h2]
    rfl
  have h4 : Algebra.TensorProduct.includeLeftRingHom (coeff (Finsupp.single 0 3) (v 0)) =
      (Algebra.TensorProduct.includeLeftRingHom (R := ℤ_[3]) (B := ℚ_[3]) (-4 : ℤ_[3])) := by
    rw [hc3, hc, map_neg, map_ofNat]
    linear_combination (-4 : ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) * three_mul_thirdThree
  have h5 := congrArg (Algebra.TensorProduct.lid ℤ_[3] ℚ_[3]) h4
  simp only [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one] at h5
  exact IsFractionRing.injective ℤ_[3] ℚ_[3] h5

end FormalAModule.GeneralizedLubinTateSanity

namespace FormalAModule.GeneralizedLubinTateSanity

namespace PrepWitness

/-- `b - b^p ∈ pℤ_p` (the kernel of `ℤ_p → 𝔽_p` is `pℤ_p`; Fermat in `𝔽_p`). -/
theorem padicInt_sub_pow_mem (p : ℕ) [Fact p.Prime] (b : ℤ_[p]) :
    b - b ^ p ∈ Ideal.span {(p : ℤ_[p])} := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
    map_pow, ZMod.pow_card, sub_self]

/-- `2 ∣ a - a²` in `ℤ_2`. -/
theorem exists_two_mul_eq (a : ℤ_[2]) : ∃ c, 2 * c = a - a ^ 2 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (padicInt_sub_pow_mem 2 a)
  exact ⟨c, by rw [mul_comm]; exact_mod_cast hc⟩

/-- The Lubin–Tate setting `(A, π, q, B, σ) = (ℤ_p, p, p, ℤ_p, id)`. -/
def padicSetting (p : ℕ) [Fact p.Prime] : LubinTateSetting ℤ_[p] (p : ℤ_[p]) p ℤ_[p] where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by rw [PadicInt.maximalIdeal_eq_span_p, Algebra.algebraMap_self_apply]
  sub_pow_mem b := by
    rw [Algebra.algebraMap_self_apply, AlgHom.id_apply]
    exact padicInt_sub_pow_mem p b

/-- `(a - a²)/2 ∈ ℤ_2`. -/
def wittHalf (a : ℤ_[2]) : ℤ_[2] := (exists_two_mul_eq a).choose

/-- The polynomials `(X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` (`X_j = X (0, j)`,
`Y_j = X (1, j)`). -/
def wittLawPoly : Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℤ_[2] :=
  ![.X (0, 0) + .X (1, 0), .X (0, 1) + .X (1, 1) - .X (0, 0) * .X (1, 0)]

/-- The law `G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` as power series. -/
def wittLawFun : Fin 2 → MvPowerSeries (Fin 2 × Fin 2) ℤ_[2] :=
  fun i ↦ (wittLawPoly i : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2])

/-- The polynomials `ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)`. -/
def wittSmulPoly (a : ℤ_[2]) : Fin 2 → MvPolynomial (Fin 2) ℤ_[2] :=
  ![.C a * .X 0, .C a * .X 1 + .C (wittHalf a) * .X 0 ^ 2]

/-- `ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)` as power series. -/
def wittSmul (a : ℤ_[2]) : Fin 2 → MvPowerSeries (Fin 2) ℤ_[2] :=
  fun i ↦ (wittSmulPoly a i : MvPowerSeries (Fin 2) ℤ_[2])

/-- The shift `η(x_0, x_1) = (0, x_0)` on `ℤ_2²`, `σ`-semilinear for `σ = id`. -/
def wittShift :
    (Fin 2 → ℤ_[2]) →ₛₗ[((padicSetting 2).σ : ℤ_[2] →+* ℤ_[2])] (Fin 2 → ℤ_[2]) where
  toFun x := ![0, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [padicSetting]

/-- `σ = id` on `ℤ_2`. -/
theorem padicSetting_two_σ (x : ℤ_[2]) : (padicSetting 2).σ x = x :=
  rfl

/-- The matrix of the shift in the standard basis has `D_{10} = 1` and zeros elsewhere. -/
theorem semilinearMatrix_wittShift (i j : Fin 2) :
    semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift i j =
      if i = 1 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [semilinearMatrix, wittShift]

/-- `2 · (a - a²)/2 = a - a²`. -/
theorem two_mul_wittHalf (a : ℤ_[2]) : 2 * wittHalf a = a - a ^ 2 :=
  (exists_two_mul_eq a).choose_spec

/-- `(a + b - (a + b)²)/2 = (a - a²)/2 + (b - b²)/2 - ab`. -/
theorem wittHalf_add (a b : ℤ_[2]) : wittHalf (a + b) = wittHalf a + wittHalf b - a * b :=
  mul_left_cancel₀ two_ne_zero ((two_mul_wittHalf _).trans
    (by linear_combination -(two_mul_wittHalf a + two_mul_wittHalf b)))

/-- `(ab - (ab)²)/2 = a (b - b²)/2 + b² (a - a²)/2`. -/
theorem wittHalf_mul (a b : ℤ_[2]) :
    wittHalf (a * b) = a * wittHalf b + b ^ 2 * wittHalf a :=
  mul_left_cancel₀ two_ne_zero ((two_mul_wittHalf _).trans
    (by linear_combination -(a * two_mul_wittHalf b + b ^ 2 * two_mul_wittHalf a)))

/-- `(1 - 1²)/2 = 0`. -/
theorem wittHalf_one : wittHalf 1 = 0 :=
  mul_left_cancel₀ two_ne_zero ((two_mul_wittHalf _).trans (by ring))

/-- `G(a, b) = (a_0 + b_0, a_1 + b_1 - a_0 b_0)`. -/
theorem subst₂_wittLawFun {τ : Type*} (a b : Fin 2 → MvPowerSeries τ ℤ_[2]) :
    MvFormalGroup.subst₂ wittLawFun a b = ![a 0 + b 0, a 1 + b 1 - a 0 * b 0] := by
  funext i
  simp only [MvFormalGroup.subst₂, wittLawFun, subst_coe]
  fin_cases i <;> simp [wittLawPoly]

/-- The components of `G` as power series. -/
theorem wittLawFun_eq :
    wittLawFun = ![X (0, 0) + X (1, 0), X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0)] := by
  funext i
  fin_cases i
  · simp [wittLawFun, wittLawPoly]
  · change MvPolynomial.coeToMvPowerSeries.ringHom (wittLawPoly 1) = _
    simp only [wittLawPoly, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [map_sub, map_add, map_mul]
    simp

/-- `X_s X_t` has no part of total degree `< 2`. -/
theorem truncTotal_two_X_mul_X (s t : Fin 2 × Fin 2) :
    truncTotal 2 (X s * X t : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2]) = 0 := by
  refine MvPolynomial.ext _ _ fun x ↦ ?_
  rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero, X_def, X_def, monomial_mul_monomial,
    coeff_monomial]
  split_ifs with h1 h2
  · subst h2
    simp [map_add, Finsupp.degree_single] at h1
  · rfl
  · rfl

/-- `ρ(a)(v) = (a v_0, a v_1 + ((a - a²)/2) v_0²)`. -/
theorem subst_wittSmul {τ : Type*} (a : ℤ_[2]) (v : Fin 2 → MvPowerSeries τ ℤ_[2])
    (i : Fin 2) :
    (wittSmul a i).subst v = ![C a * v 0, C a * v 1 + C (wittHalf a) * v 0 ^ 2] i := by
  simp only [wittSmul, subst_coe]
  fin_cases i <;> simp [wittSmulPoly, MvPowerSeries.algebraMap_apply]

/-- The components of `ρ(a)` as power series. -/
theorem wittSmul_eq (a : ℤ_[2]) :
    wittSmul a = ![C a * X 0, C a * X 1 + C (wittHalf a) * X 0 ^ 2] := by
  funext i
  rw [← subst_wittSmul a X i, subst_self]
  rfl

/-- `g(v) = (v_0, v_1 + v_0²/2)`. -/
theorem subst_wittLog {τ : Type*} (v : Fin 2 → MvPowerSeries τ (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2]))
    (i : Fin 2) :
    (![X 0, X 1 + C halfTwo * X 0 ^ 2] i :
      MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])).subst v =
      ![v 0, v 1 + C halfTwo * v 0 ^ 2] i := by
  fin_cases i
  · exact subst_X' 0 v
  · have e : (X 1 + C halfTwo * X 0 ^ 2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) =
        ((MvPolynomial.X 1 + MvPolynomial.C halfTwo * MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) : MvPowerSeries _ _) := by
      simp
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e, subst_coe]
    simp [MvPowerSeries.algebraMap_apply]

/-- The formal group law `G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` over `ℤ_2`. -/
def wittLaw : MvFormalGroup ℤ_[2] 2 where
  toFun := wittLawFun
  truncTotal_two i := by
    rw [wittLawFun_eq]
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_sub, truncTotal_two_X_mul_X, sub_zero]
  assoc := by
    simp only [subst₂_wittLawFun]
    funext i
    fin_cases i <;> simp <;> ring

/-- The formal `ℤ_2`-module `(G, ρ)` over `ℤ_2`, `G` the Witt law of length two. -/
def wittModule : MvFormalAModule ℤ_[2] ℤ_[2] 2 where
  law := wittLaw
  comm := ⟨by
    show MvFormalGroup.subst₂ wittLawFun _ _ = wittLawFun
    rw [subst₂_wittLawFun, wittLawFun_eq]
    funext i
    fin_cases i <;> simp <;> ring⟩
  smul := wittSmul
  constantCoeff_smul a i := by
    rw [wittSmul_eq]
    fin_cases i <;> simp
  smul_map_add a := by
    have h2 : (2 : MvPowerSeries (Fin 2 × Fin 2) ℤ_[2]) * C (wittHalf a) = C a - C a ^ 2 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_wittHalf, map_sub, map_pow]
    funext i
    show (wittSmul a i).subst wittLawFun = MvFormalGroup.subst₂ wittLawFun _ _ i
    simp only [subst_wittSmul, subst₂_wittLawFun]
    rw [wittLawFun_eq]
    fin_cases i
    · simp; ring
    · simp; linear_combination (X (0, 0) * X (1, 0)) * h2
  smul_add a b := by
    funext i
    show wittSmul (a + b) i = MvFormalGroup.subst₂ wittLawFun _ _ i
    rw [subst₂_wittLawFun]
    simp only [wittSmul_eq, wittHalf_add]
    fin_cases i <;> simp <;> ring
  smul_mul a b := by
    funext i
    rw [subst_wittSmul]
    simp only [wittSmul_eq, wittHalf_mul]
    fin_cases i <;> simp <;> ring
  smul_one := by
    funext i
    simp only [wittSmul_eq, wittHalf_one]
    fin_cases i <;> simp
  coeff_smul a i j := by
    rw [wittSmul_eq]
    fin_cases i <;> fin_cases j <;> simp [coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]

/-- `a_0 = 1`. -/
theorem lubinTateLogCoeff_zero {A B K : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [Algebra A B] {h : ℕ} (π : A) (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLogCoeff K π σ D 0 = 1 :=
  rfl

/-- The coefficients `a_k` of `g(ℤ_2², η)` vanish for `k ≥ 2` (`D² = 0`). -/
theorem wittLogCoeff_add_two (k : ℕ) :
    lubinTateLogCoeff ℚ_[2] ((2 : ℕ) : ℤ_[2]) (padicSetting 2).σ
      (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift) (k + 2) = 0 := by
  induction k with
  | zero =>
    rw [lubinTateLogCoeff_two]
    have hD : (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift).map
          (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) * ((semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift).map
          (padicSetting 2).σ).map (· ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, semilinearMatrix_wittShift,
          padicSetting_two_σ]
    rw [hD, smul_zero]
  | succ k ih =>
    rw [lubinTateLogCoeff, ih, Matrix.map_zero _ (map_zero _), mul_zero, smul_zero]

/-- `g(ℤ_2², η)(X) = (X_0, X_1 + X_0²/2)`. -/
theorem wittLog_eq :
    lubinTateLog ℚ_[2] ((2 : ℕ) : ℤ_[2]) 2 (padicSetting 2).σ
      (semilinearMatrix (Pi.basisFun ℤ_[2] (Fin 2)) wittShift) =
        ![X 0, X 1 + C halfTwo * X 0 ^ 2] := by
  funext i
  rw [lubinTateLog_eq_of_coeff ℚ_[2] _ le_rfl _ _ wittLogCoeff_add_two, Fin.sum_univ_two,
    lubinTateLogCoeff_zero, lubinTateLogCoeff_one]
  fin_cases i <;> simp [Matrix.one_apply, semilinearMatrix_wittShift, halfTwo,
    ← Algebra.TensorProduct.one_def]
  ring

end PrepWitness

/-- Instance: `(ℤ_3, π = 3, q = 3, ℤ_3, σ = id)` is a generalized Lubin–Tate setting (30.1.7):
`ℤ_3` is a torsion-free local `ℤ_3`-algebra with maximal ideal `3ℤ_3` (`π = 3 ≠ 0` a genuine
uniformiser, `q = 3 ≥ 2`), and `b^3 ≡ b mod 3`.
Catalogue: ht-con-setting-for-the-generalized-lubin-tate-construction-semiline. -/
def padicSettingThree_prepWitness : LubinTateSetting ℤ_[3] (3 : ℤ_[3]) 3 ℤ_[3] :=
  PrepWitness.padicSetting 3

/-- Instance: the generalized Lubin–Tate formal `ℤ_2`-module `G(M, η)` of (30.1.8) for
`B = A = ℤ_2`, `π = q = 2`, `σ = id`, `K = ℚ_2`, `M = ℤ_2²` with the standard basis and the shift
`η e_0 = e_1`, `η e_1 = 0` (`D² = 0`, `D ≠ 0`). Its logarithm is `g(X) = (X_0, X_1 + X_0²/2)`, so
`G(X, Y) = (X_0 + Y_0, X_1 + Y_1 - X_0 Y_0)` — the formal group of Witt vectors of length two
at `p = 2`, not additive — and `ρ(a)(X) = (a X_0, a X_1 + ((a - a²)/2) X_0²)`.
Catalogue: ht-con-generalized-lubin-tate-formal-group. -/
def wittLubinTate_prepWitness :
    GeneralizedLubinTate ℚ_[2] (PrepWitness.padicSetting 2) (Pi.basisFun ℤ_[2] (Fin 2))
      PrepWitness.wittShift where
  toMvFormalAModule := PrepWitness.wittModule
  log_law i := by
    have h2 :
        (2 : MvPowerSeries (Fin 2 × Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) * C halfTwo = 1 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_halfTwo, map_one]
    have hl : PrepWitness.wittModule.law.toFun = PrepWitness.wittLawFun := rfl
    rw [PrepWitness.wittLog_eq]
    simp only [PrepWitness.subst_wittLog]
    rw [hl, PrepWitness.wittLawFun_eq]
    fin_cases i
    · simp
    · simp; linear_combination (X (0, 0) * X (1, 0)) * h2
  log_smul a i := by
    have h2 : (2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) * C halfTwo = 1 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_halfTwo, map_one]
    have hc : (2 : MvPowerSeries (Fin 2) (ℤ_[2] ⊗[ℤ_[2]] ℚ_[2])) *
        C (PrepWitness.wittHalf a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) =
          C (a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) - C (a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) ^ 2 := by
      have e := congrArg (Algebra.TensorProduct.includeLeftRingHom (R := ℤ_[2]) (B := ℚ_[2]))
        (PrepWitness.two_mul_wittHalf a)
      rw [map_mul, map_sub, map_pow, map_ofNat] at e
      rw [← map_ofNat C 2, ← map_mul, ← map_pow, ← map_sub]
      exact congrArg C e
    have hs : PrepWitness.wittModule.smul = PrepWitness.wittSmul := rfl
    rw [PrepWitness.wittLog_eq]
    simp only [PrepWitness.subst_wittLog]
    rw [hs, PrepWitness.wittSmul_eq]
    fin_cases i
    · simp [smul_eq_C_mul]
    · simp [smul_eq_C_mul]
      linear_combination
        (X 0 ^ 2) * (C halfTwo * hc - C (PrepWitness.wittHalf a ⊗ₜ[ℤ_[2]] (1 : ℚ_[2])) * h2)

end FormalAModule.GeneralizedLubinTateSanity

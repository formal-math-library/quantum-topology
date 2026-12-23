/-
Tests of the modules and ideals of skew polynomial rings.
-/
import Canon.Published3.Algebra.SkewPolynomialRing
import Canon.Published3.Algebra.SkewPolynomialRing.Basic.Sanity

/-!
# Tests of the modules and ideals of skew polynomial rings

* The induced homomorphism applies the homomorphism of the coefficients to every coefficient.
* Modules: the action of the constants and of the variable, and every module is of this form.
* Leading coefficients of left ideals: they grow with the degree, and for an automorphism they tell
  an ideal from a larger one.
-/

namespace Published3

namespace SkewPolynomialRingSanity

open SkewPolynomialRing SkewPolynomialBasicSanity

universe u v

variable {R : Type u} [Ring R] {σ : R →+* R}

/-- The induced homomorphism applies the homomorphism of the coefficients to every coefficient. -/
theorem coeff_map {S : Type v} [Ring S] {τ : S →+* S} (f : R →+* S) (h : ∀ a, f (σ a) = τ (f a))
    (p : SkewPolynomialRing σ) (n : ℕ) : coeff (map f h p) n = f (coeff p n) := by
  induction p using induction_on with
  | hm a i =>
    rw [map_mul, map_pow, map, lift_C, lift_X, RingHom.comp_apply,
      coeff_monomial, coeff_monomial, apply_ite f, map_zero]
  | ha p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, map_add]

/-! ### Modules -/

section Module

variable {M : Type v} [AddCommGroup M]

/-- In the module given by a semilinear endomorphism the constants act as before, and the variable
acts as the endomorphism. -/
theorem smul_moduleOfSemilinear [Module R M] (ε : M →ₛₗ[σ] M) (a : R) (m : M) :
    letI := moduleOfSemilinear ε
    C σ a • m = a • m ∧ X σ • m = ε m := by
  let e : AddMonoid.End M := ε.toAddMonoidHom
  have h : ∀ a, e * Module.toAddMonoidEnd R M a = Module.toAddMonoidEnd R M (σ a) * e :=
    fun a => AddMonoidHom.ext fun m => ε.map_smulₛₗ a m
  exact ⟨DFunLike.congr_fun (lift_C _ _ h a) m, DFunLike.congr_fun (lift_X _ _ h) m⟩

/-- **Every module over the skew polynomial ring is given by a semilinear endomorphism** of an
`R`-module. -/
theorem exists_semilinear (h : Module (SkewPolynomialRing σ) M) :
    ∃ (_ : Module R M) (ε : M →ₛₗ[σ] M), moduleOfSemilinear ε = h := by
  let i : Module R M := Module.compHom M (C σ)
  let ε : M →ₛₗ[σ] M :=
    { toFun := fun m => X σ • m
      map_add' := smul_add _
      map_smul' := fun a m => by
        change X σ • C σ a • m = C σ (σ a) • X σ • m
        rw [smul_smul, smul_smul, X_mul_C] }
  have key : @Module.toAddMonoidEnd (SkewPolynomialRing σ) M _ _ (moduleOfSemilinear ε) =
      Module.toAddMonoidEnd (SkewPolynomialRing σ) M :=
    hom_ext (fun a => AddMonoidHom.ext fun m => (smul_moduleOfSemilinear ε a m).1)
      (AddMonoidHom.ext fun m => (smul_moduleOfSemilinear ε 0 m).2)
  exact ⟨i, ε, Module.ext' _ _ fun p m => DFunLike.congr_fun (DFunLike.congr_fun key p) m⟩

end Module

/-! ### Leading coefficients -/

/-- The coefficients of the product with the variable on the left. -/
theorem coeff_X_mul (p : SkewPolynomialRing σ) (n : ℕ) :
    coeff (X σ * p) (n + 1) = σ (coeff p n) := by
  induction p using induction_on with
  | hm a i =>
    rw [← mul_assoc, X_mul_C, mul_assoc, ← pow_succ', coeff_monomial, coeff_monomial, apply_ite σ,
      map_zero]
    simp
  | ha p q hp hq => rw [mul_add, coeff_add, hp, hq, coeff_add, map_add]

/-- A skew polynomial has only finitely many terms. -/
theorem exists_degree_lt (p : SkewPolynomialRing σ) : ∃ N, ∀ n, N ≤ n → coeff p n = 0 := by
  induction p using induction_on with
  | hm a i => exact ⟨i + 1, fun n hn => (coeff_monomial a i n).trans (if_neg (by omega))⟩
  | ha p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨N', hN'⟩ := hq
    exact ⟨max N N', fun n hn => by
      rw [coeff_add, hN n ((le_max_left _ _).trans hn), hN' n ((le_max_right _ _).trans hn),
        add_zero]⟩

/-- The leading coefficients form an increasing sequence of ideals. -/
theorem leadingIdeal_mono (I : Ideal (SkewPolynomialRing σ)) : Monotone (leadingIdeal I) := by
  refine monotone_nat_of_le_succ fun k a => ?_
  rintro ⟨p, hp, ha, hp'⟩
  refine ⟨X σ * p, I.mul_mem_left _ hp, ?_, fun n hn => ?_⟩
  · rw [coeff_X_mul, ha, pow_succ']
    rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [coeff_X_mul, hp' _ (by omega), map_zero]

/-- **The leading coefficients of a left ideal determine it among those that it contains**, when `σ`
is surjective.  With the increasing sequence above this proves that `R[x; σ]` is Noetherian when `R`
is. -/
theorem eq_of_leadingIdeal_eq (hσ : Function.Surjective σ) {I J : Ideal (SkewPolynomialRing σ)}
    (hIJ : I ≤ J) (h : ∀ k, leadingIdeal I k = leadingIdeal J k) : I = J := by
  have hk : ∀ k : ℕ, Function.Surjective (σ ^ k : R →+* R) := by
    intro k
    induction k with
    | zero => exact fun a => ⟨a, rfl⟩
    | succ k ih =>
      rw [pow_succ]
      exact ih.comp hσ
  have key : ∀ N, ∀ p ∈ J, (∀ n, N ≤ n → coeff p n = 0) → p ∈ I := by
    intro N
    induction N with
    | zero =>
      intro p _ hp
      have : p = 0 := ext_coeff fun n => hp n n.zero_le
      exact this ▸ I.zero_mem
    | succ N ih =>
      intro p hp hp'
      obtain ⟨a, ha⟩ := hk N (coeff p N)
      have hJ : a ∈ leadingIdeal J N := ⟨p, hp, ha.symm, fun n hn => hp' n hn⟩
      rw [← h] at hJ
      obtain ⟨q, hq, hqa, hq'⟩ := hJ
      have hq₁ : C σ (-1) * q ∈ I := I.mul_mem_left _ hq
      have hpq : p = p + C σ (-1) * q + q := by
        rw [map_neg, map_one, neg_one_mul, neg_add_cancel_right]
      rw [hpq]
      refine I.add_mem (ih _ (J.add_mem hp (hIJ hq₁)) fun n hn => ?_) hq
      rw [coeff_add, coeff_C_mul, neg_one_mul]
      rcases hn.eq_or_lt with rfl | hn
      · rw [hqa, ha, add_neg_cancel]
      · rw [hp' n hn, hq' n hn, neg_zero, add_zero]
  refine le_antisymm hIJ fun p hp => ?_
  obtain ⟨N, hN⟩ := exists_degree_lt p
  exact key N p hp hN

/-- A multiple of the variable has no constant term. -/
theorem coeff_mul_X_zero (q : SkewPolynomialRing σ) : coeff (q * X σ) 0 = 0 := by
  induction q using induction_on with
  | hm a i => rw [mul_assoc, ← pow_succ, coeff_monomial, if_neg i.succ_ne_zero]
  | ha p q hp hq => rw [add_mul, coeff_add, hp, hq, add_zero]

/-- The left ideal of the multiples of the variable has no constants but `0` among its leading
coefficients in degree `0`, and all of `R` in degree `1`. -/
theorem leadingIdeal_span_X :
    leadingIdeal (Ideal.span {X σ}) 0 = ⊥ ∧ leadingIdeal (Ideal.span {X σ}) 1 = ⊤ := by
  constructor
  · refine eq_bot_iff.2 fun a => ?_
    rintro ⟨p, hp, ha, -⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    exact ha.symm.trans (coeff_mul_X_zero q)
  · refine eq_top_iff.2 fun a _ => ⟨C σ (σ a) * X σ ^ 1, ?_, ?_, fun n hn => ?_⟩
    · rw [pow_one]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [coeff_monomial, if_pos rfl, pow_one]
    · rw [coeff_monomial, if_neg hn.ne]

end SkewPolynomialRingSanity

end Published3

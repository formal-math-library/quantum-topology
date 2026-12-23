import Canon.RingTheory.LambdaRing.Basic
import Mathlib.RingTheory.Binomial

noncomputable section

open PowerSeries CategoryTheory

namespace LambdaRingSanity

/-- `ℤ` with `λ^n m = (m choose n)`, i.e. `λ_t(m) = (1 + t)^m` (Vandermonde). -/
@[instance_reducible] def binomialPreLambda : PreLambdaRing ℤ where
  lambda n m := Ring.choose m n
  lambda_zero m := Ring.choose_zero_right m
  lambda_one m := Ring.choose_one_right m
  lambda_add n x y := Ring.add_choose_eq n (Commute.all x y)

/-- `ℤ` with `λ^n m = (-1)^n (-m choose n)`, i.e. `λ_t(m) = (1 - t)^{-m}`. -/
@[instance_reducible] def negBinomialPreLambda : PreLambdaRing ℤ where
  lambda n m := (-1) ^ n * Ring.choose (-m) n
  lambda_zero m := by simp only [Int.reduceNeg, pow_zero, Ring.choose_zero_right', mul_one]
  lambda_one m := by simp only [Int.reduceNeg, pow_one, Ring.choose_one_right', mul_neg, neg_mul,
    one_mul, neg_neg]
  lambda_add n x y := by
    rw [neg_add, Ring.add_choose_eq n (Commute.all _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Finset.mem_antidiagonal.1 hij, pow_add]
    ring

/-- `(-1 choose 2) = 1` in `ℤ`. -/
lemma choose_neg_one_two : Ring.choose (-1 : ℤ) 2 = 1 := by
  simp only [Int.reduceNeg, Ring.choose_neg', Nat.cast_ofNat, Int.negOnePow_even _ even_two,
    Ring.multichoose_one, one_smul]

/-- `(1 choose 2) = 0` in `ℤ`. -/
lemma choose_one_two : Ring.choose (1 : ℤ) 2 = 0 := by
  rw [← Nat.cast_one (R := ℤ), Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by norm_num),
    Nat.cast_zero]

/-- (Test, corrected.) Binomial coefficients `λ^n m = (m choose n)` make `ℤ` a pre-λ-ring. -/
theorem exists_preLambdaRing_int_choose :
    ∃ P : PreLambdaRing ℤ, ∀ (n : ℕ) (m : ℤ), @PreLambdaRing.lambda ℤ _ P n m = Ring.choose m n :=
  ⟨binomialPreLambda, fun _ _ ↦ rfl⟩

/-- (Non-instance.) The trivial operations `λ^0 = 1`, `λ^1 = id`,
`λ^n = 0` for `n ≥ 2` do not make `ℤ` a pre-λ-ring: `λ^2(1 + 1)` would be `1`. -/
theorem not_preLambdaRing_trivial (P : PreLambdaRing ℤ) :
    @PreLambdaRing.lambda ℤ _ P ≠ fun n x ↦ if n = 0 then 1 else if n = 1 then x else 0 := by
  intro h
  have := @PreLambdaRing.lambda_add ℤ _ P 2 1 1
  rw [h] at this
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, mul_ite, mul_one, mul_zero,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.add_one_sub_one,
    one_ne_zero, zero_add, tsub_self, add_zero, zero_ne_one] at this

/-- (Agreement.) The identity of `ℤ` is a homomorphism of the binomial pre-λ-ring to itself. -/
theorem exists_preLambdaRingHom_id :
    ∃ φ : @PreLambdaRingHom ℤ ℤ _ _ binomialPreLambda binomialPreLambda,
      @PreLambdaRingHom.toRingHom ℤ ℤ _ _ binomialPreLambda binomialPreLambda φ = RingHom.id ℤ :=
  ⟨@PreLambdaRingHom.mk ℤ ℤ _ _ binomialPreLambda binomialPreLambda (RingHom.id ℤ)
    fun _ _ ↦ rfl, rfl⟩

/-- (Non-instance.) There is no homomorphism of pre-λ-rings from `ℤ` with `(1 + t)^m` to `ℤ`
with `(1 - t)^{-m}`: the only ring map is the identity, and `λ^2(1)` is `0`, resp. `1`. -/
theorem isEmpty_preLambdaRingHom_binomial_negBinomial :
    IsEmpty (@PreLambdaRingHom ℤ ℤ _ _ binomialPreLambda negBinomialPreLambda) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := @PreLambdaRingHom.map_lambda' ℤ ℤ _ _ binomialPreLambda negBinomialPreLambda φ 2 1
  set ψ := @PreLambdaRingHom.toRingHom ℤ ℤ _ _ binomialPreLambda negBinomialPreLambda φ
  change ψ (Ring.choose 1 2) = (-1) ^ 2 * Ring.choose (-ψ 1) 2 at h
  rw [map_one, choose_one_two, map_zero, choose_neg_one_two] at h
  norm_num at h

variable {A : Type*} [CommRing A]

/-- (Characterisation.) `evalSymmAtRoots f` evaluates `q(e_1, …, e_N)` at `e_i = (-1)^i a_i`. -/
theorem evalSymmAtRoots_aeval_esymm (f : A⟦X⟧) {N : ℕ} (q : MvPolynomial (Fin N) A) :
    evalSymmAtRoots f
        (MvPolynomial.aeval (fun i : Fin N ↦ MvPolynomial.esymm (Fin N) A (i.val + 1)) q) =
      MvPolynomial.aeval (fun i : Fin N ↦ (-1) ^ (i.val + 1) * coeff (i.val + 1) f) q := by
  have hinj : Function.Injective fun q : MvPolynomial (Fin N) A ↦
      (MvPolynomial.esymmAlgHom (Fin N) A N q : MvPolynomial (Fin N) A) :=
    Subtype.val_injective.comp
      (MvPolynomial.esymmAlgHom_injective A (by simp only [Fintype.card_fin, Std.le_refl]))
  rw [← MvPolynomial.esymmAlgHom_apply]
  exact congrArg (MvPolynomial.aeval fun i : Fin N ↦ (-1) ^ (i.val + 1) * coeff (i.val + 1) f)
    (Function.leftInverse_invFun hinj q)

/-- `evalSymmAtRoots` sends a constant polynomial `c` to `c`. -/
lemma evalSymmAtRoots_C (f : A⟦X⟧) {N : ℕ} (c : A) :
    evalSymmAtRoots f (MvPolynomial.C c : MvPolynomial (Fin N) A) = c := by
  simpa only [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, Algebra.algebraMap_self,
    RingHom.id_apply] using
    evalSymmAtRoots_aeval_esymm f (MvPolynomial.C c : MvPolynomial (Fin N) A)

/-- In two variables `e_2 = X_0 X_1`. -/
lemma esymm_fin_two_two :
    MvPolynomial.esymm (Fin 2) A 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [MvPolynomial.esymm, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} by decide,
    Finset.sum_singleton, Finset.prod_pair (by decide)]

/-- (Characterisation, degree 1.) `(f ∗ g)_1 = -a_1 b_1`; so `(1 - a t) ∗ (1 - b t)` has
coefficient `-ab` at `t`. -/
theorem coeff_one_lambdaMul (f g : Lambda A) :
    coeff 1 ((lambdaMul f g : A⟦X⟧ˣ) : A⟦X⟧) =
      -(coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) * coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧)) := by
  have h : coeff 1 (∏ i : Fin 1, rescale (MvPolynomial.X i : MvPolynomial (Fin 1) A)
      (PowerSeries.map MvPolynomial.C ((g : A⟦X⟧ˣ) : A⟦X⟧))) =
      MvPolynomial.aeval (fun i : Fin 1 ↦ MvPolynomial.esymm (Fin 1) A (i.val + 1))
        (MvPolynomial.C (coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧)) * MvPolynomial.X 0) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
      coeff_rescale, pow_one, coeff_map, Fin.val_eq_zero, zero_add, MvPolynomial.esymm_one,
      Finset.sum_singleton, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X]
    ring
  rw [lambdaMul, coeff_lambdaMk, if_neg one_ne_zero]
  rw [h, evalSymmAtRoots_aeval_esymm]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self_apply,
    Fin.val_zero]
  ring

/-- (Characterisation, degree 2.) `(f ∗ g)_2 = b_2 a_1^2 + (b_1^2 - 2 b_2) a_2`, the universal
formula from `∏_{i,j} (1 - ξ_i η_j t)`; symmetric in `f`, `g`. -/
theorem coeff_two_lambdaMul (f g : Lambda A) :
    coeff 2 ((lambdaMul f g : A⟦X⟧ˣ) : A⟦X⟧) =
      coeff 2 ((g : A⟦X⟧ˣ) : A⟦X⟧) * coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) ^ 2 +
        (coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧) ^ 2 - 2 * coeff 2 ((g : A⟦X⟧ˣ) : A⟦X⟧)) *
          coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  have hg : constantCoeff ((g : A⟦X⟧ˣ) : A⟦X⟧) = 1 := g.2
  have hg' : coeff 0 ((g : A⟦X⟧ˣ) : A⟦X⟧) = 1 := by rw [coeff_zero_eq_constantCoeff_apply, hg]
  have h : coeff 2 (∏ i : Fin 2, rescale (MvPolynomial.X i : MvPolynomial (Fin 2) A)
      (PowerSeries.map MvPolynomial.C ((g : A⟦X⟧ˣ) : A⟦X⟧))) =
      MvPolynomial.aeval (fun i : Fin 2 ↦ MvPolynomial.esymm (Fin 2) A (i.val + 1))
        (MvPolynomial.C (coeff 2 ((g : A⟦X⟧ˣ) : A⟦X⟧)) * MvPolynomial.X 0 ^ 2 +
          (MvPolynomial.C (coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧)) ^ 2 -
            2 * MvPolynomial.C (coeff 2 ((g : A⟦X⟧ˣ) : A⟦X⟧))) * MvPolynomial.X 1) := by
    simp only [Fin.prod_univ_two, Fin.isValue, coeff_mul, coeff_rescale, coeff_map,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, hg',
      MvPolynomial.C_1, mul_one, tsub_zero, one_mul, pow_one, Nat.add_one_sub_one, tsub_self,
      map_add, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_pow,
      MvPolynomial.aeval_X, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, MvPolynomial.esymm_one,
      Fin.sum_univ_two, map_sub, MvPolynomial.aeval_ofNat, Nat.mod_succ, esymm_fin_two_two]
    ring
  rw [lambdaMul, coeff_lambdaMk, if_neg two_ne_zero]
  rw [h, evalSymmAtRoots_aeval_esymm]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Algebra.algebraMap_self_apply, Fin.val_zero, Fin.val_one]
  ring

/-- (Degenerate case / unit.) `λ^0 f = 1 - t`, the unit element of `Λ(A)`. -/
theorem lambdaOp_zero (f : Lambda A) : lambdaOp 0 f = lambdaLinear A 1 := by
  apply Subtype.ext
  apply Units.ext
  ext n
  change coeff n ((lambdaOp 0 f : A⟦X⟧ˣ) : A⟦X⟧) = coeff n ((lambdaLinear A 1 : A⟦X⟧ˣ) : A⟦X⟧)
  simp only [lambdaOp, lambdaLinear, coeff_lambdaMk, Finset.powersetCard_zero,
    Finset.prod_singleton, Finset.prod_empty, map_one, one_mul]
  rw [show (1 - X : (MvPolynomial (Fin (n * 0)) A)⟦X⟧) = PowerSeries.map MvPolynomial.C (1 - X) by
    simp only [Nat.mul_zero, map_sub, map_one, map_X], coeff_map, evalSymmAtRoots_C]
  rcases n with _ | _ | n <;> simp only [↓reduceIte, zero_add, one_ne_zero, map_sub, coeff_one,
    coeff_X, zero_sub, Nat.add_eq_zero_iff, and_false, and_self, Nat.add_eq_right, sub_self]

/-- (Characterisation.) `λ^1 f` and `f` agree at `t`: `(λ^1 f)_1 = a_1`. -/
theorem coeff_one_lambdaOp_one (f : Lambda A) :
    coeff 1 ((lambdaOp 1 f : A⟦X⟧ˣ) : A⟦X⟧) = coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  have hS : (Finset.univ : Finset (Fin (1 * 1))).powersetCard 1 = {Finset.univ} := by decide
  have h : coeff 1 (∏ S ∈ (Finset.univ : Finset (Fin (1 * 1))).powersetCard 1,
      (1 - C (∏ i ∈ S, MvPolynomial.X i) * X : (MvPolynomial (Fin (1 * 1)) A)⟦X⟧)) =
      MvPolynomial.aeval (fun i : Fin (1 * 1) ↦ MvPolynomial.esymm (Fin (1 * 1)) A (i.val + 1))
        (-MvPolynomial.X ⟨0, by decide⟩ : MvPolynomial (Fin (1 * 1)) A) := by
    rw [hS, Finset.prod_singleton]
    simp only [map_neg, MvPolynomial.aeval_X, zero_add]
    rw [MvPolynomial.esymm]
    erw [hS]
    rw [Finset.sum_singleton]
    simp only [Nat.reduceMul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.prod_singleton, map_sub, coeff_one, one_ne_zero, ↓reduceIte, coeff_succ_mul_X,
      coeff_zero_C, zero_sub]
  rw [lambdaOp, coeff_lambdaMk, if_neg one_ne_zero]
  rw [h, evalSymmAtRoots_aeval_esymm]
  simp only [Nat.reduceMul, Fin.val_eq_zero, zero_add, pow_one, neg_mul, one_mul, Fin.zero_eta,
    Fin.isValue, MvPolynomial.aeval_eq_eval, map_neg, MvPolynomial.eval_X, neg_neg]

/-- `(λ^2 f)_1 = -a_2 = -e_2(ξ)`: for `f = (1 - a t)(1 - b t)`,
`λ^2 f = 1 - ab t`. -/
theorem coeff_one_lambdaOp_two (f : Lambda A) :
    coeff 1 ((lambdaOp 2 f : A⟦X⟧ˣ) : A⟦X⟧) = -coeff 2 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  have hS : (Finset.univ : Finset (Fin (1 * 2))).powersetCard 2 = {Finset.univ} := by decide
  have h : coeff 1 (∏ S ∈ (Finset.univ : Finset (Fin (1 * 2))).powersetCard 2,
      (1 - C (∏ i ∈ S, MvPolynomial.X i) * X : (MvPolynomial (Fin (1 * 2)) A)⟦X⟧)) =
      MvPolynomial.aeval (fun i : Fin (1 * 2) ↦ MvPolynomial.esymm (Fin (1 * 2)) A (i.val + 1))
        (-MvPolynomial.X ⟨1, by decide⟩ : MvPolynomial (Fin (1 * 2)) A) := by
    rw [hS, Finset.prod_singleton]
    simp only [map_neg, MvPolynomial.aeval_X]
    rw [MvPolynomial.esymm]
    erw [hS]
    rw [Finset.sum_singleton]
    simp only [Nat.reduceMul, Fin.prod_univ_two, Fin.isValue, map_mul, map_sub, coeff_one,
      one_ne_zero, ↓reduceIte, coeff_succ_mul_X, coeff_mul_C, coeff_zero_C, zero_sub]
  rw [lambdaOp, coeff_lambdaMk, if_neg one_ne_zero]
  rw [h, evalSymmAtRoots_aeval_esymm]
  simp only [Nat.reduceMul, Fin.mk_one, Fin.isValue, MvPolynomial.aeval_eq_eval, map_neg,
    MvPolynomial.eval_X, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.reduceAdd, even_two, Even.neg_pow,
    one_pow, one_mul]

section Special

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsLambdaRing R]

/-- (Characterisation.) In a λ-ring `λ^2(1) = 0`, since `L_R(1) = 1 - t`. -/
theorem lambda_two_one : PreLambdaRing.lambda 2 (1 : R) = 0 := by
  have h := congrArg (fun f : Lambda R ↦ coeff 2 ((f : R⟦X⟧ˣ) : R⟦X⟧))
    (IsLambdaRing.lambdaSeries_one (R := R))
  simpa only [PreLambdaRing.lambdaSeries, coeff_lambdaMk, OfNat.ofNat_ne_zero, ↓reduceIte, even_two,
    Even.neg_pow, one_pow, one_mul, lambdaLinear, OfNat.ofNat_ne_one] using h

/-- (Characterisation.) In a λ-ring
`λ^2(xy) = x^2 λ^2(y) + y^2 λ^2(x) - 2 λ^2(x) λ^2(y)`. -/
theorem lambda_two_mul (x y : R) :
    PreLambdaRing.lambda 2 (x * y) = x ^ 2 * PreLambdaRing.lambda 2 y +
      y ^ 2 * PreLambdaRing.lambda 2 x -
        2 * PreLambdaRing.lambda 2 x * PreLambdaRing.lambda 2 y := by
  have h := congrArg (fun f : Lambda R ↦ coeff 2 ((f : R⟦X⟧ˣ) : R⟦X⟧))
    (IsLambdaRing.lambdaSeries_mul x y)
  simp only [coeff_two_lambdaMul] at h
  simp only [PreLambdaRing.lambdaSeries, coeff_lambdaMk, PreLambdaRing.lambda_one] at h
  norm_num at h
  linear_combination h

end Special

/-- (Non-instance.) `ℤ` with `λ_t(m) = (1 - t)^{-m}` is a pre-λ-ring but not a λ-ring. -/
theorem not_isLambdaRing_negBinomial : ¬ @IsLambdaRing ℤ _ negBinomialPreLambda := by
  intro h
  have h2 := @lambda_two_one ℤ _ negBinomialPreLambda h
  change (-1) ^ 2 * Ring.choose (-1 : ℤ) 2 = 0 at h2
  rw [choose_neg_one_two] at h2
  norm_num at h2

section Adams

variable {R : Type*} [CommRing R] [PreLambdaRing R]

/-- `ψ^1 = id`. -/
theorem adams_one (x : R) : PreLambdaRing.adams 1 x = x := by
  have h0 := congrArg (coeff 0) (PreLambdaRing.lambdaSeries x : R⟦X⟧ˣ).mul_inv
  simp only [PreLambdaRing.adams, neg_mul, map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_derivative, PreLambdaRing.lambdaSeries, coeff_lambdaMk,
    coeff_one, coeff_X] at h0 ⊢
  norm_num [PreLambdaRing.lambda_one] at h0 ⊢
  linear_combination x * h0

/-- (Characterisation.) `ψ^2 x = x^2 - 2 λ^2 x`. -/
theorem adams_two (x : R) : PreLambdaRing.adams 2 x = x ^ 2 - 2 * PreLambdaRing.lambda 2 x := by
  have h0 := congrArg (coeff 0) (PreLambdaRing.lambdaSeries x : R⟦X⟧ˣ).mul_inv
  have h1 := congrArg (coeff 1) (PreLambdaRing.lambdaSeries x : R⟦X⟧ˣ).mul_inv
  simp only [PreLambdaRing.adams, neg_mul, map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_derivative, PreLambdaRing.lambdaSeries, coeff_lambdaMk,
    coeff_one, coeff_X] at h0 h1 ⊢
  norm_num [PreLambdaRing.lambda_one] at h0 h1 ⊢
  linear_combination x * h1 + (x ^ 2 - 2 * PreLambdaRing.lambda 2 x) * h0

end Adams

section Functor

variable (A) (B : CommAlgCat A)

/-- `λ_A(b) = 1 - b t` in `Λ(B)`. -/
theorem lambdaNatTrans_app (b : B) :
    (((show Lambda B from (lambdaNatTrans A).app B b) : B⟦X⟧ˣ) : B⟦X⟧) = 1 - C b * X := by
  ext n
  change coeff n ((lambdaMk (A := B) _ : B⟦X⟧ˣ) : B⟦X⟧) = _
  rw [coeff_lambdaMk]
  rcases n with _ | _ | n <;> simp only [↓reduceIte, coeff_zero_eq_constantCoeff, map_sub,
    map_mul, constantCoeff_C, constantCoeff_X, mul_zero, sub_zero, zero_add,
    one_ne_zero, coeff_one, coeff_succ_mul_X, coeff_zero_C, zero_sub, Nat.add_eq_zero_iff,
    and_false, and_self, Nat.add_eq_right, coeff_succ_C, sub_self]

/-- (Non-instance.) `λ_A` is a morphism of set-valued functors, not of groups: the sum
`λ_A(b) + λ_A(c)` in `Λ(B)` (a product of power series) has coefficient `bc` at `t^2`. -/
theorem coeff_two_lambdaNatTrans_mul (b c : B) :
    coeff 2 ((((show Lambda B from (lambdaNatTrans A).app B b) +
      (show Lambda B from (lambdaNatTrans A).app B c) : Lambda B) : B⟦X⟧ˣ) : B⟦X⟧) =
      b * c := by
  change coeff 2 (((show Lambda B from (lambdaNatTrans A).app B b) : B⟦X⟧ˣ) *
    ((show Lambda B from (lambdaNatTrans A).app B c) : B⟦X⟧ˣ) : B⟦X⟧) = b * c
  rw [lambdaNatTrans_app, lambdaNatTrans_app]
  simp only [coeff_mul, map_sub, coeff_one, coeff_X, mul_ite, mul_one, mul_zero,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, Finset.sum_range_succ,
    tsub_self, zero_ne_one, ↓reduceIte, add_zero, Nat.reduceAdd, Finset.range_one,
    Finset.sum_singleton, Finset.range_zero, zero_tsub, Finset.sum_const_zero, sub_zero, tsub_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.add_one_sub_one, coeff_succ_C, sub_self,
    one_ne_zero, coeff_zero_C, zero_sub, mul_neg, neg_mul, neg_neg, zero_add]

end Functor

end LambdaRingSanity

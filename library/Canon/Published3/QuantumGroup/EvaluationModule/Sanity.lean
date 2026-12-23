/-
Tests of the two-dimensional evaluation module.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeModule
import Canon.Published3.QuantumGroup.EvaluationModule
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple

/-!
# Tests for `Published3.QuantumAffine.evaluationRep`

* the matrices of the generators, and the formulas `x^+_r = (q a)^(-r) k^r x^+`,
  `x^-_r = (q a)^(-r) x^- k^r` of the evaluation homomorphism;
* the eigenvalues of the `h_r` on the highest weight vector;
* the module is irreducible, and its Drinfeld polynomial is `1 - a⁻¹ u`;
* different values of the spectral parameter give modules that are not isomorphic;
* at `q_1 = ±1` there is no such module.
-/

namespace Published3.QuantumAffine.EvaluationModuleSanity

open QuantumGroup QuantumGroup.QuantumAffine

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ) (hq : qPow C q 0 ^ 2 ≠ 1)

/-- Value. The matrices of the generators `x^±_{1,r}`, `k_1` and `c^{1/2}`. -/
theorem evaluationRep_generators (r : ℤ) :
    evaluationRep C q a hq (x C q 1 0 r) = !![0, (a : ℂ) ^ (-r); 0, 0] ∧
      evaluationRep C q a hq (x C q (-1) 0 r) = !![0, 0; (a : ℂ) ^ (-r), 0] ∧
      evaluationRep C q a hq (k C q 1 0) = !![(qPow C q 0 : ℂ), 0; 0, (qPow C q 0 : ℂ)⁻¹] ∧
      evaluationRep C q a hq (cHalf C q 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evaluationRep, x, freeX, evaluationGen]
  · simp [evaluationRep, x, freeX, evaluationGen]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evaluationRep, k, freeK, evaluationGen]
  · simp [evaluationRep, cHalf, freeC, evaluationGen]

/-- Property of the source. The module is the pull-back of the two-dimensional module of the finite
quantum group along the evaluation homomorphism: for `r = ± n` the generator `x^+_{1,r}` acts as
`(q a)^(-r) k_1^r x_1^+` and `x^-_{1,r}` as `(q a)^(-r) x_1^- k_1^r`. -/
theorem evaluationRep_x_eq (s : ℤˣ) (n : ℕ) :
    evaluationRep C q a hq (x C q 1 0 (s * n)) =
        ((qPow C q 0 : ℂ) * a) ^ (-(s * n : ℤ)) •
          evaluationRep C q a hq (k C q s 0 ^ n * x C q 1 0 0) ∧
      evaluationRep C q a hq (x C q (-1) 0 (s * n)) =
        ((qPow C q 0 : ℂ) * a) ^ (-(s * n : ℤ)) •
          evaluationRep C q a hq (x C q (-1) 0 0 * k C q s 0 ^ n) := by
  have hk : evaluationRep C q a hq (k C q s 0 ^ n) =
      .diagonal ![(qPow C q 0 : ℂ) ^ (s * n : ℤ), (qPow C q 0 : ℂ) ^ (-(s * n : ℤ))] := by
    have h : evaluationRep C q a hq (k C q s 0) =
        .diagonal ![(qPow C q 0 : ℂ) ^ (s : ℤ), (qPow C q 0 : ℂ) ^ (-(s : ℤ))] := by
      simp [evaluationRep, k, freeK, evaluationGen]
    rw [map_pow, h, Matrix.diagonal_pow]
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    fin_cases j
    · simp [zpow_mul]
    · simp [zpow_mul]
  have h0 : (qPow C q 0 : ℂ) ≠ 0 := (qPow C q 0).ne_zero
  rw [map_mul, map_mul, hk, (evaluationRep_generators C q a hq _).1,
    (evaluationRep_generators C q a hq _).1, (evaluationRep_generators C q a hq _).2.1,
    (evaluationRep_generators C q a hq _).2.1, mul_zpow]
  constructor
  · ext i j
    rw [Matrix.smul_apply, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  · ext i j
    rw [Matrix.smul_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp
    field_simp

/-- Property of the source. On the highest weight vector `v₀` the generator `h_{1,r}` has the
eigenvalue `q^(-r) a^(-r) [r]_q / r`. -/
theorem evaluationRep_h_mulVec (r : {r : ℤ // r ≠ 0}) :
    (evaluationRep C q a hq (h C q 0 r)).mulVec ![1, 0] =
      ((qPow C q 0 : ℂ) ^ (-r.1) * (a : ℂ) ^ (-r.1) * qInt (qPow C q 0) r.1 / r.1) • ![1, 0] := by
  ext i
  fin_cases i
  · simp [evaluationRep, h, freeH, evaluationGen, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
    ring
  · simp [evaluationRep, h, freeH, evaluationGen, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

/-- Property of the source. Every matrix is the action of an element of the algebra, so the module
is irreducible. -/
theorem evaluationRep_surjective : Function.Surjective (evaluationRep C q a hq) := by
  intro M
  have hE := (evaluationRep_generators C q a hq 0).1
  have hF := (evaluationRep_generators C q a hq 0).2.1
  refine ⟨M 0 0 • (x C q 1 0 0 * x C q (-1) 0 0) + M 0 1 • x C q 1 0 0 +
    (M 1 0 • x C q (-1) 0 0 + M 1 1 • (x C q (-1) 0 0 * x C q 1 0 0)), ?_⟩
  simp only [map_add, map_smul, map_mul, hE, hF]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Property. The representation agrees with the evaluation module `evalRep` of the lemma library,
whose parameter is the inverse one. -/
theorem evaluationRep_eq_evalRep (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0) :
    evaluationRep C q a hq = evalRep C q a⁻¹ hv := by
  refine algHom_ext fun g => ?_
  rw [evaluationRep, evalRep, QuantumAffine.lift_mk, QuantumAffine.lift_mk,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · simp [evaluationGen, evalGen]
  · simp only [evaluationGen, evalGen, inv_zpow']
    congr 1
    ring
  · rfl
  · rfl

/-- The evaluation module as a representation on `ℂ²`. -/
noncomputable def evaluationEnd : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.comp (evaluationRep C q a hq)

theorem evaluationEnd_apply (z : QuantumAffine C q) (w : Fin 2 → ℂ) :
    evaluationEnd C q a hq z w = (evaluationRep C q a hq z).mulVec w :=
  rfl

open Polynomial in
/-- Property of the source. The module is of type 1, and its Drinfeld polynomial is
`P_{1,a} = 1 - a⁻¹ u`. -/
theorem hasDrinfeldTuple_evaluationEnd :
    HasDrinfeldTuple C q (RepModule (evaluationEnd C q a hq))
      fun _ => 1 - Polynomial.C (a : ℂ)⁻¹ * X := by
  have hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0 := by
    intro h
    refine hq (Units.ext ?_)
    rw [pow_two, Units.val_mul, Units.val_one]
    nth_rewrite 2 [sub_eq_zero.1 h]
    exact Units.mul_inv _
  set ρ := evaluationEnd C q a hq with hρ
  have hc : ∀ w : RepModule ρ, cHalf C q 1 • w = w := fun w => by
    obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective w
    rw [RepModule.smul_of, hρ, evaluationEnd_apply, (evaluationRep_generators C q a hq 0).2.2.2,
      Matrix.one_mulVec]
  have hk : ∀ w : Fin 2 → ℂ, k C q 1 0 • RepModule.of ρ w =
      RepModule.of ρ ![(qPow C q 0 : ℂ) * w 0, (qPow C q 0 : ℂ)⁻¹ * w 1] := fun w => by
    rw [RepModule.smul_of, hρ, evaluationEnd_apply, (evaluationRep_generators C q a hq 0).2.2.1]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hphi : ∀ (s : ℤˣ) (n : ℕ), phi C q s 0 (s * n) • RepModule.of ρ ![1, 0] =
      (if n = 0 then ((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ) else ((s : ℤ) : ℂ) *
        ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * ((a⁻¹ ^ (s : ℤ) : ℂˣ) : ℂ) ^ n) •
          RepModule.of ρ ![1, 0] := fun s n => by
    rw [RepModule.smul_of, ← map_smul, hρ, evaluationEnd_apply,
      evaluationRep_eq_evalRep C q a hq hv, phi, evalRep, QuantumAffine.lift_mk, eval_freePhi]
    congr 1
    have h0 : ¬ (s : ℤ) * (s * n) < 0 := by
      rw [← mul_assoc]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    have h1 : (s : ℤ) * n = 0 ↔ n = 0 := by simp
    rw [if_neg h0]
    simp only [h1]
    split_ifs <;> ext i <;> fin_cases i <;>
      simp [evalGen, Matrix.mulVec_diagonal, Matrix.smul_mulVec, zpow_mul]
  refine ⟨fun _ => by simp, ⟨hc, eq_top_iff.2 fun w _ => ?_⟩,
    RepModule.of ρ ![1, 0], ⟨?_, hc _, fun i r => ?_, fun i => ⟨by simp [frPolynomial], ?_⟩⟩, ?_⟩
  · obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective w
    have hw : w = ![w 0, 0] + ![0, w 1] := by funext j; fin_cases j <;> simp
    rw [hw, map_add]
    refine add_mem (Submodule.mem_iSup_of_mem (fun _ => 1) fun i => ?_)
      (Submodule.mem_iSup_of_mem (fun _ => -1) fun i => ?_) <;>
    · rw [Subsingleton.elim i 0, hk, ← map_smul]
      congr 1
      funext j; fin_cases j <;> simp
  · exact (RepModule.of ρ).map_eq_zero_iff.not.2 fun h => by simpa using congrFun h 0
  · rw [Subsingleton.elim i 0, RepModule.smul_of, hρ, evaluationEnd_apply,
      (evaluationRep_generators C q a hq r).1, LinearEquiv.map_eq_zero_iff]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Subsingleton.elim i 0]
    have hP : frPolynomial C q 0 (1 - Polynomial.C (a : ℂ)⁻¹ * X) =
        1 - Polynomial.C (((a⁻¹ : ℂˣ) : ℂ) * (qPow C q 0 : ℂ)⁻¹) * X := by
      simp [frPolynomial, ← mul_assoc]
    obtain ⟨h1, h2⟩ := linear_series (qPow C q 0) a⁻¹
    beta_reduce
    rw [hP]
    exact ⟨fun s => PowerSeries.mk fun n => if n = 0 then ((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ)
        else ((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) *
          ((a⁻¹ ^ (s : ℤ) : ℂˣ) : ℂ) ^ n,
      fun s n => by rw [hphi, PowerSeries.coeff_mk], h1, h2⟩
  · refine eq_top_iff.2 fun w _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective w
    obtain ⟨z, hz⟩ := evaluationRep_surjective C q a hq !![w 0, 0; w 1, 0]
    refine ⟨z, ?_⟩
    rw [RepModule.smul_of, hρ, evaluationEnd_apply, hz]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Property. The evaluation modules with different spectral parameters are not isomorphic: an
invertible matrix that carries the one action to the other exists for `a = b` only. -/
theorem eq_of_intertwiner (b : ℂˣ) (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hg : ∀ z, g * evaluationRep C q a hq z = evaluationRep C q b hq z * g) : a = b := by
  have h0 := hg (x C q 1 0 0)
  have h1 := hg (x C q 1 0 (-1))
  rw [(evaluationRep_generators C q a hq _).1, (evaluationRep_generators C q b hq _).1] at h0 h1
  have e := congrFun (congrFun g.mul_inv 1) 1
  have e0 := congrFun (congrFun h0 0) 1
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h0 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e e0 e1 e2
  rw [e2, zero_mul, zero_add] at e
  have h2 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one e
  rw [e0, mul_comm] at e1
  exact Units.ext (mul_right_cancel₀ h2 e1)

/-- Non-example. For `q_1 = ±1` the matrices of the generators do not satisfy the relations. -/
theorem not_exists_algHom (h : qPow C q 0 ^ 2 = 1) : ¬ ∃ f : QuantumAffine C q →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ, f (x C q 1 0 0) = !![0, 1; 0, 0] ∧
      f (x C q (-1) 0 0) = !![0, 0; 1, 0] := by
  rintro ⟨f, h1, h2⟩
  have e := congrArg f (x_zero_commutator (C := C) (q := q) 0)
  have h0 : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) = 0 := sub_eq_zero.2
    (congrArg Units.val (eq_inv_of_mul_eq_one_left ((pow_two _).symm.trans h)))
  rw [h0, inv_zero, zero_smul, map_zero, map_sub, map_mul, map_mul, h1, h2] at e
  simpa using congrFun (congrFun e 0) 0

end Published3.QuantumAffine.EvaluationModuleSanity

import Canon.Lemmas.Analysis.SimplePoleResidue
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopUnique
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.SignCentral
import Canon.Lemmas.QuantumGroup.QuantumAffine.VectorSlThreeModule
import Canon.Lemmas.QuantumGroup.Yangian.TrivialActions
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Exists
import Canon.Lemmas.StatementNotions.MeromorphicTensor.SimultaneousRotation
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopAssoc
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FirstRotation

/-!
# Tests of the deformed Drinfeld tensor product over the quantum loop algebra

The product of two evaluation modules of quantum affine `sl(2)` at `q = 2` with `ζ = 3`, whose poles
are computed; another rotation gives another module; factors outside the source's category give
none; all products are finite-dimensional; the product exists for a generic parameter, is determined
by the identification and rotates with its factors. At rank two, for every `q` with `q² ≠ 1`, in
particular every `q` which is no root of unity, the vector module of quantum affine `sl(3)` times
the trivial line is that module with its spectral parameter multiplied by `ζ`, and the trivial line
times the vector module is that module unchanged.
-/

noncomputable section

open Filter Topology TensorProduct
open scoped ModuleCat Pointwise

namespace QuantumGroup.QuantumAffineDrinfeldTensorSanity

open QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.EvalTensor
open StatementNotions.MeromorphicTensor

/-- The modes of the currents on a factor. -/
theorem xModeOp_factor (s : ℤˣ) : xModeOp CartanDatum.slTwo two Factor s 0 =
    fun r : ℕ => (1 : ℂ) ^ r • mat (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
  funext r
  refine LinearMap.ext fun v => ?_
  rw [one_pow, one_smul]
  exact x_smul s r v

/-- The values of `x^±(u)/u` on a factor. -/
theorem value_xModeOp (s : ℤˣ) {u : ℂ} (hu : u ≠ 1) :
    RationalSeries.value (xModeOp CartanDatum.slTwo two Factor s 0) u =
      (u - 1)⁻¹ • mat (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]) := by
  rw [xModeOp_factor]
  exact RationalSeries.value_pow_smul 1 _ hu

/-- The pole of `x^±(u)` on a factor. -/
theorem poles_xModeOp (s : ℤˣ) :
    RationalSeries.poles (xModeOp CartanDatum.slTwo two Factor s 0) = {1} := by
  rw [xModeOp_factor]
  refine RationalSeries.poles_pow_smul 1 fun h => ?_
  rw [EmbeddingLike.map_eq_zero_iff] at h
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using congrFun (congrFun h 0) 1
  · simpa using congrFun (congrFun h 1) 0

/-- The value of `Ψ(u)` on a factor. -/
theorem psiField_factor {u : ℂ} (hu : u ≠ 1) :
    psiField CartanDatum.slTwo two Factor 0 u =
      mat !![2, 0; 0, 1 / 2] + ((3 / 2) * (u - 1)⁻¹) • mat !![1, 0; 0, -1] := by
  have hphi : ∀ n : ℕ, phiOp CartanDatum.slTwo two Factor 1 0 n =
      if n = 0 then mat !![2, 0; 0, 1 / 2] else (3 / 2 : ℂ) • mat !![1, 0; 0, -1] := fun n => by
    refine LinearMap.ext fun v => ?_
    change phi CartanDatum.slTwo two 1 0 (((1 : ℤˣ) : ℤ) * n) • v = _
    rw [phi_smul, eval_freePhi 1, if_neg (by simp), qPow_two]
    rcases n with _ | n
    · simp only [if_true, Nat.cast_zero, mul_zero]
      refine LinearMap.congr_fun (congrArg mat ?_) v
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [evalGen, qPow_two, Units.val_inv_eq_inv_val]
    · rw [if_neg (by simp; omega), if_neg (by omega), ← map_smul mat]
      refine LinearMap.congr_fun (congrArg mat ?_) v
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [Units.val_inv_eq_inv_val]
  rw [psiField, hphi, if_pos rfl,
    show (fun n => phiOp CartanDatum.slTwo two Factor 1 0 (n + 1)) =
        fun n : ℕ => (1 : ℂ) ^ n • ((3 / 2 : ℂ) • mat !![1, 0; 0, -1]) from funext fun n => by
      rw [hphi, if_neg n.succ_ne_zero, one_pow, one_smul],
    RationalSeries.value_pow_smul 1 _ hu, smul_smul, mul_comm (u - 1)⁻¹]

/-- The central element on a factor. -/
theorem cHalf_factor (v : Factor) : cHalf CartanDatum.slTwo two 1 • v = v := by
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
      (cHalf CartanDatum.slTwo two 1)) (v : Fin 2 → ℂ) = (v : Fin 2 → ℂ)
  rw [evalRep, cHalf, QuantumAffine.lift_mk, freeC, FreeAlgebra.lift_ι_apply, evalGen]
  exact Matrix.one_mulVec _

/-- **The poles of a factor**: `1` of `Ψ(u)` and `X^±(u)`, and `1/4`, `4` of `Ψ(u)⁻¹`. -/
theorem poleSet_factor :
    QuantumAffine.poleSet CartanDatum.slTwo two Factor = {1, 1 / 4, 4} := by
  have : Module.Finite ℂ Factor := inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  have hphi : (fun n => phiOp CartanDatum.slTwo two Factor 1 0 (n + 1)) =
      fun n : ℕ => (1 : ℂ) ^ n • ((3 / 2 : ℂ) • mat !![1, 0; 0, -1]) := funext fun n => by
    refine LinearMap.ext fun v => ?_
    change phi CartanDatum.slTwo two 1 0 (((1 : ℤˣ) : ℤ) * (n + 1 : ℕ)) • v = _
    rw [phi_smul, eval_freePhi 1, if_neg (by simp; positivity), qPow_two, if_neg (by simp; omega),
      one_pow, one_smul, ← map_smul mat]
    refine LinearMap.congr_fun (congrArg mat ?_) v
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Units.val_inv_eq_inv_val]
  have hp : RationalSeries.poles (fun n => phiOp CartanDatum.slTwo two Factor 1 0 (n + 1)) =
      {1} := by
    rw [hphi]
    refine RationalSeries.poles_pow_smul 1 fun h => ?_
    rw [smul_eq_zero, EmbeddingLike.map_eq_zero_iff] at h
    exact h.elim (by norm_num) fun h => by simpa using congrFun (congrFun h 0) 0
  have hinv : ∀ u ≠ (1 : ℂ), (u ∈ RationalSeries.poles (fun n => PowerSeries.coeff (n + 1)
      (Ring.inverse (PowerSeries.mk (phiOp CartanDatum.slTwo two Factor 1 0)))) ↔
        u = 1 / 4 ∨ u = 4) := fun u hu => by
    rw [← not_iff_not, inverse_mk_phiOp, ← GTL.isUnit_value_iff_notMem_poles
      (S := phiOp CartanDatum.slTwo two Factor 1 0) _ (by simp [phiOp, phi_zero, kUnit])
      (fun a b => commute_lsmul_phi_phi (fun v => cHalf_factor v) 1 1 0 0 _ _) (by simp [hp, hu])]
    rw [show phiOp CartanDatum.slTwo two Factor 1 0 0 + RationalSeries.value
      (fun n => phiOp CartanDatum.slTwo two Factor 1 0 (n + 1)) u =
        psiField CartanDatum.slTwo two Factor 0 u from rfl, psiField_factor hu, ← map_smul mat,
      ← map_add, MulEquiv.isUnit_map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_fin_two]
    have hz : u - 1 ≠ 0 := sub_ne_zero.2 hu
    have hA : (2 + 3 / 2 * (u - 1)⁻¹ = 0) ↔ u = 4⁻¹ := by
      field_simp
      constructor <;> intro e <;> linear_combination e
    have hB : (2⁻¹ = 3 / 2 * (u - 1)⁻¹) ↔ u = 4 := by
      field_simp
      constructor <;> intro e <;> linear_combination e
    simp [mul_neg, ← sub_eq_add_neg, sub_eq_zero, hA, hB]
  ext u
  simp only [QuantumAffine.poleSet, Set.mem_iUnion, Set.mem_union, Unique.exists_iff,
    Fin.default_eq_zero, hp, poles_xModeOp, exists_const, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  by_cases hu : u = 1
  · simp [hu]
  · simp [hu, hinv u hu]

/-- **Example.** The product of two evaluation modules at `1` with `q = 2` and `ζ = 3`. -/
theorem isDrinfeldTensor_evalTensor :
    IsDrinfeldTensor CartanDatum.slTwo two three ident where
  finiteDimensional := ⟨inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))⟩
  cHalf_smul_factors := ⟨cHalf_factor, cHalf_factor⟩
  disjoint_poleSet := by
    rw [poleSet_factor]
    norm_num [Set.smul_set_insert]
  cHalf_smul := EvalTensor.cHalf_smul
  phi_apply s i m v w := by
    obtain rfl := Subsingleton.elim i 0
    refine ident.symm.injective ?_
    rw [ident_symm_phi, LinearEquiv.symm_apply_apply]
    rfl
  xPlus_apply i k φ ψ v w := by
    obtain rfl := Subsingleton.elim i 0
    let f : ℂ → ℂ := fun z => z ^ k * (φ (mat !![2, 0; 0, 1 / 2] v) +
      3 / 2 * (z / 3 - 1)⁻¹ * φ (mat !![1, 0; 0, -1] v)) * ψ (mat !![0, 1; 0, 0] w)
    have hf : DifferentiableOn ℂ f (Metric.ball 1 1) := fun z hz =>
      DifferentiableAt.differentiableWithinAt <| by
        have h0 : z ≠ 0 := fun e => by
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        have h3 : z / 3 - 1 ≠ 0 := fun e => by
          rw [show z = 3 by linear_combination 3 * e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        fun_prop (disch := first | exact Or.inl h0 | exact h3)
    filter_upwards [Complex.eventually_residue_eq one_pos hf (g := fun z => z ^ k *
        φ (psiField CartanDatum.slTwo two Factor 0 (z / (three : ℂ)) v) *
        ψ (RationalSeries.value (xModeOp CartanDatum.slTwo two Factor 1 0) z w))
      fun z hz hz1 => by
        have : z / 3 ≠ 1 := fun e => by
          rw [show z = 3 by linear_combination 3 * e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        rw [Units.val_mk0, psiField_factor this, value_xModeOp 1 hz1]
        simp only [f, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
          if_true]
        ring] with ε hε
    rw [poles_xModeOp, finsum_mem_singleton, hε, ident_symm_xPlus, x_smul]
    have hP : mat !![-(1 / 4), 0; 0, 11 / 4] v =
        mat !![2, 0; 0, 1 / 2] v - (9 / 4 : ℂ) • mat !![1, 0; 0, -1] v := by
      rw [show (!![-(1 / 4), 0; 0, 11 / 4] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![2, 0; 0, 1 / 2] - (9 / 4 : ℂ) • !![1, 0; 0, -1] by
        ext a b; fin_cases a <;> fin_cases b <;> norm_num, map_sub, map_smul]
      rfl
    rw [hP]
    simp [f, dualDistrib_apply]
    norm_num
    ring
  xMinus_apply i k φ ψ v w := by
    obtain rfl := Subsingleton.elim i 0
    let f : ℂ → ℂ := fun z => z ^ k * φ (mat !![0, 0; 1, 0] v) *
      (ψ (mat !![2, 0; 0, 1 / 2] w) + 3 / 2 * (z - 1)⁻¹ * ψ (mat !![1, 0; 0, -1] w))
    have hf : DifferentiableOn ℂ f (Metric.ball 3 1) := fun z hz =>
      DifferentiableAt.differentiableWithinAt <| by
        have h0 : z ≠ 0 := fun e => by
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        have h1 : z - 1 ≠ 0 := fun e => by
          rw [sub_eq_zero] at e
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        fun_prop (disch := first | exact Or.inl h0 | exact h1)
    filter_upwards [Complex.eventually_residue_eq one_pos hf (g := fun z => z ^ k * (three : ℂ)⁻¹ *
        φ (RationalSeries.value (xModeOp CartanDatum.slTwo two Factor (-1) 0) (z / (three : ℂ)) v) *
        ψ (psiField CartanDatum.slTwo two Factor 0 z w))
      fun z hz hz3 => by
        have h1 : z ≠ 1 := fun e => by
          rw [e, Metric.mem_ball, dist_eq_norm] at hz
          norm_num at hz
        have h3 : z / 3 ≠ 1 := fun e => hz3 (by linear_combination 3 * e)
        rw [Units.val_mk0, psiField_factor h1, value_xModeOp (-1) h3,
          show z / 3 - 1 = (z - 3) / 3 by ring, inv_div]
        simp only [f, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
          show (-1 : ℤˣ) ≠ 1 by decide, if_false]
        field_simp] with ε hε
    rw [poles_xModeOp, finsum_mem_singleton, show ((three : ℂˣ) : ℂ) * 1 = 3 by simp, hε,
      ident_symm_xMinus, x_smul]
    have hQ : mat !![11 / 4, 0; 0, -(1 / 4)] w =
        mat !![2, 0; 0, 1 / 2] w + (3 / 4 : ℂ) • mat !![1, 0; 0, -1] w := by
      rw [show (!![11 / 4, 0; 0, -(1 / 4)] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![2, 0; 0, 1 / 2] + (3 / 4 : ℂ) • !![1, 0; 0, -1] by
        ext a b; fin_cases a <;> fin_cases b <;> norm_num, map_add, map_smul]
      rfl
    rw [hQ]
    simp [f, dualDistrib_apply]
    norm_num
    ring

/-- **Non-example.** At `ζ = 4` no module is the product: the pole `1/4` of `Ψ(u)⁻¹` rotates to
`1`. -/
theorem not_isDrinfeldTensor_four {U : Type} [AddCommGroup U] [Module ℂ U]
    [Module (QuantumAffine CartanDatum.slTwo two) U]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo two) U] (e : Factor ⊗[ℂ] Factor ≃ₗ[ℂ] U) :
    ¬ IsDrinfeldTensor CartanDatum.slTwo two (Units.mk0 4 (by norm_num)) e := fun h => by
  have := h.disjoint_poleSet
  rw [poleSet_factor] at this
  norm_num [Set.smul_set_insert] at this

open StatementNotions in
open scoped ModuleCat in
/-- **Rotating the first factor** multiplies the parameter: rotated by a square root `s` of `3`, it
has for `ζ = s` the product that it had for `ζ = 3`. Its poles are `s` times those of the second
factor; times `s` once more they avoid these. -/
theorem exists_isDrinfeldTensor_rotated {s : ℂˣ} (hs : s * s = three)
    {V : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo two)}
    (f : V ≃ₗ[QuantumAffine CartanDatum.slTwo two] Factor) :
    ∃ e : (rotatedModule CartanDatum.slTwo two s).obj V ⊗[ℂ] Factor ≃ₗ[ℂ] Product,
      IsDrinfeldTensor CartanDatum.slTwo two s e :=
  ⟨_, MeromorphicTensor.isDrinfeldTensor_rotate_left s (GTL.isDrinfeldTensor_congr
    (f := f.restrictScalars ℂ) (g := .refl ℂ Factor) (map_smul f) (fun _ _ => rfl)
    (hs ▸ isDrinfeldTensor_evalTensor))⟩

/-- On the line with `c^{1/2} = -1` the element `c^{1/2}` is not the identity. -/
theorem exists_cHalf_smul_ne : ∃ v : RepModule (signCentralEnd CartanDatum.slTwo two),
    cHalf CartanDatum.slTwo two 1 • v ≠ v := by
  refine ⟨RepModule.of (signCentralEnd CartanDatum.slTwo two) (1 : ℂ), fun h => ?_⟩
  rw [RepModule.smul_of, EmbeddingLike.apply_eq_iff_eq] at h
  simp [signCentralEnd, signCentralHom, cHalf, freeC, signCentralGen] at h
  norm_num at h

/-- **Non-example.** A trivial line is not a product of two lines on which `c^{1/2}` acts as `-1`,
though their currents vanish as its own do. -/
theorem not_isDrinfeldTensor_signCentral_factors :
    ¬ ∃ e : RepModule (signCentralEnd CartanDatum.slTwo two) ⊗[ℂ]
          RepModule (signCentralEnd CartanDatum.slTwo two) ≃ₗ[ℂ]
        RepModule (trivialEnd CartanDatum.slTwo two),
      IsDrinfeldTensor CartanDatum.slTwo two 1 e :=
  fun ⟨_, h⟩ => let ⟨v, hv⟩ := exists_cHalf_smul_ne; hv (h.cHalf_smul_factors.1 v)

/-- **Non-examples.** Nor is it a product of one such line and a trivial line, in either order. -/
theorem not_isDrinfeldTensor_signCentral_factor :
    (¬ ∃ e : RepModule (signCentralEnd CartanDatum.slTwo two) ⊗[ℂ]
          RepModule (trivialEnd CartanDatum.slTwo two) ≃ₗ[ℂ]
        RepModule (trivialEnd CartanDatum.slTwo two),
      IsDrinfeldTensor CartanDatum.slTwo two 1 e) ∧
    ¬ ∃ e : RepModule (trivialEnd CartanDatum.slTwo two) ⊗[ℂ]
          RepModule (signCentralEnd CartanDatum.slTwo two) ≃ₗ[ℂ]
        RepModule (trivialEnd CartanDatum.slTwo two),
      IsDrinfeldTensor CartanDatum.slTwo two 1 e :=
  let ⟨v, hv⟩ := exists_cHalf_smul_ne
  ⟨fun ⟨_, h⟩ => hv (h.cHalf_smul_factors.1 v), fun ⟨_, h⟩ => hv (h.cHalf_smul_factors.2 v)⟩

/-- **Deformed tensor products are finite-dimensional.** -/
theorem finite_of_isDrinfeldTensor {I : Type} {C : CartanDatum I} {q ζ : ℂˣ} {V W U : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] [AddCommGroup U]
    [Module ℂ U] [Module (QuantumAffine C q) U] [IsScalarTower ℂ (QuantumAffine C q) U]
    {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} (h : IsDrinfeldTensor C q ζ e) : FiniteDimensional ℂ U := by
  obtain ⟨_, _⟩ := h.finiteDimensional
  exact Module.Finite.equiv e

/-- **Non-example.** The polynomials with the trivial action, whose tensor square has it too, are
infinite-dimensional: this is no deformed tensor product. -/
theorem not_isDrinfeldTensor_polynomial :
    ¬ IsDrinfeldTensor (V := RepModule (trivialEndOn CartanDatum.slTwo two (Polynomial ℂ)))
      (W := RepModule (trivialEndOn CartanDatum.slTwo two (Polynomial ℂ)))
      CartanDatum.slTwo two 1
      (RepModule.of (trivialEndOn CartanDatum.slTwo two
        (RepModule (trivialEndOn CartanDatum.slTwo two (Polynomial ℂ)) ⊗[ℂ]
          RepModule (trivialEndOn CartanDatum.slTwo two (Polynomial ℂ))))) := fun h => by
  have : Module.Finite ℂ (Polynomial ℂ) := h.finiteDimensional.1
  exact Polynomial.not_finite this

/-- **Non-example.** The same module is not the product with `ζ = 1`. -/
theorem not_isDrinfeldTensor_evalTensor_one :
    ¬ IsDrinfeldTensor CartanDatum.slTwo two 1 ident := by
  intro h
  let φ : Module.Dual ℂ Factor := (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
  have e₀ : ∀ n : ℕ, φ (phi CartanDatum.slTwo two 1 0 (((1 : ℤˣ) : ℤ) * n) • top) =
      if n = 0 then 2 else 3 / 2 := fun n => by
    rw [phi_smul, eval_freePhi 1, if_neg (by simp), qPow_two]
    change Matrix.mulVec _ ![1, 0] 0 = _
    rcases n with _ | n
    · simp [evalGen, qPow_two, Matrix.mulVec, dotProduct]
    · rw [if_neg (by simp; omega)]
      norm_num [Units.val_inv_eq_inv_val, Matrix.mulVec, dotProduct]
  have h2 := congrArg (fun z => dualDistrib ℂ Factor Factor (φ ⊗ₜ φ) (ident.symm z))
    (h.phi_apply 1 0 1 top top)
  rw [ident_symm_phi, LinearEquiv.symm_apply_apply] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_smul,
    dualDistrib_apply, smul_eq_mul, phiOp, Algebra.lsmul_coe, e₀] at h2
  norm_num at h2

/-- **Non-example.** A line on which `c^{1/2}` acts as `-1` and the currents as `0` is not a product
of two trivial lines. -/
theorem not_isDrinfeldTensor_signCentral :
    ¬ ∃ e : RepModule (trivialEnd CartanDatum.slTwo two) ⊗[ℂ]
          RepModule (trivialEnd CartanDatum.slTwo two) ≃ₗ[ℂ]
        RepModule (signCentralEnd CartanDatum.slTwo two),
      IsDrinfeldTensor CartanDatum.slTwo two 1 e :=
  fun ⟨_, h⟩ => let ⟨v, hv⟩ := exists_cHalf_smul_ne; hv (h.cHalf_smul v)

/-- **The product is determined by the identification**, as soon as no `q_i` is `±1`: the action of
the whole algebra on `V ⊗ W` is the same for any two products. -/
theorem isDrinfeldTensor_unique {I : Type} {C : CartanDatum I} {q ζ : ℂˣ}
    (hq : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) {V W U U' : Type}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] [AddCommGroup U]
    [Module ℂ U] [Module (QuantumAffine C q) U] [IsScalarTower ℂ (QuantumAffine C q) U]
    [AddCommGroup U'] [Module ℂ U'] [Module (QuantumAffine C q) U']
    [IsScalarTower ℂ (QuantumAffine C q) U'] {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} {e' : V ⊗[ℂ] W ≃ₗ[ℂ] U'}
    (h : IsDrinfeldTensor C q ζ e) (h' : IsDrinfeldTensor C q ζ e') (a : QuantumAffine C q)
    (t : V ⊗[ℂ] W) : e.symm (a • e t) = e'.symm (a • e' t) :=
  have := h.finiteDimensional.1
  have := h.finiteDimensional.2
  GTL.isDrinfeldTensor_unique hq h h' a t

/-- **Any two finite-dimensional modules on which `c^{1/2}` acts as `1` have a product** for a
generic parameter `ζ = exp (2πi s)`, if `|q| ≠ 1`. -/
theorem eventually_exists_isDrinfeldTensor {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
    (hq : ‖(q : ℂ)‖ ≠ 1) (V W : ModuleCat.{0} (QuantumAffine C q)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) :
    ∀ᶠ s in codiscrete ℂ, ∃ (U : ModuleCat.{0} (QuantumAffine C q)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C q (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s))
        (Complex.exp_ne_zero _)) e :=
  eventually_exists_isDrinfeldTensor_loop hq V W hV hW

/-- **A rotation of both factors rotates the product**: `V(α) ⊗_ζ W(α) = (V ⊗_ζ W)(α)`. -/
theorem isDrinfeldTensor_rotate {I : Type} {C : CartanDatum I} {q ζ : ℂˣ} (α : ℂˣ)
    {V W U : ModuleCat.{0} (QuantumAffine C q)} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (h : IsDrinfeldTensor C q ζ e) :
    IsDrinfeldTensor C q ζ ((rotateTensorEquiv α V W).symm.trans (e.trans (rotateEquiv α U))) :=
  isDrinfeldTensor_rotatedModule α h

/-! ### Rank two: the vector module of `sl(3)` and the trivial line -/

section RankTwo

open YangianTrivial Matrix

variable {q : ℂˣ} (a : ℂˣ) (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- The trivial line of quantum affine `sl(3)`. -/
abbrev Line (q : ℂˣ) : Type :=
  RepModule (trivialEndOn (CartanDatum.typeA 2) q ℂ)

/-- The trivial line is augmented. -/
theorem isAugmented_line (q : ℂˣ) : IsAugmented (CartanDatum.typeA 2) q (Line q) := by
  refine ⟨fun s i k g => ?_, fun g => ?_, fun s i n g => ?_⟩ <;> rw [RepModule.smul_def]
  · simp [trivialEndOn, trivialHom, x, freeX, trivialGen]
    rfl
  · simp [trivialEndOn, trivialHom, cHalf, freeC, trivialGen]
    rfl
  · simp [trivialEndOn, trivialHom, phi, trivial_freePhi, delta]
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*] <;> rfl

/-- The vector module with the spectral parameter `a`. -/
abbrev Vector : Type :=
  RepModule (slThreeEnd a hv)

/-- The endomorphisms of the vector module given by matrices. -/
def vectorMat : Matrix (Fin 3) (Fin 3) ℂ →ₐ[ℂ] Module.End ℂ (Vector a hv) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).toAlgHom

/-- The modes of the currents of the vector module: one simple pole at each node. -/
theorem xModeOp_vector (s : ℤˣ) (i : Fin 2) :
    xModeOp (CartanDatum.typeA 2) q (Vector a hv) s i = fun r : ℕ =>
      (((a * q ^ (i : ℕ) : ℂˣ) : ℂ)) ^ r •
        vectorMat a hv (Matrix.single (slThreeRow s i) (slThreeCol s i) 1) := by
  funext r
  refine LinearMap.ext fun w => ?_
  rw [← map_smul]
  change slThreeEnd a hv (x _ q s i r) w = _
  simp [slThreeEnd, slThreeRep, vectorMat, x, freeX, slThreeGen, slThreeRow, slThreeCol,
    Matrix.smul_single]
  rfl

/-- The modes of all degrees. -/
theorem x_smul_vector (s : ℤˣ) (i : Fin 2) (k : ℤ) (w : Vector a hv) :
    x (CartanDatum.typeA 2) q s i k • w = ((a * q ^ (i : ℕ) : ℂˣ) : ℂ) ^ k •
      vectorMat a hv (Matrix.single (slThreeRow s i) (slThreeCol s i) 1) w := by
  rw [← LinearMap.smul_apply, ← map_smul]
  change slThreeEnd a hv (x _ q s i k) w = _
  simp [slThreeEnd, slThreeRep, vectorMat, x, freeX, slThreeGen, slThreeRow, slThreeCol,
    Matrix.smul_single, mul_zpow]
  rfl

/-- The value and the pole of a current of the vector module. -/
theorem poles_value_vector (s : ℤˣ) (i : Fin 2) :
    RationalSeries.poles (xModeOp (CartanDatum.typeA 2) q (Vector a hv) s i) =
        {((a * q ^ (i : ℕ) : ℂˣ) : ℂ)} ∧
      ∀ u ≠ ((a * q ^ (i : ℕ) : ℂˣ) : ℂ),
        RationalSeries.value (xModeOp (CartanDatum.typeA 2) q (Vector a hv) s i) u =
          (u - (a * q ^ (i : ℕ) : ℂˣ))⁻¹ •
            vectorMat a hv (Matrix.single (slThreeRow s i) (slThreeCol s i) 1) := by
  rw [xModeOp_vector]
  refine ⟨RationalSeries.poles_pow_smul _ fun h => ?_,
    fun u hu => RationalSeries.value_pow_smul _ _ hu⟩
  have h1 : Matrix.single (slThreeRow s i) (slThreeCol s i) (1 : ℂ) = 0 :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).injective (h.trans (map_zero _).symm)
  simpa using congrFun (congrFun h1 (slThreeRow s i)) (slThreeCol s i)

/-- The identity of the space, onto the module with the rotated parameter. -/
def rotate (ζ : ℂˣ) : Vector a hv ≃ₗ[ℂ] Vector (a * ζ) hv :=
  (RepModule.of (slThreeEnd a hv)).symm.trans (RepModule.of (slThreeEnd (a * ζ) hv))

/-- Rotating multiplies the modes of degree `m` of the currents by `ζ^m`. -/
theorem x_smul_rotate (ζ : ℂˣ) (s : ℤˣ) (i : Fin 2) (k : ℤ) (v : Vector a hv) :
    x (CartanDatum.typeA 2) q s i k • rotate a hv ζ v =
      rotate a hv ζ ((ζ : ℂ) ^ k • (x (CartanDatum.typeA 2) q s i k • v)) := by
  obtain ⟨u, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective v
  change x _ q s i k • RepModule.of (slThreeEnd (a * ζ) hv) u =
    RepModule.of (slThreeEnd (a * ζ) hv) (((ζ : ℂ) ^ k • slThreeEnd a hv (x _ q s i k)) u)
  rw [RepModule.smul_of]
  refine congrArg _ ?_
  rw [slThreeEnd, slThreeEnd, AlgHom.comp_apply, AlgHom.comp_apply, ← map_smul]
  refine LinearMap.congr_fun (congrArg _ ?_) u
  simp [slThreeRep, x, freeX, slThreeGen, Matrix.smul_single, mul_zpow]
  congr 1
  ring

/-- Rotating multiplies the modes of degree `m` of `Ψ` by `ζ^m`. -/
theorem phi_smul_rotate (ζ : ℂˣ) (s : ℤˣ) (i : Fin 2) (n : ℕ) (v : Vector a hv) :
    phi (CartanDatum.typeA 2) q s i ((s : ℤ) * n) • rotate a hv ζ v =
      rotate a hv ζ ((ζ : ℂ) ^ ((s : ℤ) * n) •
        (phi (CartanDatum.typeA 2) q s i ((s : ℤ) * n) • v)) := by
  obtain ⟨u, rfl⟩ := (RepModule.of (slThreeEnd a hv)).surjective v
  change phi _ q s i ((s : ℤ) * n) • RepModule.of (slThreeEnd (a * ζ) hv) u =
    RepModule.of (slThreeEnd (a * ζ) hv)
      (((ζ : ℂ) ^ ((s : ℤ) * n) • slThreeEnd a hv (phi _ q s i ((s : ℤ) * n))) u)
  rw [RepModule.smul_of]
  refine congrArg _ ?_
  rw [slThreeEnd, slThreeEnd, AlgHom.comp_apply, AlgHom.comp_apply, ← map_smul]
  refine LinearMap.congr_fun (congrArg _ ?_) u
  rw [slThreeRep, slThreeRep, phi, QuantumAffine.lift_mk, QuantumAffine.lift_mk, slThree_freePhi,
    slThree_freePhi]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [slThreeGen]
  · have h1 : ¬ (s : ℤ) * ((s : ℤ) * n) < 0 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    simp only [if_neg h1, if_neg (mul_ne_zero s.ne_zero (Int.natCast_ne_zero.2 hn)), smul_smul]
    congr 1
    simp [mul_zpow]
    ring

instance : Module.Finite ℂ (Vector a hv) := inferInstanceAs (Module.Finite ℂ (Fin 3 → ℂ))

instance (q : ℂˣ) : Module.Finite ℂ (Line q) := inferInstanceAs (Module.Finite ℂ ℂ)

/-- The base vector of the trivial line. -/
def lineOne (q : ℂˣ) : Line q :=
  RepModule.of _ (1 : ℂ)

/-- The trivial line is spanned by its base vector. -/
theorem exists_smul_lineOne (t : Line q) : ∃ c : ℂ, t = c • lineOne q := by
  obtain ⟨c, rfl⟩ := (RepModule.of (trivialEndOn (CartanDatum.typeA 2) q ℂ)).surjective t
  exact ⟨c, (congrArg _ (mul_one c).symm).trans (map_smul _ c (1 : ℂ))⟩

/-- `v ⊗ 1 ↦ v`, onto the module with the rotated parameter. -/
def lineRight (ζ : ℂˣ) : Vector a hv ⊗[ℂ] Line q ≃ₗ[ℂ] Vector (a * ζ) hv :=
  ((RepModule.of (trivialEndOn (CartanDatum.typeA 2) q ℂ)).symm.lTensor (Vector a hv)).trans
    ((TensorProduct.rid ℂ (Vector a hv)).trans (rotate a hv ζ))

/-- The value of the identification. -/
theorem lineRight_tmul (ζ : ℂˣ) (v : Vector a hv) (c : ℂ) :
    lineRight a hv ζ (v ⊗ₜ (c • lineOne q)) = c • rotate a hv ζ v := by
  simp [lineRight, lineOne]

/-- Its inverse. -/
theorem lineRight_symm_rotate (ζ : ℂˣ) (v : Vector a hv) :
    (lineRight a hv ζ).symm (rotate a hv ζ v) = v ⊗ₜ lineOne q := by
  rw [LinearEquiv.symm_apply_eq]
  simpa using (lineRight_tmul a hv ζ v 1).symm

/-- `1 ⊗ w ↦ w`. -/
def lineLeft : Line q ⊗[ℂ] Vector a hv ≃ₗ[ℂ] Vector a hv :=
  ((RepModule.of (trivialEndOn (CartanDatum.typeA 2) q ℂ)).symm.rTensor (Vector a hv)).trans
    (TensorProduct.lid ℂ (Vector a hv))

/-- The value of the identification. -/
theorem lineLeft_tmul (c : ℂ) (w : Vector a hv) :
    lineLeft a hv ((c • lineOne q) ⊗ₜ w) = c • w := by
  simp [lineLeft, lineOne]

/-- Its inverse. -/
theorem lineLeft_symm (w : Vector a hv) : (lineLeft a hv).symm w = lineOne q ⊗ₜ w := by
  rw [LinearEquiv.symm_apply_eq]
  simpa using (lineLeft_tmul a hv 1 w).symm

/-- `Ψ` on the trivial line is the identity. -/
theorem psiField_line (i : Fin 2) (z : ℂ) (t : Line q) :
    psiField (CartanDatum.typeA 2) q (Line q) i z t = t := by
  have h : ∀ n, phiOp (CartanDatum.typeA 2) q (Line q) 1 i (n + 1) = 0 := fun n =>
    LinearMap.ext fun t => ((isAugmented_line q).phi 1 i (n + 1) t).trans (by simp [delta])
  rw [psiField, value_zero h, add_zero]
  exact ((isAugmented_line q).phi 1 i 0 t).trans (by simp [delta])

/-- **Example at rank two.** For every `q` with `q² ≠ 1` the vector module of quantum affine
`sl(3)` times the trivial line is the vector module with the parameter multiplied by `ζ`. -/
theorem isDrinfeldTensor_vector_line (ζ : ℂˣ) :
    IsDrinfeldTensor (CartanDatum.typeA 2) q ζ (lineRight a hv ζ) where
  finiteDimensional := ⟨inferInstance, inferInstance⟩
  cHalf_smul_factors := ⟨slThree_cHalf_smul a hv, (isAugmented_line q).cHalf⟩
  disjoint_poleSet := by simp [(isAugmented_line q).poleSet_eq_empty]
  cHalf_smul := slThree_cHalf_smul (a * ζ) hv
  phi_apply s i m v w := by
    obtain ⟨c, rfl⟩ := exists_smul_lineOne w
    have hw : ∀ p, phiOp (CartanDatum.typeA 2) q (Line q) s i p (c • lineOne q) =
      delta p • (c • lineOne q) := fun p => (isAugmented_line q).phi s i p _
    rw [Finset.sum_eq_single_of_mem m (by simp) fun p hp hpm => by
      rw [hw, delta, if_neg (by simp at hp; omega)]; simp]
    rw [hw, Nat.sub_self, delta, if_pos rfl, one_smul, lineRight_tmul, map_smul, lineRight_tmul,
      smul_comm, phi_smul_rotate, map_smul, smul_comm]
    rfl
  xPlus_apply i k φ ψ v w := by
    refine Eventually.of_forall fun ε => ?_
    obtain ⟨c, rfl⟩ := exists_smul_lineOne w
    rw [poles_zero (c := xModeOp (CartanDatum.typeA 2) q (Line q) 1 i)
      fun r => LinearMap.ext fun w => (isAugmented_line q).x 1 i r w, finsum_mem_empty, add_zero,
      lineRight_tmul, smul_comm, x_smul_rotate, map_smul, lineRight_symm_rotate]
    simp only [map_smul, dualDistrib_apply, smul_eq_mul]
    ring
  xMinus_apply i k φ ψ v w := by
    obtain ⟨c, rfl⟩ := exists_smul_lineOne w
    obtain ⟨hpole, hval⟩ := poles_value_vector a hv (-1) i
    set b : ℂ := ((a * q ^ (i : ℕ) : ℂˣ) : ℂ) with hb
    have hb0 : (ζ : ℂ) * b ≠ 0 := mul_ne_zero ζ.ne_zero (Units.ne_zero _)
    set X : ℂ := φ (vectorMat a hv (Matrix.single (slThreeRow (-1) i) (slThreeCol (-1) i) 1) v) *
      ψ (c • lineOne q) with hX
    have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ k * X)
        (Metric.ball ((ζ : ℂ) * b) ‖(ζ : ℂ) * b‖) :=
      fun z hz => DifferentiableAt.differentiableWithinAt <| by
        have h0 : z ≠ 0 := fun e => by simp [e, dist_eq_norm] at hz
        fun_prop (disch := exact Or.inl h0)
    filter_upwards [Complex.eventually_residue_eq (norm_pos_iff.2 hb0) hf
      (g := fun z => z ^ k * (ζ : ℂ)⁻¹ *
        φ (RationalSeries.value (xModeOp (CartanDatum.typeA 2) q (Vector a hv) (-1) i) (z / ζ) v) *
        ψ (psiField (CartanDatum.typeA 2) q (Line q) i z (c • lineOne q)))
      fun z _ hz => by
        have h1 : z / ζ ≠ b := fun e => hz (by rw [← e]; field_simp)
        rw [hval _ h1, psiField_line, LinearMap.smul_apply, map_smul, smul_eq_mul, hX,
          show z / ζ - b = (z - ζ * b) / ζ by field_simp, inv_div]
        field_simp] with ε hε
    rw [hpole, finsum_mem_singleton, hε, (isAugmented_line q).x, map_zero, mul_zero, zero_add, hX,
      lineRight_tmul, smul_comm, x_smul_rotate, map_smul, lineRight_symm_rotate, x_smul_vector]
    simp only [map_smul, dualDistrib_apply, smul_eq_mul, ← hb, mul_zpow]
    ring

/-- **Example at rank two.** The trivial line times the vector module is the vector module,
whatever `ζ`: here `x^+` comes from the integral round its pole. -/
theorem isDrinfeldTensor_line_vector (ζ : ℂˣ) :
    IsDrinfeldTensor (CartanDatum.typeA 2) q ζ (lineLeft a hv) where
  finiteDimensional := ⟨inferInstance, inferInstance⟩
  cHalf_smul_factors := ⟨(isAugmented_line q).cHalf, slThree_cHalf_smul a hv⟩
  disjoint_poleSet := by simp [(isAugmented_line q).poleSet_eq_empty]
  cHalf_smul := slThree_cHalf_smul a hv
  phi_apply s i m v w := by
    obtain ⟨c, rfl⟩ := exists_smul_lineOne v
    have hp : ∀ p, phiOp (CartanDatum.typeA 2) q (Line q) s i p (c • lineOne q) =
      delta p • (c • lineOne q) := fun p => (isAugmented_line q).phi s i p _
    rw [Finset.sum_eq_single_of_mem 0 (by simp) fun p _ hp0 => by simp [hp, delta, hp0],
      hp, delta, if_pos rfl, one_smul, Nat.cast_zero, mul_zero, zpow_zero, one_smul, Nat.sub_zero,
      lineLeft_tmul, lineLeft_tmul, smul_comm]
    rfl
  xPlus_apply i k φ ψ v w := by
    obtain ⟨c, rfl⟩ := exists_smul_lineOne v
    obtain ⟨hpole, hval⟩ := poles_value_vector a hv 1 i
    set b : ℂ := ((a * q ^ (i : ℕ) : ℂˣ) : ℂ) with hb
    set X : ℂ := φ (c • lineOne q) *
      ψ (vectorMat a hv (Matrix.single (slThreeRow 1 i) (slThreeCol 1 i) 1) w) with hX
    have hf : DifferentiableOn ℂ (fun z : ℂ => z ^ k * X) (Metric.ball b ‖b‖) :=
      fun z hz => DifferentiableAt.differentiableWithinAt <| by
        have h0 : z ≠ 0 := fun e => by simp [e, dist_eq_norm] at hz
        fun_prop (disch := exact Or.inl h0)
    filter_upwards [Complex.eventually_residue_eq (norm_pos_iff.2 (Units.ne_zero _)) hf
      (g := fun z => z ^ k *
        φ (psiField (CartanDatum.typeA 2) q (Line q) i (z / ζ) (c • lineOne q)) *
        ψ (RationalSeries.value (xModeOp (CartanDatum.typeA 2) q (Vector a hv) 1 i) z w))
      fun z _ hz => by
        rw [hval _ hz, psiField_line]
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, hX]
        ring] with ε hε
    rw [hpole, finsum_mem_singleton, hε, (isAugmented_line q).x, map_zero, mul_zero, zero_mul,
      zero_add, hX, lineLeft_tmul, smul_comm, map_smul, lineLeft_symm, x_smul_vector]
    simp only [map_smul, dualDistrib_apply, smul_eq_mul, ← hb]
    ring
  xMinus_apply i k φ ψ v w := by
    refine Eventually.of_forall fun ε => ?_
    obtain ⟨c, rfl⟩ := exists_smul_lineOne v
    rw [poles_zero (c := xModeOp (CartanDatum.typeA 2) q (Line q) (-1) i)
      fun r => LinearMap.ext fun v => (isAugmented_line q).x (-1) i r v, finsum_mem_empty, add_zero,
      lineLeft_tmul, smul_comm, map_smul, lineLeft_symm]
    simp only [map_smul, dualDistrib_apply, smul_eq_mul]
    ring

/-- **Non-example at rank two.** For `ζ ≠ 1` the vector module with unchanged parameter is not the
vector module times the trivial line. -/
theorem not_isDrinfeldTensor_vector_line {ζ : ℂˣ} (hζ : ζ ≠ 1) :
    ¬ IsDrinfeldTensor (CartanDatum.typeA 2) q ζ
      ((TensorProduct.comm ℂ (Vector a hv) (Line q)).trans (lineLeft a hv)) := fun h => by
  set v : Vector a hv := RepModule.of _ (Pi.single 1 1 : Fin 3 → ℂ) with hv'
  obtain ⟨ε, hε⟩ := (h.xPlus_apply 0 1 ((LinearMap.proj 0 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ).comp
      (RepModule.of (slThreeEnd a hv)).symm.toLinearMap)
    (RepModule.of (trivialEndOn (CartanDatum.typeA 2) q ℂ)).symm.toLinearMap v (lineOne q)).exists
  have h1 : lineLeft a hv (lineOne q ⊗ₜ v) = v := by simpa using lineLeft_tmul a hv 1 v
  rw [poles_zero (c := xModeOp (CartanDatum.typeA 2) q (Line q) 1 0)
    fun r => LinearMap.ext fun w => (isAugmented_line q).x 1 0 r w, finsum_mem_empty, add_zero,
    LinearEquiv.trans_apply, TensorProduct.comm_tmul, h1, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, lineLeft_symm, TensorProduct.comm_symm_tmul] at hε
  have h2 : ((LinearMap.proj 0 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ).comp
      (RepModule.of (slThreeEnd a hv)).symm.toLinearMap) (x (CartanDatum.typeA 2) q 1 0 1 • v) =
        (a : ℂ) := by
    show slThreeEnd a hv (x _ q 1 0 1) (Pi.single 1 1 : Fin 3 → ℂ) 0 = (a : ℂ)
    simp [slThreeEnd, slThreeRep, x, freeX, slThreeGen, Matrix.single]
  simp only [dualDistrib_apply, h2, zpow_one, lineOne] at hε
  simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mul_one] at hε
  refine hζ (Units.ext (mul_right_cancel₀ a.ne_zero ?_))
  rw [Units.val_one, one_mul, ← hε]

/-- **The product at rank two is unique**: for `q² ≠ 1` every product of the vector module and the
trivial line is the rotated vector module. -/
theorem smul_eq_of_isDrinfeldTensor_vector_line (ζ : ℂˣ) {U : Type} [AddCommGroup U] [Module ℂ U]
    [Module (QuantumAffine (CartanDatum.typeA 2) q) U]
    [IsScalarTower ℂ (QuantumAffine (CartanDatum.typeA 2) q) U]
    {e : Vector a hv ⊗[ℂ] Line q ≃ₗ[ℂ] U} (h : IsDrinfeldTensor (CartanDatum.typeA 2) q ζ e)
    (y : QuantumAffine (CartanDatum.typeA 2) q) (t : Vector a hv ⊗[ℂ] Line q) :
    e.symm (y • e t) = (lineRight a hv ζ).symm (y • lineRight a hv ζ t) :=
  GTL.isDrinfeldTensor_unique (fun i => by rw [qPow_typeA_two]; exact hv) h
    (isDrinfeldTensor_vector_line a hv ζ) y t

end RankTwo

end QuantumGroup.QuantumAffineDrinfeldTensorSanity

end

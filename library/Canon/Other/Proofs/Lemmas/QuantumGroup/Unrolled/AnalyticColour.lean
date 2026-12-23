import Canon.Other.Proofs.Lemmas.Analysis.AnalyticLinearFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Braiding
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Analytic families of weight modules

A family of weight modules with carriers identified with one space is analytic at a parameter when
a basis of that space consists of weight vectors with analytic weights and the actions of `E` and
`F` are analytic. The pivot and the braiding of such families are analytic. The modules of highest
weight are analytic in their parameter, and so is the modified dimension off the integers.

## Main definitions

* `Canon.UnrolledWeightModule.IsAnalyticColour`

## Main results

* `Canon.UnrolledWeightModule.IsAnalyticColour.action_Kinv_pow`
* `Canon.UnrolledWeightModule.IsAnalyticColour.rMatrixBraiding`
* `Canon.UnrolledWeightModule.isAnalyticColour_highestWeightModule`
* `Canon.UnrolledWeightModule.isAnalyticColour_doublet`
* `Canon.UnrolledWeightModule.analyticAt_modifiedDim`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

/-- A product of two analytic families of vectors is analytic. -/
theorem analyticAt_apply_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] {z : ℂ} {x : ℂ → A} {y : ℂ → B}
    (hx : ∀ ψ : A →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun s => ψ (x s)) z)
    (hy : ∀ ψ : B →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun s => ψ (y s)) z) (ψ : A ⊗[ℂ] B →ₗ[ℂ] ℂ) :
    AnalyticAt ℂ (fun s => ψ (x s ⊗ₜ y s)) z := by
  let b := Module.finBasis ℂ A
  have e : (fun s => ψ (x s ⊗ₜ y s)) =
      fun s => ∑ i, b.coord i (x s) * (ψ ∘ₗ TensorProduct.mk ℂ A B (b i)) (y s) :=
    funext fun s => (congrArg (fun v => ψ (v ⊗ₜ y s)) (b.sum_repr (x s)).symm).trans (by
      simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, smul_eq_mul,
        Module.Basis.coord_apply, LinearMap.comp_apply, TensorProduct.mk_apply])
  rw [e]
  exact Finset.univ.analyticAt_fun_sum fun i _ => (hx _).mul (hy _)

namespace UnrolledQuantumGroup

/-- The power `q ^ x` is analytic. -/
theorem analyticAt_qPow (r : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun s => qPow r (f s)) z := by
  simp only [qPow]
  exact analyticAt_cexp.comp ((analyticAt_const.mul hf).div_const)

/-- The bracket is analytic. -/
theorem analyticAt_qBracket (r : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun s => qBracket r (f s)) z := by
  simp only [qBracket]
  exact (analyticAt_qPow r hf).sub (analyticAt_qPow r hf.neg)

end UnrolledQuantumGroup

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {z : ℂ} {A B : Type} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A family of weight modules on the space `A`: weight vectors forming a basis of `A` have
analytic weights and `E` and `F` act analytically. -/
def IsAnalyticColour (z : ℂ) (W : ℂ → UnrolledWeightModule r) (e : ∀ s, A ≃ₗ[ℂ] (W s).obj) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ A) (μ : Fin n → ℂ → ℂ), (∀ i, AnalyticAt ℂ (μ i) z) ∧
    (∀ s i, e s (b i) ∈ weightSpace (W s).obj (μ i s)) ∧
    (IsAnalyticFamily z fun s => (e s).symm.toLinearMap ∘ₗ
      (W s).obj.action E ∘ₗ (e s).toLinearMap) ∧
    IsAnalyticFamily z fun s => (e s).symm.toLinearMap ∘ₗ
      (W s).obj.action F ∘ₗ (e s).toLinearMap

variable {W : ℂ → UnrolledWeightModule r} {e : ∀ s, A ≃ₗ[ℂ] (W s).obj}
  {W' : ℂ → UnrolledWeightModule r} {e' : ∀ s, B ≃ₗ[ℂ] (W' s).obj}

theorem IsAnalyticColour.finiteDimensional (h : IsAnalyticColour z W e) :
    FiniteDimensional ℂ A :=
  let ⟨_, b, _⟩ := h
  b.finiteDimensional_of_finite

/-- Powers of an element acting analytically act analytically. -/
theorem isAnalyticFamily_action_pow [FiniteDimensional ℂ A] {u : UnrolledQuantumGroup.Carrier r}
    (hu : IsAnalyticFamily z fun s => (e s).symm.toLinearMap ∘ₗ
      (W s).obj.action u ∘ₗ (e s).toLinearMap) :
    ∀ m : ℕ, IsAnalyticFamily z fun s => (e s).symm.toLinearMap ∘ₗ
      (W s).obj.action (u ^ m) ∘ₗ (e s).toLinearMap
  | 0 => (isAnalyticFamily_const z LinearMap.id).congr fun s => LinearMap.ext fun x => by simp
  | m + 1 => (hu.comp (isAnalyticFamily_action_pow hu m)).congr fun s => LinearMap.ext fun x => by
    simp [pow_succ', map_mul]

/-- The pivots are analytic. -/
theorem IsAnalyticColour.action_Kinv_pow (h : IsAnalyticColour z W e) (m : ℕ) :
    IsAnalyticFamily z fun s => (e s).symm.toLinearMap ∘ₗ
      (W s).obj.action (Kinv ^ m) ∘ₗ (e s).toLinearMap := by
  obtain ⟨n, b, μ, hμ, hb, -, -⟩ := h
  refine IsAnalyticFamily.of_basis b fun i ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    UnrolledQuantumGroup.action_Kinv_pow (W _).property (hb _ i), map_smul,
    LinearEquiv.symm_apply_apply, smul_eq_mul]
  exact (analyticAt_qPow r (analyticAt_const.mul (hμ i)).neg).mul analyticAt_const

/-- The braiding of two analytic families is analytic. -/
theorem IsAnalyticColour.rMatrixBraiding (h : IsAnalyticColour z W e)
    (h' : IsAnalyticColour z W' e') :
    IsAnalyticFamily z fun s =>
      TensorProduct.map (e' s).symm.toLinearMap (e s).symm.toLinearMap ∘ₗ
        rMatrixBraiding (W s).obj (W' s).obj ∘ₗ
        TensorProduct.map (e s).toLinearMap (e' s).toLinearMap := by
  have := h.finiteDimensional
  have := h'.finiteDimensional
  obtain ⟨n, b, μ, hμ, hb, hE, -⟩ := h
  obtain ⟨n', b', μ', hμ', hb', -, hF⟩ := h'
  refine IsAnalyticFamily.of_basis (b.tensorProduct b') fun i ψ => ?_
  obtain ⟨i, j⟩ := i
  simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, rMatrixBraiding_tmul (hb _ i) (hb' _ j), map_sum, map_smul, smul_eq_mul]
  refine (Finset.range r).analyticAt_fun_sum fun m _ =>
    (analyticAt_const.mul (analyticAt_qPow r
      ((((hμ i).add analyticAt_const).mul ((hμ' j).sub analyticAt_const)).div_const))).mul ?_
  exact analyticAt_apply_tmul (fun φ => isAnalyticFamily_action_pow hF m (b' j) φ)
    (fun φ => isAnalyticFamily_action_pow hE m (b i) φ) ψ

/-- The modules of highest weight are analytic in their parameter. -/
theorem isAnalyticColour_highestWeightModule {a : ℂ → ℂ} (ha : AnalyticAt ℂ a z) :
    IsAnalyticColour (A := Fin r → ℂ) z (fun s => highestWeightModule r (a s))
      fun _ => LinearEquiv.refl ℂ (Fin r → ℂ) := by
  refine ⟨r, Pi.basisFun ℂ (Fin r), fun i s => hwWeight r (a s) i, fun i => ?_, fun s i => ?_,
    fun x ψ => ?_, fun x ψ => ?_⟩
  · simp only [hwWeight]
    exact ((ha.add analyticAt_const).sub analyticAt_const).sub analyticAt_const
  · rw [mem_weightSpace]
    show lift (hwE r _) (hwF r) _ _ _ (hw_rel r _) H _ = _
    rw [lift_H, Pi.basisFun_apply]
    exact hwDiag_single _ i
  · show AnalyticAt ℂ (fun s => ψ (lift (hwE r (a s)) (hwF r) _ _ _ (hw_rel r _) E x)) z
    simp only [lift_E]
    have e : (fun s => ψ (hwE r (a s) x)) =
        fun s => ∑ i, hwE r (a s) x i * ψ (Pi.single i 1) := funext fun s =>
      (congrArg ψ ((Pi.basisFun ℂ (Fin r)).sum_repr (hwE r (a s) x)).symm).trans (by
        simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, Pi.basisFun_apply])
    rw [e]
    refine Finset.univ.analyticAt_fun_sum fun i _ => AnalyticAt.mul ?_ analyticAt_const
    by_cases hi : (i : ℕ) + 1 < r
    · simp only [hwE, LinearMap.pi_apply, dif_pos hi, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, hwCoeff]
      exact (analyticAt_const.mul ((analyticAt_qBracket r
        ((ha.add analyticAt_const).sub analyticAt_const)).div_const)).mul analyticAt_const
    · simp only [hwE, LinearMap.pi_apply, dif_neg hi, LinearMap.zero_apply]
      exact analyticAt_const
  · show AnalyticAt ℂ (fun s => ψ (lift (hwE r (a s)) (hwF r) _ _ _ (hw_rel r _) F x)) z
    simp only [lift_F]
    exact analyticAt_const

/-- The two-dimensional module as a constant family. -/
theorem isAnalyticColour_doublet :
    IsAnalyticColour (A := Fin 2 → ℂ) z (fun _ => doublet r)
      fun _ => LinearEquiv.refl ℂ (Fin 2 → ℂ) := by
  refine ⟨2, Pi.basisFun ℂ (Fin 2), fun i _ => doubletWeight i, fun i => analyticAt_const,
    fun s i => ?_, fun x ψ => ?_, fun x ψ => ?_⟩
  · rw [mem_weightSpace]
    show lift doubletE doubletF _ _ _ (doublet_rel r) H _ = _
    rw [lift_H, Pi.basisFun_apply]
    exact hwDiag_single _ i
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ψ ((doublet r).obj.action E x)) z)
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ψ ((doublet r).obj.action F x)) z)

/-- The modified dimension is analytic off the integers. -/
theorem analyticAt_modifiedDim {a : ℂ → ℂ} (ha : AnalyticAt ℂ a z) (hz : ∀ n : ℤ, a z ≠ n) :
    AnalyticAt ℂ (fun s => modifiedDim r (a s)) z := by
  simp only [modifiedDim]
  refine analyticAt_const.mul ((Finset.range (r - 1)).analyticAt_fun_prod fun j _ =>
    analyticAt_const.div (analyticAt_qBracket r ((ha.add analyticAt_const).sub analyticAt_const))
      fun h => ?_)
  obtain ⟨n, hn⟩ := (qBracket_eq_zero_iff (NeZero.ne r)).1 h
  exact hz (r * n - r + (j + 1 : ℕ)) (by push_cast at hn ⊢; linear_combination hn)

end UnrolledWeightModule

end Canon

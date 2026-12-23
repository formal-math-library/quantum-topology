/-
Tests for the ribbon operator of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledRibbonOperator
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTwist
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledTwist

/-!
# Tests for `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonOperator`

* The operator on weight vectors: a sum of the vectors `F ^ n E ^ n v`; on a highest weight
  vector of weight `μ` it is the scalar `q ^ ((r - 1) μ - μ² / 2)`.
* The operator commutes with the action of the algebra and with the morphisms of weight
  modules, and is bijective.
* The operator is a ribbon element: on the dual module it is the transpose, and on a tensor
  product `X ⊗ Y`, followed by the double braiding `c_{Y,X} ∘ c_{X,Y}`, it is the tensor
  product of the operators of `X` and `Y`.
* Values: the scalar `q ^ (((r - 1)² - α²) / 2)` on the module `V_α`, the scalars on the
  simple modules `S_i` and on the one-dimensional modules, `i` on the module `S_1` at `r = 3`,
  the identity on the modules `σ ^ k` for `r` not divisible by `4`, and `-1` on `σ` for
  `r = 4`.
* Outside the source's range: the operator is zero at `r = 0`, and at `r = 1` it is
  `q ^ (-H² / 2)`, the scalar `exp (-π i μ² / 2)` on a weight vector of weight `μ`.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

variable {r : ℕ}

/-- The ribbon operator on a vector `v` of weight `μ`, as a combination of the vectors
`F ^ n E ^ n v`: the antipode gives `S(F ^ n) = (-K F) ^ n`, and the vector `E ^ n v` has weight
`μ + 2 n`. -/
theorem ribbonOperator_apply {V : WeightModuleB r} {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    ribbonOperator V v = ∑ n ∈ Finset.range r,
      (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
          CGP.qPow r (-(μ + 2 * n) ^ 2 / 2) *
          ((-1) ^ n * CGP.qPow r ((r - 1 : ℕ) * μ + (n * (μ + 2 * n) - n * (n + 1))))) •
        (V.obj.ρ F ^ n) ((V.obj.ρ E ^ n) v) :=
  ribbonSum_apply hv

/-- On a highest weight vector of weight `μ` the ribbon operator is the scalar
`q ^ ((r - 1) μ - μ² / 2)`. -/
theorem ribbonOperator_apply_of_E_apply_eq_zero [NeZero r] {V : WeightModuleB r} {μ : ℂ}
    {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (hE : V.obj.ρ E v = 0) :
    ribbonOperator V v = CGP.qPow r ((r - 1 : ℕ) * μ - μ ^ 2 / 2) • v :=
  ribbonSum_apply_of_E_apply_eq_zero hv hE

/-- The ribbon operator commutes with the action of every element of the algebra. -/
theorem isRepHom_ribbonOperator (V : WeightModuleB r) :
    Hopf.IsRepHom V.obj.ρ V.obj.ρ (ribbonOperator V) :=
  isRepHom_ribbonSum V

/-- The ribbon operator commutes with the morphisms of weight modules. -/
theorem comp_ribbonOperator {V W : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] W.obj.V}
    (hg : Hopf.IsRepHom V.obj.ρ W.obj.ρ g) :
    g ∘ₗ ribbonOperator V = ribbonOperator W ∘ₗ g :=
  comp_ribbonSum hg

/-- The ribbon operator is bijective. -/
theorem ribbonOperator_bijective [NeZero r] (V : WeightModuleB r) :
    Function.Bijective (ribbonOperator V) :=
  ribbonSum_bijective V

section Ribbon

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- The ribbon operator of the dual module `V^*` is the transpose of the ribbon operator of
`V`: it sends a linear form `φ` to `φ ∘ θ`. -/
theorem ribbonOperator_rightDual [NeZero r] (V : WeightModuleB r) (φ : Module.Dual ℂ V.obj.V) :
    ribbonOperator (Vᘁ : WeightModuleB r) φ = φ ∘ₗ ribbonOperator V :=
  LinearMap.ext fun v => ribbonSum_rightDual_apply (twist r)
    (fun W w => (ribbonOperatorEquiv W).apply_symm_apply w) V φ v

/-- The ribbon operator of a tensor product `X ⊗ Y`, followed by the double braiding
`c_{Y,X} ∘ c_{X,Y}`, is the tensor product of the ribbon operators of `X` and `Y`. -/
theorem ribbonOperator_tensorObj_apply [NeZero r] (X Y : WeightModuleB r) (x : X.obj.V)
    (y : Y.obj.V) :
    ((β_ X Y).hom ≫ (β_ Y X).hom).hom.1 (ribbonOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y)) =
      ribbonOperator X x ⊗ₜ[ℂ] ribbonOperator Y y := by
  have h := isTwist_of_ribbonSum (twist r)
    (fun W w => (ribbonOperatorEquiv W).apply_symm_apply w) X Y
  have h2 := congrArg (fun f => f.hom.1 (ribbonOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y))) h
  have h3 : ((twist r).hom.app (X ⊗ Y)).hom.1 (ribbonOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y)) =
      x ⊗ₜ[ℂ] y :=
    (ribbonOperatorEquiv (X ⊗ Y)).symm_apply_apply _
  have h4 : ∀ z : (X ⊗ Y).obj.V,
      TensorProduct.map (ribbonOperator X) (ribbonOperator Y)
        (((twist r).hom.app X ⊗ₘ (twist r).hom.app Y).hom.1 z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a b =>
      change TensorProduct.map (ribbonOperator X) (ribbonOperator Y)
        (((ribbonOperatorEquiv X).symm a) ⊗ₜ[ℂ] ((ribbonOperatorEquiv Y).symm b)) = _
      rw [TensorProduct.map_tmul]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) ((ribbonOperatorEquiv X).apply_symm_apply a)
        ((ribbonOperatorEquiv Y).apply_symm_apply b)
  have h5 : TensorProduct.map (ribbonOperator X) (ribbonOperator Y) (x ⊗ₜ[ℂ] y) =
      TensorProduct.map (ribbonOperator X) (ribbonOperator Y)
        (((twist r).hom.app X ⊗ₘ (twist r).hom.app Y).hom.1
          (((β_ X Y).hom ≫ (β_ Y X).hom).hom.1 (ribbonOperator (X ⊗ Y) (x ⊗ₜ[ℂ] y)))) :=
    congrArg (TensorProduct.map (ribbonOperator X) (ribbonOperator Y)) (h3.symm.trans h2)
  rw [h4, TensorProduct.map_tmul] at h5
  exact h5.symm

end Ribbon

/-- On the module `V_α`, of highest weight `α + r - 1`, the ribbon operator is the scalar
`q ^ (((r - 1)² - α²) / 2)`. -/
theorem ribbonOperator_typicalModule [NeZero r] (α : ℂ) :
    ribbonOperator (typicalModule r α) =
      CGP.qPow r ((((r : ℂ) - 1) ^ 2 - α ^ 2) / 2) • (1 : Module.End ℂ (Fin r → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := ribbonSum_highestWeightRep_single (hwCoeff_cast_self r (α + r - 1)) le_rfl j
  have hr : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  have he : ((r - 1 : ℕ) : ℂ) * (α + r - 1) - (α + r - 1) ^ 2 / 2 =
      (((r : ℂ) - 1) ^ 2 - α ^ 2) / 2 := by
    rw [hr]
    ring
  rw [he] at h
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- On the simple module `S_i`, of highest weight `i`, the ribbon operator is the scalar
`q ^ ((r - 1) i - i² / 2)`. -/
theorem ribbonOperator_standardModule [NeZero r] (i : Fin r) :
    ribbonOperator (standardModule r i) =
      CGP.qPow r ((r - 1 : ℕ) * (i : ℕ) - ((i : ℕ) : ℂ) ^ 2 / 2) •
        (1 : Module.End ℂ (Fin (Nat.succ i) → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := ribbonSum_highestWeightRep_single (hwCoeff_natCast_succ r i) i.2 j
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- On the one-dimensional module of weight `k r` the ribbon operator is the scalar
`q ^ ((r - 1) k r - (k r)² / 2)`. -/
theorem ribbonOperator_oneDimModule [NeZero r] (k : ℤ) :
    ribbonOperator (oneDimModule r k) =
      CGP.qPow r ((r - 1 : ℕ) * ((k : ℂ) * r) - ((k : ℂ) * r) ^ 2 / 2) •
        (1 : Module.End ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := ribbonSum_highestWeightRep_single (hwCoeff_intCast_mul_one (NeZero.ne r) k)
    NeZero.one_le j
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- For `r` not divisible by `4`, the ribbon operator is the identity on the modules `σ ^ k`. -/
theorem ribbonOperator_sigmaModule [NeZero r] (h4 : ¬ 4 ∣ r) (k : ℤ) :
    ribbonOperator (sigmaModule r k) = 1 := by
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  rw [ribbonOperator_oneDimModule, hr1]
  suffices h : ∃ m : ℤ, ((r : ℂ) - 1) * (((if Even r then k else 2 * k : ℤ) : ℂ) * r) -
      (((if Even r then k else 2 * k : ℤ) : ℂ) * r) ^ 2 / 2 = 2 * r * m by
    rw [(qPow_eq_one_iff (NeZero.ne r) _).2 h, one_smul]
  by_cases he : Even r
  · obtain ⟨s, hs⟩ := he
    have hs' : Odd s := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨t, ht⟩
      exact h4 ⟨t, by omega⟩
    obtain ⟨t, ht⟩ := hs'
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self k
    refine ⟨2 * t * k - t * k ^ 2 - c, ?_⟩
    have hc' : (k : ℂ) * (k - 1) = c + c := by exact_mod_cast hc
    rw [if_pos ⟨s, hs⟩, hs, ht]
    push_cast
    linear_combination (-(2 * (2 * (t : ℂ) + 1))) * hc'
  · refine ⟨(r - 1) * k - k ^ 2 * r, ?_⟩
    rw [if_neg he]
    push_cast
    ring

/-- At `r = 2` the ribbon operator is the identity on the module `σ`, of weight `2`. -/
theorem ribbonOperator_sigmaModule_two : ribbonOperator (sigmaModule 2 1) = 1 :=
  ribbonOperator_sigmaModule (by decide) 1

/-- At `r = 4` the ribbon operator is `-1` on the module `σ`, of weight `4`: the condition that
`4` does not divide `r` is needed for the twist of `σ` to be trivial. -/
theorem ribbonOperator_sigmaModule_four : ribbonOperator (sigmaModule 4 1) = -1 := by
  rw [ribbonOperator_oneDimModule]
  have h : CGP.qPow 4 (((4 - 1 : ℕ) : ℂ) * (((if Even 4 then 1 else 2 * 1 : ℤ) : ℂ) * (4 : ℕ)) -
      (((if Even 4 then 1 else 2 * 1 : ℤ) : ℂ) * (4 : ℕ)) ^ 2 / 2) = -1 := by
    rw [if_pos (by decide)]
    have h4 := CGP.qPow_cast_self (r := 4) (by norm_num)
    convert h4 using 2
    push_cast
    norm_num
  rw [h]
  exact neg_one_smul ℂ (1 : Module.End ℂ (Fin 1 → ℂ))

/-- At `r = 3` the ribbon operator is `i` on the two-dimensional simple module `S_1`. -/
theorem ribbonOperator_standardModule_three_one :
    ribbonOperator (standardModule 3 1) = Complex.I • 1 := by
  rw [ribbonOperator_standardModule]
  have h : ((3 - 1 : ℕ) : ℂ) * (((1 : Fin 3) : ℕ) : ℂ) - ((((1 : Fin 3) : ℕ) : ℂ)) ^ 2 / 2 =
      (3 : ℕ) / 2 := by
    push_cast
    norm_num
  rw [h, qPow_cast_self_div_two (by norm_num)]

/-- At `r = 0`, outside the source's range `r ≥ 2`, the sum is empty and the ribbon operator is
zero. -/
theorem ribbonOperator_zero (V : WeightModuleB 0) : ribbonOperator V = 0 := by
  simp [ribbonOperator]

/-- At `r = 1`, outside the source's range `r ≥ 2`, only the term `n = 0` of the sum is left:
the ribbon operator is `q ^ (-H² / 2)`. -/
theorem ribbonOperator_one (V : WeightModuleB 1) :
    ribbonOperator V =
      Module.End.spectralFun (V.obj.ρ H) (fun μ => CGP.qPow 1 (-μ ^ 2 / 2)) := by
  simp [ribbonOperator, CGP.qBraceFactorial, CGP.qPow]

/-- At `r = 1` the ribbon operator multiplies a weight vector of weight `μ` by
`q ^ (-μ² / 2) = exp (-π i μ² / 2)`. -/
theorem ribbonOperator_one_apply {V : WeightModuleB 1} {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    ribbonOperator V v = Complex.exp (-(Real.pi * Complex.I * (μ ^ 2 / 2))) • v := by
  rw [ribbonOperator_one, Module.End.spectralFun_apply_of_apply_eq_smul _ _ hv]
  congr 1
  rw [CGP.qPow, Nat.cast_one, div_one]
  congr 1
  ring

end WeightModuleB

end UnrolledSl2

end QuantumGroup

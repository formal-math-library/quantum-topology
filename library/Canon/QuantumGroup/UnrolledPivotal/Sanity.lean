/-
Tests of the pivotal structure of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.QuantumGroup.UnrolledPivotal
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.QuantumGroup.UnrolledPivotal
import Canon.QuantumGroup.UnrolledSimple
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of `QuantumGroup.UnrolledPivotal`

* The duality morphisms of the source: the evaluation on `V ⊗ V*` is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`,
  the coevaluation in `V* ⊗ V` is `1 ↦ ∑ vⱼ* ⊗ K ^ (r - 1) vⱼ`.
* The pivotal structure is the one of the braiding and the twist, with the same partial traces, and
  it is spherical.
* Values: at `r = 2` the highest weight vector of `V_α` gets the factor `q ^ (-(α + 1))`; the trace
  of `f` is that of `K ^ (1 - r) f`; the modules `V_α` have dimension `0`; the simple module of
  dimension `2` at `r = 3` has dimension `-1`.
* Failing: for the pivotal element `K` that dimension would be `1`.
-/

namespace QuantumGroup.UnrolledSl2.WeightModuleB.Sanity

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Value. The evaluation on `V ⊗ V*` is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`. -/
theorem evaluation_apply (V : WeightModuleB r) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    ((PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : WeightModuleB r) ≫
        ε_ (Vᘁ : WeightModuleB r) ((Vᘁ : WeightModuleB r)ᘁ : WeightModuleB r)).hom.1 (v ⊗ₜ[ℂ] φ) =
      φ ((V.obj.ρ Kinv ^ (r - 1)) v) := by
  rw [← map_pow]
  rfl

/-- The inverse of the pivotal isomorphism sends the evaluation at `v` to `K ^ (r - 1) v`. -/
theorem pivotalIso_inv_eval (V : WeightModuleB r) (v : V.obj.V) :
    (PivotalCategoryB.pivotalIso V).inv.hom.1 (Module.Dual.eval ℂ V.obj.V v) =
      (V.obj.ρ K ^ (r - 1)) v := by
  have h := LinearMap.congr_fun (Hopf.FDRep.pivotalIso_inv_val_comp_eval
    (isPivotalElem_Kinv_pow (NeZero.ne r)) V.obj) v
  refine h.trans ?_
  rw [← map_pow]
  refine congrArg (V.obj.ρ · v) ?_
  induction r - 1 with
  | zero => simp
  | succ n ih => rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, ih, antipode_Kinv, pow_succ']

/-- Value. The coevaluation in `V* ⊗ V` is `1 ↦ ∑ vⱼ* ⊗ K ^ (r - 1) vⱼ`. -/
theorem coevaluation_apply (V : WeightModuleB r) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    (η_ (Vᘁ : WeightModuleB r) ((Vᘁ : WeightModuleB r)ᘁ : WeightModuleB r) ≫
        (Vᘁ : WeightModuleB r) ◁ (PivotalCategoryB.pivotalIso V).inv).hom.1 (1 : ℂ) =
      ∑ i, b.coord i ⊗ₜ[ℂ] (V.obj.ρ K ^ (r - 1)) (b i) := by
  change TensorProduct.map LinearMap.id (PivotalCategoryB.pivotalIso V).inv.hom.1
    (coevaluation ℂ (Module.Dual ℂ V.obj.V) 1) = _
  rw [coevaluation_apply_one_eq_sum b.dualBasis, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, Module.Basis.coe_dualBasis,
    show b.dualBasis.coord i = Module.Dual.eval ℂ V.obj.V (b i) from ?_, pivotalIso_inv_eval]
  refine b.dualBasis.ext fun j => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Dual.eval_apply,
    Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  simp [eq_comm]

/-- Agreement. The pivotal structure is the one of the braiding and the twist of the source. -/
theorem eq_twistPivotal : (instPivotalCategory : PivotalCategoryB (WeightModuleB r)) =
    TensorCat.twistPivotal (twist r) isRibbon_twist.1 :=
  instPivotalCategory_eq_twistPivotal

/-- Agreement. The partial traces are those of the braiding and the twist. -/
theorem partialTrace_eq {V W : WeightModuleB r} (f : V ⊗ W ⟶ V ⊗ W) :
    TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f =
        ModifiedTrace.rightPartialTrace (twist r) W f ∧
      TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f =
        ModifiedTrace.leftPartialTrace (twist r) V f :=
  ⟨partialTracePlus_eq f, partialTraceMinus_eq f⟩

/-- Property. The left and the right traces agree. -/
theorem isSpherical : IsSpherical (WeightModuleB r) := by
  rw [instPivotalCategory_eq_twistPivotal]
  exact TensorCat.isSpherical_twistPivotal isRibbon_twist

/-- Value. The trace of an endomorphism `f` of a weight module is the trace of `K ^ (1 - r) f`. -/
theorem rightTrace_eq {V : WeightModuleB r} (f : V ⟶ V) :
    PivotalCategoryB.rightTrace f =
      LinearMap.trace ℂ V.obj.V (V.obj.ρ (Kinv ^ (r - 1)) ∘ₗ f.hom.1) • 𝟙 (𝟙_ (WeightModuleB r)) :=
  ObjectProperty.hom_ext _ (Hopf.FDRep.rightTrace_eq (isPivotalElem_Kinv_pow (NeZero.ne r)) f.hom)

/-- Value. The modules `V_α` have quantum dimension zero for `r ≥ 2`. -/
theorem rightTrace_typicalModule (hr : 1 < r) (α : ℂ) :
    PivotalCategoryB.rightTrace (𝟙 (typicalModule r α)) = (0 : ℂ) • 𝟙 (𝟙_ (WeightModuleB r)) := by
  rw [rightTrace_eq]
  congr 1
  have h : (typicalModule r α).obj.ρ (Kinv ^ (r - 1)) =
      Matrix.toLinAlgEquiv' (hwKinv r r (α + r - 1) ^ (r - 1)) := by
    rw [map_pow, map_pow]
    exact congrArg (· ^ (r - 1)) (highestWeightRep_Kinv _)
  have hz : IsPrimitiveRoot (CGP.qPow r 2) r := by
    convert Complex.isPrimitiveRoot_exp r (NeZero.ne r) using 1
    rw [CGP.qPow]
    ring_nf
  have hω : IsPrimitiveRoot (CGP.qPow r 2 ^ (r - 1)) r := by
    refine hz.pow_of_coprime _ ?_
    exact (Nat.coprime_self_sub_left hr.le).2 (Nat.coprime_one_left r)
  have hj (j : Fin r) : CGP.qPow r (-(α + r - 1 - 2 * ((j : ℕ) : ℂ))) ^ (r - 1) =
      CGP.qPow r (-(α + r - 1)) ^ (r - 1) * (CGP.qPow r 2 ^ (r - 1)) ^ (j : ℕ) := by
    rw [← pow_mul, mul_comm (r - 1), pow_mul, ← mul_pow]
    congr 1
    rw [CGP.qPow, CGP.qPow, CGP.qPow, ← Complex.exp_nat_mul, ← Complex.exp_add]
    ring_nf
  have h2 : LinearMap.trace ℂ (Fin r → ℂ)
      (Matrix.toLinAlgEquiv' (hwKinv r r (α + r - 1) ^ (r - 1))) = 0 := by
    rw [hwKinv, Matrix.diagonal_pow]
    refine (Matrix.trace_toLin'_eq _).trans ?_
    simp only [Matrix.trace_diagonal, Pi.pow_apply, hj]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (CGP.qPow r 2 ^ (r - 1)) ^ j) r,
      hω.geom_sum_eq_zero hr, mul_zero]
  refine Eq.trans (congrArg (LinearMap.trace ℂ (Fin r → ℂ)) ?_) h2
  exact h

/-- Value. At `r = 3` the simple module of dimension `2` has quantum dimension `q² + q⁻² = -1`. -/
theorem rightTrace_standardModule_three :
    PivotalCategoryB.rightTrace (𝟙 (standardModule 3 1)) = (-1 : ℂ) • 𝟙 (𝟙_ (WeightModuleB 3)) := by
  rw [rightTrace_eq]
  congr 1
  have h : (standardModule 3 1).obj.ρ (Kinv ^ (3 - 1)) =
      Matrix.toLinAlgEquiv' (hwKinv 3 2 ((1 : Fin 3) : ℕ) ^ 2) := by
    rw [map_pow, map_pow]
    exact congrArg (· ^ 2) (highestWeightRep_Kinv _)
  have hcos : CGP.qPow 3 (-1) + CGP.qPow 3 1 = 1 := by
    have h1 : CGP.qPow 3 1 = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
      rw [CGP.qPow]; push_cast; ring_nf
    have h2 : CGP.qPow 3 (-1) = Complex.exp (-(Real.pi / 3 : ℝ) * Complex.I) := by
      rw [CGP.qPow]; push_cast; ring_nf
    rw [h1, h2, add_comm, ← Complex.two_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have h2 : LinearMap.trace ℂ (Fin 2 → ℂ)
      (Matrix.toLinAlgEquiv' (hwKinv 3 2 ((1 : Fin 3) : ℕ) ^ 2)) = -1 := by
    rw [hwKinv, Matrix.diagonal_pow]
    refine (Matrix.trace_toLin'_eq _).trans ?_
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    have h1 : CGP.qPow 3 (-1) * CGP.qPow 3 1 = 1 := CGP.qPow_neg_mul_qPow _ _
    norm_num
    linear_combination (CGP.qPow 3 (-1) + CGP.qPow 3 1 + 1) * hcos - 2 * h1
  refine Eq.trans (congrArg (LinearMap.trace ℂ (Fin 2 → ℂ)) ?_) h2
  exact h

/-- Value. At `r = 2` the pivotal isomorphism of `V_α` reads the highest weight vector with the
factor `q ^ (-(α + 1))`. -/
theorem pivotalIso_typicalModule_two (α : ℂ) (φ : Module.Dual ℂ (Fin 2 → ℂ)) :
    (show Module.Dual ℂ (Module.Dual ℂ (Fin 2 → ℂ)) from
      (PivotalCategoryB.pivotalIso (typicalModule 2 α)).hom.hom.1 (Pi.single 0 1 : Fin 2 → ℂ)) φ =
      CGP.qPow 2 (-(α + 1)) * φ (Pi.single 0 1) := by
  have h1 : (typicalModule 2 α).obj.ρ Kinv (Pi.single 0 1 : Fin 2 → ℂ) =
      CGP.qPow 2 (-(α + 1)) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    rw [highestWeightRep_Kinv, Matrix.toLin'_apply, hwKinv, Matrix.diagonal_mulVec_single, mul_one]
    ext i
    (fin_cases i <;> simp)
    ring_nf
  have h2 : (typicalModule 2 α).obj.ρ (Kinv ^ (2 - 1)) (Pi.single 0 1 : Fin 2 → ℂ) =
      CGP.qPow 2 (-(α + 1)) • (Pi.single 0 1 : Fin 2 → ℂ) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    exact h1
  exact (congrArg φ h2).trans (map_smul φ _ _)

end

end QuantumGroup.UnrolledSl2.WeightModuleB.Sanity

import Canon.Other.Proofs.Lemmas.QuantumGroup.MinusOneBraided
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.DividedPowers

/-!
# Homogeneous elements of the form, and pairs of modules, at every parameter

An element of the integral form on which the `K i` act by conjugation through a degree shifts
weights by that degree at every parameter. On a pair of modules of type one the tensor square of
the form acts, and so does every function of the two weights.

## Main definitions

* `Canon.LusztigSpecialisation.pairAction`: the action of `U_A ⊗ U_A` on `V ⊗ W`.
* `Canon.LusztigSpecialisation.weightScalar`: a function of the weights of the two factors.

## Main statements

* `Canon.LusztigSpecialisation.ofForm_smul_mem_weightSpace_add`
* `Canon.LusztigSpecialisation.finite_setOf_shift`: only finitely many degrees join two weights.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace QuantumGroup

/-- An element that `K j` multiplies by `q_j ^ a` under conjugation moves past the binomial
elements of `j` by a shift of `a`. -/
lemma kBinom_mul_of_K_mul {u : GenericQuantumGroup D} {j : I} {a : ℤ}
    (h : K (single j 1) * u = (((qVar ^ D.d j) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (u * K (single j 1))) (c : ℤ) :
    ∀ t : ℕ, kBinom j c t * u = u * kBinom j (c + a) t
  | 0 => by simp [kBinom]
  | t + 1 => by
    have h' : K (-single j 1) * u = (((qVar ^ D.d j) ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (u * K (-single j 1)) := by
      have e := congrArg (fun z => K (-single j 1) * z * K (-single j 1)) h
      simp only [← mul_assoc, K_neg_mul_K, one_mul, mul_smul_comm, smul_mul_assoc] at e
      rw [mul_assoc, mul_assoc, K_mul_K_neg, mul_one] at e
      rw [e, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    rw [kBinom_succ, kBinom_succ, mul_assoc]
    simp only [smul_mul_assoc, sub_mul, Ki_eq, show D.rootLattice.root j = single j 1 from rfl,
      h, h', smul_smul, ← Units.val_mul, ← zpow_add]
    rw [← mul_assoc u, ← kBinom_mul_of_K_mul h c t, mul_assoc]
    congr 1
    simp only [mul_smul_comm, mul_sub]
    congr 5 <;> ring

end QuantumGroup

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]

variable (D) in
/-- An element of the form that the `K i` multiply under conjugation as an element of degree `δ`
is multiplied. -/
def IsHomogeneous (u : lusztigForm D) (δ : I →₀ ℤ) : Prop :=
  ∀ j, QuantumGroup.K (single j 1) * (u : GenericQuantumGroup D) =
    (((qVar ^ D.d j) ^ D.weightLattice.rootHom δ j : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      ((u : GenericQuantumGroup D) * QuantumGroup.K (single j 1))

/-- A homogeneous element shifts weights by its degree, at every parameter. -/
lemma ofForm_smul_mem_weightSpace_add {u : lusztigForm D} {δ : I →₀ ℤ} (hu : IsHomogeneous D u δ)
    {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) :
    ofForm D ζ u • v ∈ weightSpace D ζ V (μ + D.weightLattice.rootHom δ) := by
  refine mem_weightSpace.2 ⟨fun j => ?_, fun j t => ?_⟩
  · have e : lusztigForm.K D (single j 1) * u =
        (LaurentPolynomial.T ((D.d j : ℤ) * D.weightLattice.rootHom δ j) : LaurentPolynomial ℚ) •
          (u * lusztigForm.K D (single j 1)) := Subtype.ext (by
      rw [Subalgebra.coe_smul, QuantumGroup.laurent_smul_def, rationalLaurentHom_T, zpow_mul,
        zpow_natCast]
      exact hu j)
    rw [← mul_smul, ← map_mul, e, ofForm_smul, smul_assoc, map_mul, mul_smul,
      (mem_weightSpace.1 hv).1 j, smul_comm (ofForm D ζ _), evalLaurent_T, smul_smul,
      ← Units.val_mul, zpow_mul, zpow_natCast, ← zpow_add, Pi.add_apply, add_comm]
  · have e : lusztigForm.kBinom D j 0 t * u =
        u * lusztigForm.kBinom D j (0 + D.weightLattice.rootHom δ j) t :=
      Subtype.ext (QuantumGroup.kBinom_mul_of_K_mul (hu j) 0 t)
    rw [← mul_smul, ← map_mul, e, map_mul, mul_smul, kBinom_smul_of_mem hv, smul_comm,
      zero_add, Pi.add_apply]

section Weights

variable [FiniteDimensional k V]

/-- Only finitely many degrees lead from a weight of a module to a weight of it. -/
lemma finite_setOf_shift (hD : D.IsFiniteType) :
    {δ : I →₀ ℤ | ∃ μ, weightSpace D ζ V μ ≠ ⊥ ∧
      weightSpace D ζ V (μ + D.weightLattice.rootHom δ) ≠ ⊥}.Finite := by
  have hW := finite_weights (D := D) (ζ := ζ) (V := V)
  refine (hW.biUnion fun μ _ => (hW.preimage (f := fun δ => μ + D.weightLattice.rootHom δ)
    fun a _ b _ e => hD.rootHom_injective (add_left_cancel e))).subset ?_
  rintro δ ⟨μ, hμ, hμδ⟩
  exact Set.mem_biUnion hμ hμδ

omit [FiniteDimensional k V] in
/-- A homogeneous element whose degree joins no two weights acts by zero. -/
lemma ofForm_smul_eq_zero_of_shift (hV : IsTypeOne D ζ V) {u : lusztigForm D} {δ : I →₀ ℤ}
    (hu : IsHomogeneous D u δ) (hδ : ∀ μ, weightSpace D ζ V μ ≠ ⊥ →
      weightSpace D ζ V (μ + D.weightLattice.rootHom δ) = ⊥) (v : V) : ofForm D ζ u • v = 0 := by
  refine Submodule.iSup_induction (motive := fun v => ofForm D ζ u • v = 0) _
    (show v ∈ ⨆ μ, weightSpace D ζ V μ by rw [hV]; trivial) (fun μ v hv => ?_) (smul_zero _)
    (fun a b ha hb => by rw [smul_add, ha, hb, add_zero])
  by_cases h : weightSpace D ζ V μ = ⊥
  · rw [h, Submodule.mem_bot] at hv
    rw [hv, smul_zero]
  · have := ofForm_smul_mem_weightSpace_add hu hv
    rwa [hδ μ h, Submodule.mem_bot] at this

end Weights

section Pair

variable (D ζ V W) in
/-- The action of the tensor square of the form on `V ⊗ W`. -/
def pairAction : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D →+*
    Module.End k (V ⊗[k] W) :=
  letI : Algebra (LaurentPolynomial ℚ) (Module.End k (V ⊗[k] W)) :=
    RingHom.toAlgebra' ((algebraMap k _).comp (evalLaurent ζ)) fun c x => Algebra.commutes _ x
  let f : lusztigForm D →ₐ[LaurentPolynomial ℚ] Module.End k (V ⊗[k] W) :=
    AlgHom.mk' ((((Module.End.rTensorAlgHom k V W).comp
        (Algebra.lsmul k k V : LusztigSpecialisation D ζ →ₐ[k] Module.End k V)).toRingHom).comp
          (ofForm D ζ)) fun c u => by
      rw [Algebra.smul_def (A := Module.End k (V ⊗[k] W)), RingHom.algebraMap_toAlgebra']
      simp [ofForm_smul, Algebra.algebraMap_eq_smul_one]
  let g : lusztigForm D →ₐ[LaurentPolynomial ℚ] Module.End k (V ⊗[k] W) :=
    AlgHom.mk' ((((Module.End.lTensorAlgHom k W V).comp
        (Algebra.lsmul k k W : LusztigSpecialisation D ζ →ₐ[k] Module.End k W)).toRingHom).comp
          (ofForm D ζ)) fun c u => by
      rw [Algebra.smul_def (A := Module.End k (V ⊗[k] W)), RingHom.algebraMap_toAlgebra']
      simp [ofForm_smul, Algebra.algebraMap_eq_smul_one]
  (Algebra.TensorProduct.lift f g fun _ _ => TensorProduct.ext' fun _ _ => rfl).toRingHom

/-- The action of a pure tensor on a pure tensor. -/
@[simp] lemma pairAction_tmul (a b : lusztigForm D) (v : V) (w : W) :
    pairAction D ζ V W (a ⊗ₜ b) (v ⊗ₜ w) = (ofForm D ζ a • v) ⊗ₜ[k] (ofForm D ζ b • w) := by
  simp only [pairAction, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul]
  rfl

/-- Scalars of the form act through evaluation. -/
lemma pairAction_smul (c : LaurentPolynomial ℚ)
    (z : lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :
    pairAction D ζ V W (c • z) = evalLaurent ζ c • pairAction D ζ V W z := by
  refine TensorProduct.ext' fun v w => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [smul_tmul', pairAction_tmul, ofForm_smul, LinearMap.smul_apply, pairAction_tmul,
      smul_assoc, smul_tmul']
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, LinearMap.add_apply, hx, hy, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_add]

variable (hV : IsTypeOne D ζ V) (hW : IsTypeOne D ζ W)

/-- The operator multiplying `v ⊗ w` by a scalar of the weights of `v` and of `w`. -/
def weightScalar (f : (I → ℤ) → (I → ℤ) → k) : Module.End k (V ⊗[k] W) :=
  TensorProduct.lift (weightLift hV fun μ =>
    (TensorProduct.mk k V W).compl₂ (weightScale hW (f μ)) ∘ₗ (weightSpace D ζ V μ).subtype)

/-- The operator on weight vectors. -/
lemma weightScalar_tmul (f : (I → ℤ) → (I → ℤ) → k) {μ ν : I → ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace D ζ V μ) (hw : w ∈ weightSpace D ζ W ν) :
    weightScalar hV hW f (v ⊗ₜ w) = f μ ν • (v ⊗ₜ w) := by
  rw [weightScalar, TensorProduct.lift.tmul, weightLift_apply hV _ hv]
  simp [weightScale_apply hW _ hw]

/-- The operator of a nowhere vanishing function is bijective. -/
lemma bijective_weightScalar {f : (I → ℤ) → (I → ℤ) → k} (hf : ∀ μ ν, f μ ν ≠ 0) :
    Function.Bijective (weightScalar hV hW f) := by
  have h : ∀ f g : (I → ℤ) → (I → ℤ) → k, (∀ μ ν, f μ ν * g μ ν = 1) →
      weightScalar hV hW f ∘ₗ weightScalar hV hW g = LinearMap.id := fun f g hfg =>
    ext_weight_tmul hV hW fun μ v hv ν w hw => by
      rw [LinearMap.comp_apply, weightScalar_tmul hV hW g hv hw, map_smul,
        weightScalar_tmul hV hW f hv hw, smul_smul, mul_comm, hfg, one_smul, LinearMap.id_apply]
  refine Function.bijective_iff_has_inverse.2
    ⟨weightScalar hV hW fun μ ν => (f μ ν)⁻¹, LinearMap.congr_fun (h _ _ fun μ ν => ?_),
      LinearMap.congr_fun (h _ _ fun μ ν => ?_)⟩
  · exact inv_mul_cancel₀ (hf μ ν)
  · exact mul_inv_cancel₀ (hf μ ν)

end Pair

end LusztigSpecialisation

end Canon

end

/-
Tests of the constraints of the Drinfeld category of Drinfeld–Yetter modules.
-/
import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.Links.LieBialgebra.AffinePlane
import Canon.Published.LieBialgebra.Constraints
import Canon.Published.LieBialgebra.DrinfeldYetter.Sanity

/-!
# Tests of the constraints of the Drinfeld category

* The associativity constraint begins with `1 + (ħ² / 24) [Ω₁₂, Ω₂₃]`, and it is the usual one when
  the last of the three modules is trivial.
* The series for the inverses are the only ones that are inverse to the constraints.
* For the lines on which `x` acts by `c` and by `d` the braiding is the flip times `exp(ħ c d)`.
* On the tensor square of a certain plane the braiding is `1` on symmetric tensors and `-exp ħ` on
  skew ones, and on its third tensor power the associativity constraint is not the usual one.
-/

namespace Published.LieBialgebra.ConstraintsSanity

open DrinfeldYetterModule Sanity TensorProduct

section Constraints

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LieRingModule L U] [LieModule R L U]
  [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}
  (K : DrinfeldYetterModule B U) (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)
  [Algebra ℚ R] {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}

omit [Algebra ℚ R] [LieRingModule L W] [LieModule R L W] in
/-- The operator `Ω₁₂` acts on the first two factors. -/
theorem casimirOneTwo_tmul (u : U) (v : V) (w : W) :
    casimirOneTwo K M W (u ⊗ₜ (v ⊗ₜ w)) =
      TensorProduct.assoc R U V W (K.casimir M (u ⊗ₜ v) ⊗ₜ w) :=
  rfl

omit [Algebra ℚ R] [LieRingModule L U] [LieModule R L U] in
/-- The operator `Ω₂₃` acts on the last two factors. -/
theorem casimirTwoThree_tmul (u : U) (v : V) (w : W) :
    casimirTwoThree M N U (u ⊗ₜ (v ⊗ₜ w)) = u ⊗ₜ M.casimir N (v ⊗ₜ w) :=
  rfl

/-- The value of an associator on three modules begins with `1 + (ħ² / 24) [Ω₁₂, Ω₂₃]`. -/
theorem coeff_associatorSeries (hΦ : Associator.IsDrinfeldAssociator (1 : R) Φ) :
    PowerSeries.coeff 0 (associatorSeries Φ K M N) = 1 ∧
      PowerSeries.coeff 1 (associatorSeries Φ K M N) = 0 ∧
        PowerSeries.coeff 2 (associatorSeries Φ K M N) =
          ((24⁻¹ : ℚ) • (1 : R)) • (casimirOneTwo K M W * casimirTwoThree M N U -
            casimirTwoThree M N U * casimirOneTwo K M W) := by
  refine ⟨hΦ.coeff_zero_eval _ _, ?_, ?_⟩
  · rw [associatorSeries, Associator.coeff_eval,
      Associator.DrinfeldSanity.component_one_of_isDrinfeldAssociator hΦ, map_zero]
  · rw [associatorSeries, Associator.coeff_eval,
      Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator hΦ, one_pow, map_smul,
      map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    rfl

/-- When the last module is trivial, the associativity constraint is the usual one. -/
theorem assocHom_trivial {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    [LieModule.IsTrivial L W] : assocHom Φ K M (DrinfeldYetterModule.trivial B W) =
      FormalHom.const (TensorProduct.assoc R U V W).toLinearMap := by
  have h : casimirTwoThree M (DrinfeldYetterModule.trivial B W) U = 0 := by
    rw [casimirTwoThree, casimir_trivial, LinearMap.lTensor_zero]
  rw [assocHom, associatorSeries, h, hΦ.eval_left, FormalHom.ofSeries_one, FormalHom.const_id_comp]

/-- The inverse of the associativity constraint is the only series that is inverse to it. -/
theorem comp_assocHom_eq_iff {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (f : ℕ → (U ⊗[R] (V ⊗[R] W) →ₗ[R] (U ⊗[R] V) ⊗[R] W)) :
    FormalHom.comp f (assocHom Φ K M N) = FormalHom.const LinearMap.id ↔ f = assocInv Φ K M N := by
  refine ⟨fun h => ?_, fun h => h ▸ assocInv_comp_assocHom K M N hΦ⟩
  rw [← FormalHom.const_id_comp (assocInv Φ K M N), ← h, FormalHom.comp_assoc,
    assocHom_comp_assocInv K M N hΦ, FormalHom.comp_const_id]

/-- The inverse of the braiding is the only series that is inverse to it. -/
theorem comp_braidHom_eq_iff (f : ℕ → (W ⊗[R] V →ₗ[R] V ⊗[R] W)) :
    FormalHom.comp f (braidHom M N) = FormalHom.const LinearMap.id ↔ f = braidInv M N := by
  refine ⟨fun h => ?_, fun h => h ▸ braidInv_comp_braidHom M N⟩
  rw [← FormalHom.const_id_comp (braidInv M N), ← h, FormalHom.comp_assoc,
    braidHom_comp_braidInv M N, FormalHom.comp_const_id]

end Constraints

/-- The powers of the operator `Ω` on the tensor product of two lines. -/
theorem casimir_dy_pow (c d : ℚ) (n : ℕ) (v : Line c) (w : Line d) :
    ((Line.dy c).casimir (Line.dy d) ^ n : Module.End ℚ (Line c ⊗[ℚ] Line d)) (v ⊗ₜ w) =
      (2 * c * d) ^ n • (v ⊗ₜ w) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, Line.casimir_dy, smul_smul,
      pow_succ]

/-- For the lines on which `x` acts by `c` and by `d` the braiding is the flip times
`exp(ħ c d)`. -/
theorem braidHom_line (c d : ℚ) (n : ℕ) (v : Line c) (w : Line d) :
    braidHom (Line.dy c) (Line.dy d) n (v ⊗ₜ w) = ((c * d) ^ n / n.factorial) • (w ⊗ₜ v) := by
  rw [braidHom, FormalHom.const_comp, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    PowerSeries.coeff_halfExp, LinearMap.smul_apply, casimir_dy_pow, smul_smul, map_smul]
  congr 1
  have h : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [eq_ratCast, Rat.cast_id, mul_assoc 2 c d, mul_pow 2]
  field_simp

/-- The inverse braiding of the two lines is the flip times `exp(-ħ c d)`. -/
theorem braidInv_line (c d : ℚ) (n : ℕ) (v : Line c) (w : Line d) :
    braidInv (Line.dy c) (Line.dy d) n (w ⊗ₜ v) = ((-(c * d)) ^ n / n.factorial) • (v ⊗ₜ w) := by
  have h₁ : (-(Line.dy c).casimir (Line.dy d) : Module.End ℚ (Line c ⊗[ℚ] Line d)) ^ n =
      (-1 : ℚ) ^ n • ((Line.dy c).casimir (Line.dy d) ^ n : Module.End ℚ (Line c ⊗[ℚ] Line d)) := by
    rw [← neg_one_smul ℚ, smul_pow]
  rw [braidInv, FormalHom.comp_const, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    PowerSeries.coeff_halfExp, h₁, LinearEquiv.coe_coe, comm_symm_tmul, LinearMap.smul_apply,
    LinearMap.smul_apply, casimir_dy_pow, smul_smul, smul_smul]
  congr 1
  have h : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [eq_ratCast, Rat.cast_id, mul_assoc 2 c d, mul_pow 2, neg_pow (c * d)]
  field_simp

/-- On the skew tensors of the plane the braiding is `-exp ħ`. -/
theorem braidHom_plane_sub (n : ℕ) (v w : AffinePlane) :
    braidHom AffinePlane.dy AffinePlane.dy n (v ⊗ₜ w - w ⊗ₜ v) =
      -((n.factorial : ℚ)⁻¹ • (v ⊗ₜ w - w ⊗ₜ v)) := by
  have h : ((AffinePlane.dy.casimir AffinePlane.dy : Module.End ℚ (AffinePlane ⊗[ℚ] AffinePlane)) ^
      n) (v ⊗ₜ w - w ⊗ₜ v) = (2 : ℚ) ^ n • (v ⊗ₜ w - w ⊗ₜ v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, map_sub, AffinePlane.casimir_dy,
        AffinePlane.casimir_dy]
      module
  rw [braidHom, FormalHom.const_comp, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    PowerSeries.coeff_halfExp, LinearMap.smul_apply, h, smul_smul, map_smul, map_sub,
    LinearEquiv.coe_coe, comm_tmul, comm_tmul, ← neg_sub, smul_neg]
  congr 2
  rw [eq_ratCast, Rat.cast_id, mul_inv, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero n two_ne_zero)]

/-- On the symmetric tensors of the plane the braiding is the identity. -/
theorem braidHom_plane_add (n : ℕ) (v w : AffinePlane) :
    braidHom AffinePlane.dy AffinePlane.dy n (v ⊗ₜ w + w ⊗ₜ v) =
      if n = 0 then v ⊗ₜ w + w ⊗ₜ v else 0 := by
  have h : AffinePlane.dy.casimir AffinePlane.dy (v ⊗ₜ w + w ⊗ₜ v) = 0 := by
    rw [map_add, AffinePlane.casimir_dy, AffinePlane.casimir_dy, sub_add_sub_cancel, sub_self]
  rw [braidHom, FormalHom.const_comp, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    PowerSeries.coeff_halfExp, LinearMap.smul_apply, map_smul]
  cases n with
  | zero => simp [add_comm]
  | succ n =>
    have h' : ((AffinePlane.dy.casimir AffinePlane.dy :
        Module.End ℚ (AffinePlane ⊗[ℚ] AffinePlane)) ^ (n + 1)) (v ⊗ₜ w + w ⊗ₜ v) = 0 := by
      rw [pow_succ, Module.End.mul_apply, h, map_zero]
    rw [h', map_zero, smul_zero, if_neg n.succ_ne_zero]

/-- On the third tensor power of the plane the associativity constraint is not the usual one. -/
theorem coeff_two_associatorSeries_plane {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) :
    PowerSeries.coeff 2 (associatorSeries Φ AffinePlane.dy AffinePlane.dy AffinePlane.dy)
        (AffinePlane.e₁ ⊗ₜ (AffinePlane.e₁ ⊗ₜ AffinePlane.e₂)) =
      (24⁻¹ : ℚ) • (AffinePlane.e₂ ⊗ₜ (AffinePlane.e₁ ⊗ₜ AffinePlane.e₁) -
        AffinePlane.e₁ ⊗ₜ (AffinePlane.e₂ ⊗ₜ AffinePlane.e₁)) := by
  rw [(coeff_associatorSeries _ _ _ hΦ).2.2, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, casimirTwoThree_tmul, casimirOneTwo_tmul,
    AffinePlane.casimir_dy, AffinePlane.casimir_dy]
  simp [casimirOneTwo_tmul, AffinePlane.casimir_dy, tmul_sub, sub_tmul]

/-- The associativity constraint has the same term of degree two as the value of the associator. -/
theorem assocHom_plane {Φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : ℚ) Φ) :
    assocHom Φ AffinePlane.dy AffinePlane.dy AffinePlane.dy 2
        ((AffinePlane.e₁ ⊗ₜ AffinePlane.e₁) ⊗ₜ AffinePlane.e₂) =
      (24⁻¹ : ℚ) • (AffinePlane.e₂ ⊗ₜ (AffinePlane.e₁ ⊗ₜ AffinePlane.e₁) -
        AffinePlane.e₁ ⊗ₜ (AffinePlane.e₂ ⊗ₜ AffinePlane.e₁)) := by
  rw [assocHom, FormalHom.comp_const, LinearMap.comp_apply, FormalHom.ofSeries_apply,
    LinearEquiv.coe_coe, assoc_tmul, coeff_two_associatorSeries_plane hΦ]

end Published.LieBialgebra.ConstraintsSanity

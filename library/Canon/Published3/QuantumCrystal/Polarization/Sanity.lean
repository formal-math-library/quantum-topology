/-
Tests for the polarization of an integrable highest weight module.
-/
import Canon.Published3.QuantumCrystal.Polarization
import Canon.Lemmas.Crystal.WeightLatticeExamples
import Canon.Lemmas.Links3.QuantumCrystal.Polarization
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate

/-!
# Tests for the polarization of `V(λ)`

The polarization exists and is unique. The torus acts by self-adjoint operators, the adjoint of
`E_i` is `q_i⁻¹ t_i⁻¹ F_i`, and the form is nondegenerate with orthogonal weight spaces. Its value
on the vector `F_i u_λ` is computed.
-/

namespace Published3.QuantumCrystalPolarizationSanity

open _root_.QuantumGroup QuantumCrystal IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The element `q_i⁻¹ t_i E_i` of the quantum group, the adjoint of `F_i`, is `q_i E_i t_i`. -/
theorem smul_K_mul_E (i : I) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        (Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i) *
          Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i •
        (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i *
          Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (W.torusDatum.root i)) := by
  rw [Uq.K_mul_E, smul_smul, LatticeDatum.pairing_root, C.cartan_diag, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2
  ring

/-- A bilinear form is the polarization exactly when it is the form built in the grand loop. -/
theorem isPolarization_iff (B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)) :
    IsPolarization W lam hlam B ↔ B = loopForm W lam hlam := by
  constructor
  · exact fun h => eq_loopForm W lam hlam h.symm h.vector h.adjoint
  · rintro rfl
    exact ⟨loopForm_symm W lam hlam, loopForm_vector W lam hlam, loopForm_F_smul W lam hlam⟩

/-- `V(lam)` has exactly one polarization. -/
theorem existsUnique_isPolarization :
    ∃! B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam),
      IsPolarization W lam hlam B :=
  ⟨_, (isPolarization_iff W lam hlam _).mpr rfl, fun B h => (isPolarization_iff W lam hlam B).mp h⟩

variable {W lam hlam}

/-- The elements `q ^ h` of the torus act by self-adjoint operators: `(q ^ h x, y) = (x, q ^ h y)`.
-/
theorem K_smul_left {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (μ : P →+ ℤ) (x y : IntegrableModule W lam hlam) :
    B (Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum μ • x) y =
      B x (Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum μ • y) := by
  obtain rfl := (isPolarization_iff W lam hlam B).mp h
  rw [K_smul, K_smul]
  have key : RootForm.polarization C (labels W lam) ∘ₗ
      opTorus C (labels W lam) W.torusDatum (AddMonoidHom.eval lam) μ =
      (RootForm.polarization C (labels W lam)).compl₂
        (opTorus C (labels W lam) W.torusDatum (AddMonoidHom.eval lam) μ) := by
    refine ext_weightSpace C _ fun ν x hx => ?_
    refine ext_weightSpace C _ fun ν' y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, opTorus_of_mem C _ W.torusDatum _ μ hx,
      opTorus_of_mem C _ W.torusDatum _ μ hy, map_smul, map_smul, LinearMap.smul_apply]
    by_cases hν : ν = ν'
    · rw [hν]
    · rw [RootForm.polarization_eq_zero_of_mem_weightSpace C _ hx hy hν, smul_zero, smul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The adjoint of `E_i` is `q_i⁻¹ t_i⁻¹ F_i`. -/
theorem E_smul_left {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (i : I) (x y : IntegrableModule W lam hlam) :
    B (Uq.E (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • x) y =
      B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        Uq.K (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum
            (-W.torusDatum.root i) •
          Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i • y) := by
  obtain rfl := (isPolarization_iff W lam hlam B).mp h
  rw [E_smul, F_smul, K_smul]
  refine (RootForm.polarization_opE C (labels W lam) i x y).trans ?_
  rw [← opTorus_neg_root C _ W.torusDatum (eval_torus_root W lam hlam)]
  rfl

/-- The polarization is nondegenerate. -/
theorem eq_zero_of_forall_eq_zero
    {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (x : IntegrableModule W lam hlam) (hx : ∀ y, B x y = 0) :
    x = 0 := by
  rw [(isPolarization_iff W lam hlam B).mp h] at hx
  exact RootForm.eq_zero_of_polarization_eq_zero C (labels W lam) hx

/-- The value on `F_i u_lam` is `(F_i u_lam, F_i u_lam) = 1 + q_i² + ⋯ + q_i^(2 (n - 1))`, with
`n = ⟨h_i, lam⟩`. -/
theorem apply_F_vector {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (i : I) :
    B (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i •
          vector W lam hlam)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) W.torusDatum i •
          vector W lam hlam) =
      ∑ k ∈ Finset.range (W.coroot i lam).toNat, ((RatFunc.X : RatFunc ℚ) ^ (2 * C.d i)) ^ k := by
  obtain rfl := (isPolarization_iff W lam hlam B).mp h
  exact loopForm_F_vector W lam hlam i

/-- On the module of dimension three of the quantum group of `𝔰𝔩₂` (highest weight `2`), the value
on `F u` is `1 + q²`. -/
theorem typeAOne_apply_F_vector
    {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule WeightLattice.typeAOne 2
      ((WeightLattice.typeAOne_isDominant_iff 2).mpr zero_le_two))}
    (h : IsPolarization WeightLattice.typeAOne 2 _ B) :
    B (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          WeightLattice.typeAOne.torusDatum 0 • vector _ _ _)
        (Uq.F (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          WeightLattice.typeAOne.torusDatum 0 • vector _ _ _) = 1 + RatFunc.X ^ 2 := by
  rw [apply_F_vector h, WeightLattice.typeAOne_coroot_apply]
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, show Int.toNat 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- A multiple of the polarization by a scalar `c ≠ 1` is not the polarization. -/
theorem not_isPolarization_smul
    {B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (h : IsPolarization W lam hlam B) (c : RatFunc ℚ) (hc : c ≠ 1) :
    ¬ IsPolarization W lam hlam (c • B) := fun h' => hc <| by
  have h1 := h'.vector
  rwa [LinearMap.smul_apply, LinearMap.smul_apply, h.vector, smul_eq_mul, mul_one] at h1

end Published3.QuantumCrystalPolarizationSanity

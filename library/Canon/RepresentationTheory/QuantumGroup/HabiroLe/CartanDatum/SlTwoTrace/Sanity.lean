import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoTrace

noncomputable section

namespace SlTwoTraceSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp TensorProduct

attribute [local instance 2000] Semiring.toNatAlgebra Ring.toIntAlgebra

/-- The form `(a, b) ↦ c · a · b` on `ℤ[Unit]`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum of `sl₂` on one vertex, `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def sl2 : CartanDatum Unit where
  finite := inferInstance
  form := unitForm 2
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm 2) = unitForm 2 := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨1, one_pos, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The parameter of `sl₂` is `v`: the parameter `SlTwoModule.param sl2` equals `ratParam ℚ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  have h : (Matrix.of sl2.pairing) () () = 2 := by
    simp [CartanDatum.pairing, sl2, unitForm_single]
  rw [SlTwoModule.param, h]
  norm_num

/-- `v = X` in `ℚ(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem val_param_sl2 : ((SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := by
  rw [param_sl2]
  rfl

/-- `μ e_0 = v^{-2} e_0` on `V_3`: `μ = ρ_3(K_{-α})` and `e_0` has weight `2`; the reading
`μ = ρ_3(K_α)` would give `v² e_0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_three_zero :
    SlTwoTrace.muEquiv ℚ sl2 3 (Pi.single 0 1) =
      ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ • (Pi.single 0 1 : Fin 3 → RatFunc ℚ) := by
  rw [SlTwoTrace.muEquiv_single]
  congr 1
  rw [show (-1 : ℤ) * SlTwoModule.weight 3 0 = -(2 : ℕ) by decide, zpow_neg, zpow_natCast,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, val_param_sl2]

/-- `μ e_0 ≠ v² e_0` on `V_3`: a non-example for the reading `μ = ρ_3(K_α)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_three_zero_ne :
    SlTwoTrace.muEquiv ℚ sl2 3 (Pi.single 0 1) ≠ (RatFunc.X ^ 2 : RatFunc ℚ) • Pi.single 0 1 := by
  rw [muEquiv_three_zero]
  intro h
  have h0 := congrFun h 0
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 4 = 1 := by
    have := congrArg (· * RatFunc.X ^ 2) h0
    simp only [inv_mul_cancel₀ (pow_ne_zero 2 hX)] at this
    rw [← pow_add] at this
    exact this.symm
  have hp : (Polynomial.X ^ 4 - Polynomial.C 1 : Polynomial ℚ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1
  apply hp
  apply RatFunc.algebraMap_injective ℚ
  simp [RatFunc.algebraMap_X, h4]

/-- The commutant of `ρ_3` is the scalars (`exists_eq_smul_one_of_commute_rep` at `V_3`), for an
operator given only by its commuting with `ρ_3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem commutant_three (T : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ))
    (hT : ∀ x : UqRoot ℚ (Matrix.of sl2.pairing), Commute T (SlTwoModule.rep ℚ sl2 3 x)) :
    ∃ c : RatFunc ℚ, T = c • 1 :=
  SlTwoTrace.exists_eq_smul_one_of_commute_rep sl2 3 T hT

/-- `ρ_3(K_α)` is not a scalar (`e_0 ↦ v² e_0`, `e_2 ↦ v⁻² e_2`): commuting with `K_α` alone does
not make an operator scalar; Schur needs `F` too (a non-example).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_three_not_scalar :
    ¬ ∃ c : RatFunc ℚ, SlTwoModule.rep ℚ sl2 3 (K fun _ => 1) = c • 1 := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun S : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ) =>
    S (Pi.single 0 1) 0) hc
  have h2 := congrArg (fun S : Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ) =>
    S (Pi.single 2 1) 2) hc
  simp only [SlTwoTrace.rep_K_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h0 h2
  have e0 : (1 : ℤ) * SlTwoModule.weight 3 0 = 2 := by decide
  have e2 : (1 : ℤ) * SlTwoModule.weight 3 2 = -2 := by decide
  rw [e0, ← h2, e2] at h0
  have hu := Units.ext h0
  have h4 : (SlTwoModule.param (k := ℚ) sl2) ^ (2 * (2 : ℤ)) = 1 := by
    rw [two_mul, zpow_add]
    nth_rewrite 2 [hu]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  exact absurd (SlTwoTrace.eq_zero_of_param_zpow_two_mul sl2 h4) (by norm_num)

/-- Irreducibility at `V_3` (`rep_irreducible`): the line spanned by the lowest vector `e_2` is not
stable under `ρ_3(U_q(sl₂))`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem span_e2_not_stable :
    ¬ ∀ x : UqRoot ℚ (Matrix.of sl2.pairing), ∀ v ∈ Submodule.span (RatFunc ℚ) {(Pi.single 2 1 : Fin 3 → RatFunc ℚ)},
      SlTwoModule.rep ℚ sl2 3 x v ∈
        Submodule.span (RatFunc ℚ) {(Pi.single 2 1 : Fin 3 → RatFunc ℚ)} := by
  intro hW
  rcases SlTwoTrace.rep_irreducible sl2 3 _ hW with h | h
  · have hmem : (Pi.single 2 1 : Fin 3 → RatFunc ℚ) ∈
        Submodule.span (RatFunc ℚ) {(Pi.single 2 1 : Fin 3 → RatFunc ℚ)} :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at hmem
    have := congrFun hmem 2
    simp at this
  · have hmem : (Pi.single 0 1 : Fin 3 → RatFunc ℚ) ∈
        Submodule.span (RatFunc ℚ) {(Pi.single 2 1 : Fin 3 → RatFunc ℚ)} := by
      rw [h]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have := congrFun ha 0
    simp at this

/-- At `N = 2` the braiding `Ř_2` is `SlTwoBraiding.rLin` (for every rank-one datum; as in the
tests of `SlTwoRMatrix`, over `ℚ`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem braiding_two (D : CartanDatum Unit) :
    SlTwoRMatrix.braiding ℚ D 2 = SlTwoBraiding.rLin (SlTwoModule.param D) := by
  have hx := SlTwoModule.param_sub_inv_ne_zero (k := ℚ) D
  simp only [Units.val_inv_eq_inv_val] at hx
  obtain ⟨h00, h01, h10, h11⟩ := SlTwoBraiding.rLin_single (k := ℚ) (SlTwoModule.param D)
  obtain ⟨e0, e1⟩ := SlTwoBraiding.rep_E_single (k := ℚ) D ()
  obtain ⟨f0, f1⟩ := SlTwoBraiding.rep_F_single (k := ℚ) D ()
  have c1 : SlTwoRMatrix.thetaCoeff ((SlTwoModule.param (k := ℚ) D : (RatFunc ℚ)ˣ) : RatFunc ℚ) 1
      = (SlTwoModule.param (k := ℚ) D : RatFunc ℚ) -
        (SlTwoModule.param (k := ℚ) D : RatFunc ℚ)⁻¹ := by
    rw [SlTwoRMatrix.thetaCoeff, SlTwoRMatrix.thetaCoeff]
    simp only [zero_add, pow_one, pow_zero, one_mul, mul_one]
    rw [pow_two, mul_div_assoc, div_self hx, mul_one]
  have c0 : SlTwoRMatrix.thetaCoeff
      ((SlTwoModule.param (k := ℚ) D : (RatFunc ℚ)ˣ) : RatFunc ℚ) 0 = 1 := rfl
  have x00 : SlTwoRMatrix.cartanExp 2 0 0 = 1 := by decide
  have x01 : SlTwoRMatrix.cartanExp 2 0 1 = 0 := by decide
  have x10 : SlTwoRMatrix.cartanExp 2 1 0 = 0 := by decide
  have x11 : SlTwoRMatrix.cartanExp 2 1 1 = 1 := by decide
  refine ((Pi.basisFun (RatFunc ℚ) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [SlTwoBraiding.basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp only [SlTwoRMatrix.braiding, SlTwoRMatrix.theta, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, pow_zero, pow_one, Module.End.one_apply,
      e0, e1, f0, f1, tmul_zero, zero_tmul, smul_zero, add_zero, c0, c1, map_add, map_smul,
      SlTwoRMatrix.cartanPart_single, x00, x01, x10, x11, zpow_zero, zpow_one, Units.val_one,
      one_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, h00, h01, h10, h11,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Units.val_inv_eq_inv_val]
  abel

/-- The Yang–Baxter equation for `Ř_2` (from `SlTwoBraiding.rLin_yangBaxter`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem yangBaxter_two (D : CartanDatum Unit) :
    (TensorProduct.assoc (RatFunc ℚ) (Fin 2 → RatFunc ℚ) (Fin 2 → RatFunc ℚ)
          (Fin 2 → RatFunc ℚ)).conj
          ((SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.rTensor
            (Fin 2 → RatFunc ℚ)) *
        (SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.lTensor
          (Fin 2 → RatFunc ℚ) *
        (TensorProduct.assoc (RatFunc ℚ) (Fin 2 → RatFunc ℚ) (Fin 2 → RatFunc ℚ)
          (Fin 2 → RatFunc ℚ)).conj
          ((SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.rTensor
            (Fin 2 → RatFunc ℚ)) =
      (SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.lTensor
          (Fin 2 → RatFunc ℚ) *
        (TensorProduct.assoc (RatFunc ℚ) (Fin 2 → RatFunc ℚ) (Fin 2 → RatFunc ℚ)
          (Fin 2 → RatFunc ℚ)).conj
          ((SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.rTensor
            (Fin 2 → RatFunc ℚ)) *
        (SlTwoRMatrix.braidingEquiv ℚ D (by norm_num : 0 < 2)).toLinearMap.lTensor
          (Fin 2 → RatFunc ℚ) := by
  rw [SlTwoRMatrix.braidingEquiv_toLinearMap, braiding_two]
  exact SlTwoBraiding.rLin_yangBaxter _

/-- The non-example for `μ`: with `μ` read as `ρ_2(K_α)` (not `ρ_2(K_{-α})`) the twisted partial
trace of `Ř_2` is not a scalar: its entries `(0, 0)` and `(1, 1)` are `v² + 1 - v⁻²` and `1`.
See more: Murakami, An introduction to the volume conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
theorem partialTrace_wrong_mu_not_scalar :
    ¬ ∃ c : RatFunc ℚ,
      LinearMap.partialTrace (RatFunc ℚ) (Fin 2 → RatFunc ℚ) (Fin 2 → RatFunc ℚ)
        (SlTwoRMatrix.braiding ℚ sl2 2 *
          TensorProduct.map 1 (SlTwoModule.rep ℚ sl2 2 (K fun _ => 1))) = c • 1 := by
  rintro ⟨c, hc⟩
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨h00, h01, h10, h11⟩ := SlTwoBraiding.rLin_single (k := ℚ) (SlTwoModule.param sl2)
  obtain ⟨k0, k1⟩ := SlTwoBraiding.rep_K_single (k := ℚ) sl2 (fun _ => 1)
  have hval : ∀ i : Fin 2,
      LinearMap.partialTrace (RatFunc ℚ) (Fin 2 → RatFunc ℚ) (Fin 2 → RatFunc ℚ)
        (SlTwoRMatrix.braiding ℚ sl2 2 *
          TensorProduct.map 1 (SlTwoModule.rep ℚ sl2 2 (K fun _ => 1))) (Pi.single i 1) i = c := by
    intro i
    rw [hc]
    simp
  have v0 := hval 0
  have v1 := hval 1
  rw [SlTwoTrace.partialTrace_single_apply, Fin.sum_univ_two] at v0 v1
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply, k0, k1,
    tmul_smul, map_smul, braiding_two, h00, h01, h10, h11, map_add, smul_add] at v0 v1
  simp only [← SlTwoRMatrix.basisFun_tensor_apply, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, Fin.isValue] at v0 v1
  norm_num [val_param_sl2, zpow_neg, Units.val_inv_eq_inv_val] at v0 v1
  rw [← v1] at v0
  have h4 : (RatFunc.X : RatFunc ℚ) ^ 4 = 1 := by
    field_simp at v0
    linear_combination v0
  have hp : (Polynomial.X ^ 4 - Polynomial.C 1 : Polynomial ℚ) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1
  apply hp
  apply RatFunc.algebraMap_injective ℚ
  simp [RatFunc.algebraMap_X, h4]

end SlTwoTraceSanity

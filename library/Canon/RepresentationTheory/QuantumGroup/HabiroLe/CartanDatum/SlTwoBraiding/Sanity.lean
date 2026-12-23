import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoBraiding

noncomputable section

namespace SlTwoBraidingSanity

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

/-- The Cartan datum on one vertex with `i · i = 2 d`, `d > 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rankOne (d : ℕ) (hd : 0 < d) : CartanDatum Unit where
  finite := inferInstance
  form := unitForm (2 * d)
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm (2 * d)) = unitForm (2 * d) := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨d, hd, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The datum of `sl₂`: `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
abbrev sl2 : CartanDatum Unit := rankOne 1 one_pos

/-- The scaled datum: `i · i = 4`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
abbrev sl2Scaled : CartanDatum Unit := rankOne 2 two_pos

/-- The Gram entry of `rankOne d` is `2 d`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rankOne_gram (d : ℕ) (hd : 0 < d) : (Matrix.of (rankOne d hd).pairing) () () = 2 * d := by
  simp [CartanDatum.pairing, rankOne, unitForm_single]

/-- The parameter of `sl₂` is `v`: the parameter `SlTwoModule.param sl2` equals `ratParam ℚ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, rankOne_gram]
  norm_num

/-- The parameter of the scaled datum is `v²`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2Scaled :
    (SlTwoModule.param sl2Scaled : (RatFunc ℚ)ˣ) = ratParam ℚ ^ (2 : ℤ) := by
  rw [SlTwoModule.param, rankOne_gram]
  norm_num

/-- `E₁₀` sends `e_0 + e_1` to `e_1`: it reads the `0`-th coordinate and writes it at `1` (the
reading `e_1 ↦ e_0` gives `e_0`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitEnd_one_zero :
    SlTwoBraiding.unitEnd (k := ℚ) 1 0 (Pi.single 0 1 + Pi.single 1 1) = Pi.single 1 1 := by
  ext j
  fin_cases j <;> simp [SlTwoBraiding.unitEnd]

/-- The Hecke relation `Ř² = (v - v⁻¹) Ř + 1` at `w = v`: `Ř` has the two eigenvalues `v`,
`-v⁻¹` (the flip, with eigenvalues `±1`, fails it).
See more: Murakami, An introduction to the volume conjecture, §2.4, (2.3), pdf p. 9.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rLin_hecke :
    SlTwoBraiding.rLin (ratParam ℚ) * SlTwoBraiding.rLin (ratParam ℚ) =
      (((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          (((ratParam ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) • SlTwoBraiding.rLin (ratParam ℚ) + 1 := by
  have hw : ((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := (ratParam ℚ).ne_zero
  obtain ⟨h00, h01, h10, h11⟩ := SlTwoBraiding.rLin_single (k := ℚ) (ratParam ℚ)
  refine ((Pi.basisFun (RatFunc ℚ) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [SlTwoBraiding.basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, h00, h01, h10, h11, map_add, map_smul, smul_add, Fin.zero_eta,
      Fin.mk_one] <;>
    match_scalars <;> (try field_simp) <;> ring

/-- `Ř⁻¹(e_1 ⊗ e_0) = e_0 ⊗ e_1 - (v - v⁻¹) e_1 ⊗ e_0` at `w = v` (the reading `Ř⁻¹ = Ř` at
`v⁻¹` gives `e_0 ⊗ e_1`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rInvLin_one_zero :
    SlTwoBraiding.rInvLin (ratParam ℚ) (Pi.single 1 1 ⊗ₜ Pi.single 0 1) =
      Pi.single 0 1 ⊗ₜ Pi.single 1 1 -
        (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ) • (Pi.single 1 1 ⊗ₜ Pi.single 0 1) := by
  simp [SlTwoBraiding.rInvLin, SlTwoBraiding.unitEnd_single, ratParam]
  match_scalars <;> ring

/-- The skein relation `Ř - Ř⁻¹ = (v - v⁻¹) id` for the automorphism `rEquiv` at `w = v`.
See more: Murakami, An introduction to the volume conjecture, §2.4, (2.3), pdf p. 9.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rEquiv_skein :
    (SlTwoBraiding.rEquiv (ratParam ℚ)).toLinearMap -
        (SlTwoBraiding.rEquiv (ratParam ℚ)).symm.toLinearMap =
      (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ) • (1 : Module.End (RatFunc ℚ) _) := by
  show SlTwoBraiding.rLin (ratParam ℚ) - SlTwoBraiding.rInvLin (ratParam ℚ) = _
  refine ((Pi.basisFun (RatFunc ℚ) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin 2))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [SlTwoBraiding.basis_tensor_apply]
  fin_cases a <;> fin_cases b <;>
    simp [SlTwoBraiding.rLin, SlTwoBraiding.rInvLin, SlTwoBraiding.unitEnd_single, ratParam] <;>
    match_scalars <;> ring

/-- The trace of `ρ_2(K_{-α})` at `sl₂` is `v⁻¹ + v`: Remark 2.10's `Tr(μ) = {N}/{1} = [2]`
at `N = 2` in the variable `v` (a group-like `K_0 = 1` would give `2`).
See more: Murakami, An introduction to the volume conjecture, Remark 2.10, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem trace_groupLike :
    LinearMap.trace (RatFunc ℚ) _
        (SlTwoModule.rep ℚ sl2 2 (SlTwoBraiding.groupLike ℚ sl2)) =
      RatFunc.X⁻¹ + RatFunc.X := by
  obtain ⟨h0, h1⟩ := SlTwoBraiding.muEquiv_single (k := ℚ) sl2
  rw [param_sl2] at h0 h1
  have h0' : SlTwoModule.rep ℚ sl2 2 (SlTwoBraiding.groupLike ℚ sl2) (Pi.single 0 1) =
      (((ratParam ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Pi.single 0 1 := h0
  have h1' : SlTwoModule.rep ℚ sl2 2 (SlTwoBraiding.groupLike ℚ sl2) (Pi.single 1 1) =
      ((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Pi.single 1 1 := h1
  rw [LinearMap.trace_eq_matrix_trace (RatFunc ℚ) (Pi.basisFun (RatFunc ℚ) (Fin 2))]
  simp [Matrix.trace, Fin.sum_univ_two, h0', h1', ratParam]

/-- At the scaled datum (`i · i = 4`, `v_i = v²`), `μ e_0 = v⁻² e_0`: the enhancement is
`K_{-α}` at `v_i`, not at `v` (which gives `v⁻¹`) and not `K_α` (which gives `v²`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_scaled :
    SlTwoBraiding.muEquiv ℚ sl2Scaled (Pi.single 0 1) =
      ((RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ • (Pi.single 0 1 : Fin 2 → RatFunc ℚ) := by
  obtain ⟨h0, -⟩ := SlTwoBraiding.muEquiv_single (k := ℚ) sl2Scaled
  rw [h0, param_sl2Scaled]
  simp [ratParam]

/-- The operator is not a scalar: `Ř(e_0 ⊗ e_1)` has the coordinate `1` at `e_1 ⊗ e_0`, so
`Ř ≠ c · id` for every unit `c` (a scalar `R` passes every other clause of the structure).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem yangBaxterOperator_R_ne_smul (c : (RatFunc ℚ)ˣ) :
    (SlTwoBraiding.yangBaxterOperator ℚ sl2).R ≠ LinearEquiv.smulOfUnit c := by
  intro h
  obtain ⟨-, h01, -, -⟩ := SlTwoBraiding.rLin_single (k := ℚ) (SlTwoModule.param sl2)
  have e : (SlTwoBraiding.yangBaxterOperator ℚ sl2).R (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
      (c : RatFunc ℚ) • (Pi.single 0 1 ⊗ₜ Pi.single 1 1) := by
    rw [h]
    rfl
  have e' : (SlTwoBraiding.yangBaxterOperator ℚ sl2).R (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
      SlTwoBraiding.rLin (SlTwoModule.param sl2) (Pi.single 0 1 ⊗ₜ Pi.single 1 1) := rfl
  rw [e', h01] at e
  have := congrArg (fun x => ((Pi.basisFun (RatFunc ℚ) (Fin 2)).tensorProduct
    (Pi.basisFun (RatFunc ℚ) (Fin 2))).repr x (1, 0)) e
  simp [Module.Basis.tensorProduct_repr_tmul_apply] at this

end SlTwoBraidingSanity

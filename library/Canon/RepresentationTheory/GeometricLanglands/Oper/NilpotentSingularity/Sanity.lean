import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpotentSingularity

noncomputable section

open scoped PowerSeries LaurentSeries Pointwise

namespace AlgebraicGeometry

/-- `2` is invertible in `ℚ`. -/
instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The derivative of Laurent series restricts to that of power series. -/
theorem laurentDerivative_ofPowerSeries {k : Type*} [CommRing k] (p : k⟦X⟧) :
    LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k p) =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  rcases lt_or_ge n 0 with hn | hn
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos hn]
    split_ifs with h
    · rw [mul_zero]
    · rw [show n = -1 by omega]; simp
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `t⁻¹ · t = 1` in `k⸨t⸩`. -/
theorem single_neg_one_mul_ofPowerSeries_X {k : Type*} [CommRing k] :
    HahnSeries.single (-1 : ℤ) (1 : k) * HahnSeries.ofPowerSeries ℤ k PowerSeries.X = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, mul_one, neg_add_cancel,
    HahnSeries.single_zero_one]

/-- `∂ₜ + tᵐ p₋₁`, a regular oper (`v_∞ = 0`). -/
def formZ (m : ℕ) : NilpOperForm ℚ m where
  form := !![0, 0; PowerSeries.X ^ (m + 1), 0]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp
  constantCoeff_form_zero_zero := by simp

/-- `∂ₜ + tᵐ p₋₁ + e/t`, residue `v_∞ = e`. -/
def formE (m : ℕ) : NilpOperForm ℚ m where
  form := !![0, 1; PowerSeries.X ^ (m + 1), 0]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp
  constantCoeff_form_zero_zero := by simp

/-- `Op^{nilp}` has the point `∂ₜ + p₋₁ + e/t`. -/
theorem nilpOperForm_nonempty : Nonempty (NilpOperForm ℚ 0) := ⟨formE 0⟩

/-- The rank-`0` bundle on `D°` with its (zero) Deligne extension. -/
def deligneExtensionRankZero : DeligneExtension (0 : Matrix (Fin 0) (Fin 0) ℚ⸨X⸩) where
  lattice := ⊥
  isLattice := ⟨Submodule.fg_bot, Subsingleton.elim _ _⟩
  logConn_mem _ _ := (Submodule.mem_bot _).2 (Subsingleton.elim _ _)
  residue_nilpotent := ⟨0, fun _ _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩

/-- The gauge action of `g = (1, t; 0, 1)` on `∂ₜ + p₋₁`: `Q ↦ (t², -t³ - t; t, -t²)`, the `-t`
being `-t (∂ₜ g) g⁻¹`. -/
theorem vadd_formZ_zero : ((PowerSeries.X : ℚ⟦X⟧) +ᵥ formZ 0).form =
    (!![PowerSeries.X ^ 2, -PowerSeries.X ^ 3 - PowerSeries.X; PowerSeries.X, -PowerSeries.X ^ 2] :
      Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [NilpOperForm.vadd_form, formZ, Fin.zero_eta,
    Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.sub_apply, PowerSeries.derivative_X] <;> ring

/-- `Res x = 0 ∈ 𝔫/B` iff `v_∞ = 0`, i.e. iff `x` is a regular oper `∂ₜ + tᵐ p₋₁ + v(t)`. -/
theorem residue_mk_eq_zero_iff {k : Type*} [CommRing k] {m : ℕ} (Q : NilpOperForm k m) :
    CoweightNilpOpers.residue (Quotient.mk _ Q : CoweightNilpOpers k m) = Quotient.mk _ 0 ↔
      PowerSeries.constantCoeff (Q.form 0 1) = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Quotient.exact (s := MulAction.orbitRel kˣ k) h
    simpa using hu.symm
  · intro h
    exact congrArg (Quotient.mk (MulAction.orbitRel kˣ k)) h

/-- `Res(∂ₜ + tᵐ p₋₁ + e/t) = [e] ∈ 𝔫/B`. -/
theorem residue_mk_formE (m : ℕ) :
    CoweightNilpOpers.residue (Quotient.mk _ (formE m) : CoweightNilpOpers ℚ m) =
      Quotient.mk _ 1 :=
  congrArg (Quotient.mk (MulAction.orbitRel ℚˣ ℚ)) (by simp [formE])

/-- `𝔫/B = k/kˣ`: `[e] ≠ [0]`, `[2e] = [e]`. -/
theorem nilpQuotient_classes : (Quotient.mk _ 1 : NilpQuotient ℚ) ≠ Quotient.mk _ 0 ∧
    (Quotient.mk _ 2 : NilpQuotient ℚ) = Quotient.mk _ 1 := by
  refine ⟨fun h => ?_, Quotient.sound ⟨Units.mk0 2 two_ne_zero, by simp [Units.smul_def]⟩⟩
  obtain ⟨u, hu⟩ := Quotient.exact (s := MulAction.orbitRel ℚˣ ℚ) h
  simp at hu

/-- `∂ₜ + tᵐ p₋₁ ∈ Op_G^λ̌` and `∂ₜ + tᵐ p₋₁ + e/t ∉ Op_G^λ̌`. -/
theorem formZ_mem_drinfeldOpers (m : ℕ) :
    (Quotient.mk _ (formZ m) : CoweightNilpOpers ℚ m) ∈ drinfeldOpers ℚ m ∧
      (Quotient.mk _ (formE m) : CoweightNilpOpers ℚ m) ∉ drinfeldOpers ℚ m :=
  ⟨(residue_mk_eq_zero_iff _).2 (by simp [formZ]),
    fun h => by simpa [formE] using (residue_mk_eq_zero_iff _).1 h⟩

/-- `Op^{nilp,λ̌}` separates `∂ₜ + tᵐ p₋₁ + e/t` from `∂ₜ + tᵐ p₋₁`. -/
theorem mk_formE_ne_mk_formZ (m : ℕ) :
    (Quotient.mk _ (formE m) : CoweightNilpOpers ℚ m) ≠ Quotient.mk _ (formZ m) := fun h =>
  (formZ_mem_drinfeldOpers m).2 (h ▸ (formZ_mem_drinfeldOpers m).1)

/-- `Op^{nilp}` (`λ̌ = 0`) separates `∂ₜ + p₋₁ + e/t` from `∂ₜ + p₋₁`. -/
theorem mk_formE_zero_ne_mk_formZ_zero :
    (Quotient.mk _ (formE 0) : NilpOpers ℚ) ≠ Quotient.mk _ (formZ 0) :=
  mk_formE_ne_mk_formZ 0

/-- A regular oper `∂ₜ + p₋₁ + v(t)` (`F₁₀ = 1`) as the nilpotent oper form `Q = t·F`
(`v_∞ = 0`). -/
def regToNilp {k : Type*} [CommRing k] (F : SlTwoOperForm k⟦X⟧) (hF : F.form 1 0 = 1) :
    NilpOperForm k 0 where
  form := (PowerSeries.X : k⟦X⟧) • F.form
  trace_form := by rw [Matrix.trace_smul, F.trace_form, smul_zero]
  form_one_zero := by rw [Matrix.smul_apply, hF, smul_eq_mul, mul_one, zero_add, pow_one]
  constantCoeff_form_zero_zero := by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The fibre `Res⁻¹([0]) ⊆ Op^{nilp}` is exhausted by the regular opers `Op_G(D)`: a form with
`Q₀₁(0) = 0` has `Q(0) = 0`, so `Q = t·M` with `M₁₀ = 1`. -/
theorem exists_regToNilp_of_residue_eq_zero {k : Type*} [CommRing k] (x : NilpOpers k)
    (hx : x.residue = Quotient.mk _ 0) :
    ∃ (F : SlTwoOperForm k⟦X⟧) (hF : F.form 1 0 = 1),
      (Quotient.mk _ (regToNilp F hF) : NilpOpers k) = x := by
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep x
  have h01 := (residue_mk_eq_zero_iff Q).1 hx
  have h00 := Q.constantCoeff_form_zero_zero
  have h11 : PowerSeries.constantCoeff (Q.form 1 1) = 0 := by
    have h := congrArg PowerSeries.constantCoeff Q.trace_form
    rwa [Matrix.trace_fin_two, map_add, h00, zero_add, map_zero] at h
  obtain ⟨a, ha⟩ := PowerSeries.X_dvd_iff.2 h00
  obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.2 h01
  obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.2 h11
  have htr : a + d = 0 := PowerSeries.X_mul_cancel <| by
    have h := Q.trace_form
    rw [Matrix.trace_fin_two, ha, hd] at h
    rw [mul_add, h, mul_zero]
  have h10 : Q.form 1 0 = PowerSeries.X * 1 := by rw [Q.form_one_zero, zero_add, pow_one, mul_one]
  refine ⟨⟨!![a, b; 1, d], by rw [Matrix.trace_fin_two_of, htr], isUnit_one⟩, rfl, ?_⟩
  refine congrArg _ (NilpOperForm.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [regToNilp, ha, hb, hd, h10]

/-- `Op_G(D) → Res⁻¹([0])` is injective: regular opers whose nilpotent forms are `N⟦t⟧`-gauge
equivalent are `B_ad`-gauge equivalent (`t` is a non-zero-divisor, so the same `a` works). -/
theorem regToNilp_injective {k : Type*} [CommRing k] (F F' : SlTwoOperForm k⟦X⟧)
    (hF : F.form 1 0 = 1) (hF' : F'.form 1 0 = 1)
    (h : (Quotient.mk _ (regToNilp F hF) : NilpOpers k) = Quotient.mk _ (regToNilp F' hF')) :
    (Quotient.mk _ F : RegOpers k) = Quotient.mk _ F' := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  have e (i j : Fin 2) := congrArg (fun Q : NilpOperForm k 0 => Q.form i j) ha
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [NilpOperForm.vadd_form, regToNilp, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply,
    Fin.isValue] at e00 e01 e10 e11
  have f00 : F.form 0 0 = F'.form 0 0 + a * F'.form 1 0 :=
    PowerSeries.X_mul_cancel (by linear_combination -e00)
  have f01 : F.form 0 1 = -a * (F'.form 0 0 + a * F'.form 1 0) + F'.form 0 1 + a * F'.form 1 1 -
      PowerSeries.derivative k a := PowerSeries.X_mul_cancel (by linear_combination -e01)
  have f10 : F.form 1 0 = F'.form 1 0 := PowerSeries.X_mul_cancel (by linear_combination -e10)
  have f11 : F.form 1 1 = -a * F'.form 1 0 + F'.form 1 1 :=
    PowerSeries.X_mul_cancel (by linear_combination -e11)
  have hc : (discCoordinate k).deriv = PowerSeries.derivative k := rfl
  have g : SlTwoOperForm.AdGauge (discCoordinate k) F' F :=
    { mat := !![1, a; 0, 1]
      mat_one_zero := rfl
      isUnit_det := by rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact isUnit_one
      scal := 0
      conj := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp only [hc, Matrix.map_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply,
          zero_smul, Matrix.zero_apply, sub_zero, Derivation.map_one_eq_zero, map_zero,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, f00, f01, f10, f11] <;> ring }
  exact Quotient.sound ⟨g.symm⟩

/-- The normal form of a regular oper `∂ₜ + F`, `F₁₀ = u` a unit (`2` invertible): the
`B_ad`-gauge `diag(1, u⁻¹)` with scalar `-u(u⁻¹)'/2` gives `(F₀₀ + w, uF₀₁; 1, F₁₁ - w)`,
`w = u(u⁻¹)'/2`. -/
def regNormalize {k : Type*} [CommRing k] [Invertible (2 : k)] (F : SlTwoOperForm k⟦X⟧) :
    SlTwoOperForm k⟦X⟧ where
  form := !![F.form 0 0 + PowerSeries.C ⅟2 * F.form 1 0 *
      PowerSeries.derivative k ↑F.isUnit_form.unit⁻¹, F.form 1 0 * F.form 0 1;
    1, F.form 1 1 - PowerSeries.C ⅟2 * F.form 1 0 *
      PowerSeries.derivative k ↑F.isUnit_form.unit⁻¹]
  trace_form := by
    have h := F.trace_form
    rw [Matrix.trace_fin_two] at h
    rw [Matrix.trace_fin_two_of]
    linear_combination h
  isUnit_form := isUnit_one

/-- `∂ₜ + F` and its normal form are the same regular oper. -/
theorem mk_regNormalize {k : Type*} [CommRing k] [Invertible (2 : k)] (F : SlTwoOperForm k⟦X⟧) :
    (Quotient.mk _ (regNormalize F) : RegOpers k) = Quotient.mk _ F := by
  set v : k⟦X⟧ := ↑F.isUnit_form.unit⁻¹ with hv
  have huv : F.form 1 0 * v = 1 := F.isUnit_form.mul_val_inv
  have hc : (discCoordinate k).deriv = PowerSeries.derivative k := rfl
  have h2 : (2 : k⟦X⟧) * PowerSeries.C ⅟2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, mul_invOf_self, map_one]
  have g : SlTwoOperForm.AdGauge (discCoordinate k) F (regNormalize F) :=
    { mat := !![1, 0; 0, v]
      mat_one_zero := rfl
      isUnit_det := by
        rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]
        exact isUnit_iff_exists_inv'.2 ⟨_, huv⟩
      scal := -(PowerSeries.C ⅟2 * F.form 1 0 * PowerSeries.derivative k v)
      conj := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp only [regNormalize, hc, Matrix.map_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Derivation.map_one_eq_zero, map_zero,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, ← hv]
        all_goals first | ring1 |
          linear_combination (F.form 0 1) * huv |
          linear_combination -huv |
          linear_combination (-(2 * PowerSeries.C ⅟2 * PowerSeries.derivative k v)) * huv -
            PowerSeries.derivative k v * h2 }
  exact Quotient.sound ⟨g.symm⟩

/-- Test (a): every regular oper has a representative with `F₁₀ = 1` (`2` invertible). -/
theorem test_regOpers_exists_normalized {k : Type*} [CommRing k] [Invertible (2 : k)]
    (x : RegOpers k) :
    ∃ (F : SlTwoOperForm k⟦X⟧) (_ : F.form 1 0 = 1), (Quotient.mk _ F : RegOpers k) = x := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep x
  exact ⟨regNormalize F, rfl, mk_regNormalize F⟩

/-- Test (c): the image of `regToNilp` lies in `Res⁻¹([0]) = drinfeldOpers k 0`. -/
theorem test_regToNilp_mem {k : Type*} [CommRing k] (F : SlTwoOperForm k⟦X⟧)
    (hF : F.form 1 0 = 1) :
    (Quotient.mk _ (regToNilp F hF) : NilpOpers k) ∈ drinfeldOpers k 0 :=
  (residue_mk_eq_zero_iff _).2 (by
    show PowerSeries.constantCoeff (PowerSeries.X * F.form 0 1) = 0
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul])

/-- Test (b): `regToNilp` is well defined on `Op_G(D) = RegOpers k` (`2` invertible):
`B_ad`-gauge equivalent normalised forms are `N⟦t⟧`-gauge equivalent after multiplying by `t`. -/
theorem test_regToNilp_wellDefined {k : Type*} [CommRing k] [Invertible (2 : k)]
    (F F' : SlTwoOperForm k⟦X⟧) (hF : F.form 1 0 = 1) (hF' : F'.form 1 0 = 1)
    (h : (Quotient.mk _ F : RegOpers k) = Quotient.mk _ F') :
    (Quotient.mk _ (regToNilp F hF) : NilpOpers k) = Quotient.mk _ (regToNilp F' hF') := by
  obtain ⟨g⟩ := Quotient.exact h
  have hc : (discCoordinate k).deriv = PowerSeries.derivative k := rfl
  have e (i j : Fin 2) := congrArg (fun M => M i j) g.conj
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  have g10 := g.mat_one_zero
  simp only [hc, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, g10, hF, hF', map_zero, Fin.isValue] at e00 e01 e10 e11
  have t := F.trace_form
  have t' := F'.trace_form
  rw [Matrix.trace_fin_two] at t t'
  have hcc : g.mat 0 0 = g.mat 1 1 := by linear_combination e10
  rw [← hcc] at e01 e11
  set c := g.mat 0 0 with hc0
  have hu : IsUnit c := by
    have hd := g.isUnit_det
    rw [Matrix.det_fin_two, g10, ← hcc, mul_zero, sub_zero] at hd
    exact isUnit_of_mul_isUnit_left hd
  obtain ⟨ci, hci⟩ : ∃ ci, c * ci = 1 := ⟨↑hu.unit⁻¹, hu.mul_val_inv⟩
  have h2 : (2 : k⟦X⟧) * PowerSeries.C ⅟2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, mul_invOf_self, map_one]
  have hs : PowerSeries.derivative k c + g.scal * c = 0 := by
    linear_combination PowerSeries.C ⅟2 * (e00 + e11) - PowerSeries.C ⅟2 * c * t' +
      PowerSeries.C ⅟2 * c * t - (PowerSeries.derivative k c + g.scal * c) * h2
  set a := g.mat 0 1 * ci with ha
  have hg01 : g.mat 0 1 = a * c := by linear_combination -(g.mat 0 1) * hci
  rw [hg01, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e01
  rw [hg01] at e00 e11
  have f00 : F'.form 0 0 = F.form 0 0 + a := by
    linear_combination ci * e00 + (F.form 0 0 + a - F'.form 0 0) * hci - ci * hs
  have f11 : F'.form 1 1 = F.form 1 1 - a := by linear_combination t' - t - f00
  have f01 : F'.form 0 1 = F.form 0 1 + a * F.form 1 1 - PowerSeries.derivative k a -
      a * (F.form 0 0 + a) := by
    linear_combination ci * e01 - a * ci * hs - a * f00 - (F'.form 0 0 * a + F'.form 0 1 -
      F.form 0 1 - a * F.form 1 1 + PowerSeries.derivative k a) * hci
  refine (Quotient.sound (s := AddAction.orbitRel k⟦X⟧ (NilpOperForm k 0)) ⟨a, ?_⟩).symm
  refine NilpOperForm.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp only [NilpOperForm.vadd_form, regToNilp, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, hF, hF', f00, f01, f11]
  all_goals ring1

/-- `Op_G(D) → Op_G^0 = Res⁻¹([0]) ⊆ Op^{nilp}` (`2` invertible): normalise to `F₁₀ = 1`, then
`F ↦ Q = t·F`. -/
def regToDrinfeld {k : Type*} [CommRing k] [Invertible (2 : k)] :
    RegOpers k → drinfeldOpers k 0 :=
  Quotient.lift (fun F => ⟨Quotient.mk _ (regToNilp (regNormalize F) rfl),
    test_regToNilp_mem _ _⟩) fun F F' h => Subtype.ext <|
      test_regToNilp_wellDefined _ _ _ _ <| by
        rw [mk_regNormalize, mk_regNormalize]; exact Quotient.sound h

/-- Test (rt-def-nilpotent-oper), in full: the fibre of `Res` over `[0]` is exactly `Op_G(D)`,
`regToDrinfeld : RegOpers k → drinfeldOpers k 0` being a bijection (`2` invertible). -/
theorem regToDrinfeld_bijective {k : Type*} [CommRing k] [Invertible (2 : k)] :
    Function.Bijective (regToDrinfeld (k := k)) := by
  refine ⟨fun x y => ?_, fun ⟨x, hx⟩ => ?_⟩
  · induction x, y using Quotient.inductionOn₂ with | h F F' => ?_
    intro h
    have h' := regToNilp_injective _ _ rfl rfl (congrArg Subtype.val h)
    rwa [mk_regNormalize, mk_regNormalize] at h'
  · obtain ⟨F, hF, rfl⟩ := exists_regToNilp_of_residue_eq_zero x hx
    exact ⟨Quotient.mk _ F, Subtype.ext <|
      test_regToNilp_wellDefined _ _ _ _ (mk_regNormalize F)⟩

/-- `δ_λ̌(∂ₜ + tᵐ p₋₁)` is the canonical form `∂ₜ + t⁻¹(p₋₁ + ϖ(λ̌+ρ̌) p₁)`,
`ϖ(λ̌+ρ̌) = ((m+1)/2)²`. -/
theorem toRegSing_formZ (m : ℕ) :
    (CoweightNilpOpers.toRegSing (Quotient.mk _ (formZ m) : CoweightNilpOpers ℚ m) :
      PoleOrderOpers ℚ 1) =
      PoleOrderOpers.mk (PoleOperForm.canonical 1 (PowerSeries.C (((m + 1 : ℚ) * ⅟2) ^ 2))) := by
  refine Quotient.sound ⟨-PowerSeries.C ((m + 1 : ℚ) * ⅟2), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [PoleOperForm.vadd_form, PoleOperForm.canonical, formZ,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.sub_apply, map_neg, map_pow, PowerSeries.derivative_C] <;> ring

/-- `δ_λ̌` separates `∂ₜ + tᵐ p₋₁` from `∂ₜ + tᵐ p₋₁ + e/t` (it is not a function of the
residue). -/
theorem toRegSing_formZ_ne_formE (m : ℕ) :
    CoweightNilpOpers.toRegSing (Quotient.mk _ (formZ m) : CoweightNilpOpers ℚ m) ≠
      CoweightNilpOpers.toRegSing (Quotient.mk _ (formE m)) := by
  intro h
  obtain ⟨b, hb⟩ := Quotient.exact (congrArg Subtype.val h)
  have h0 := congrArg (fun N : PoleOperForm ℚ 1 => N.form 0 0) hb
  have h1 := congrArg (fun N : PoleOperForm ℚ 1 => N.form 0 1) hb
  simp only [PoleOperForm.vadd_form, formZ, formE, Fin.isValue, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply] at h0 h1
  have hb0 : b = 0 := by linear_combination h0
  subst hb0
  simp at h1

/-- `δ_λ̌` on a representative (`Quotient.lift` computes on `Quotient.mk`): the class of `Q` goes
to the class of `(Q₀₀ - (m+1)/2, tᵐ⁺¹Q₀₁; 1, Q₁₁ + (m+1)/2)`. -/
theorem toRegSing_mk {k : Type*} [CommRing k] [Invertible (2 : k)] {m : ℕ} (Q : NilpOperForm k m)
    (N : PoleOperForm k 1) (hN : N.form = !![Q.form 0 0 - PowerSeries.C ((m + 1 : k) * ⅟2),
      PowerSeries.X ^ (m + 1) * Q.form 0 1; 1, Q.form 1 1 + PowerSeries.C ((m + 1 : k) * ⅟2)]) :
    (CoweightNilpOpers.toRegSing (Quotient.mk _ Q : CoweightNilpOpers k m) :
      PoleOrderOpers k 1) = PoleOrderOpers.mk N :=
  congrArg PoleOrderOpers.mk (PoleOperForm.ext hN.symm)

/-- `β_λ̌ = (Op^RS_G(D) ↪ Op_G(D°)) ∘ δ_λ̌`: the `B_ad(k⸨t⸩)`-gauge `diag(tᵐ⁺¹, 1)` with scalar
`-(m+1)/(2t)` carries `∂ₜ + t⁻¹Q` to `∂ₜ + t⁻¹δ_λ̌(Q)`. -/
theorem toLaurent_eq_toLaurent_toRegSing {k : Type*} [CommRing k] [Invertible (2 : k)] {m : ℕ}
    (x : CoweightNilpOpers k m) :
    x.toLaurent = PoleOrderOpers.toLaurent (x.toRegSing : PoleOrderOpers k 1) := by
  induction x using Quotient.inductionOn with | h Q => ?_
  have hX := single_neg_one_mul_ofPowerSeries_X (k := k)
  have h2 : (2 : k⸨X⸩) * HahnSeries.C ⅟2 = 1 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := k)) 2, ← map_mul, mul_invOf_self, map_one]
  have hD1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
    rw [← (HahnSeries.ofPowerSeries ℤ k).map_one, laurentDerivative_ofPowerSeries,
      Derivation.map_one_eq_zero, map_zero]
  have hd : LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k PowerSeries.X ^ (m + 1)) =
      ((m : k⸨X⸩) + 1) * HahnSeries.ofPowerSeries ℤ k PowerSeries.X ^ m := by
    rw [← map_pow, laurentDerivative_ofPowerSeries, Derivation.leibniz_pow,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, Nat.add_sub_cancel, nsmul_eq_mul, map_mul,
      map_pow, map_natCast]
    push_cast
    ring
  have hQ := Q.form_one_zero
  refine Quotient.sound ⟨!![HahnSeries.ofPowerSeries ℤ k PowerSeries.X ^ (m + 1), 0; 0, 1],
    -(HahnSeries.C ((m + 1 : k) * ⅟2) * HahnSeries.single (-1 : ℤ) 1), rfl, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hX⟩).pow _
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.map_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply,
    smul_eq_mul, hd, hD1, hQ, map_add, map_mul, map_sub, map_one, map_zero, map_pow, map_natCast,
    HahnSeries.ofPowerSeries_C, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  all_goals first | ring1 |
    linear_combination (-((m : k⸨X⸩) + 1) * HahnSeries.ofPowerSeries ℤ k PowerSeries.X ^ m * 2 *
      HahnSeries.C ⅟2) * hX - ((m : k⸨X⸩) + 1) * HahnSeries.ofPowerSeries ℤ k PowerSeries.X ^ m * h2

/-- The oper form `∂ₜ + p₋₁ = ∂ₜ + (0, 0; 1, 0)` on `D°`. -/
def laurentFormF : SlTwoOperForm ℚ⸨X⸩ where
  form := !![0, 0; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := isUnit_one

/-- The oper form `∂ₜ + t⁻¹p₋₁ = ∂ₜ + (0, 0; t⁻¹, 0)` on `D°`. -/
def laurentFormPole : SlTwoOperForm ℚ⸨X⸩ where
  form := !![0, 0; HahnSeries.single (-1 : ℤ) 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := isUnit_iff_exists_inv.2 ⟨HahnSeries.single 1 1, by
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
    rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]⟩

/-- `β_0(∂ₜ + p₋₁) = ∂ₜ + p₋₁`: the form `Q = t f` is read back as `t⁻¹Q = f`, no pole. -/
theorem toLaurent_mk_formZ_zero :
    CoweightNilpOpers.toLaurent (Quotient.mk _ (formZ 0) : CoweightNilpOpers ℚ 0) =
      Quotient.mk _ laurentFormF := by
  refine congrArg _ (SlTwoOperForm.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [formZ, laurentFormF]

/-- `Op^RS ↪ Op_G(D°)` sends the canonical form `∂ₜ + t⁻¹p₋₁` to `(0, 0; t⁻¹, 0)`. -/
theorem toLaurent_mk_canonical_zero :
    PoleOrderOpers.toLaurent (PoleOrderOpers.mk (PoleOperForm.canonical 1 (0 : ℚ⟦X⟧))) =
      Quotient.mk _ laurentFormPole := by
  refine congrArg _ (SlTwoOperForm.ext (Matrix.ext fun i j => ?_))
  fin_cases i <;> fin_cases j <;> simp [PoleOperForm.canonical, laurentFormPole]

/-- `Hitch^nilp_𝔤` is the space of quadratic differentials with a pole of order `≤ 1`. -/
theorem nilpHitchin_eq (k : Type*) [CommRing k] : nilpHitchin k = boundedPoleDifferentials k 1 := by
  ext f
  simp only [nilpHitchin, regSingHitchin, Submodule.mem_inf, mem_boundedPoleDifferentials,
    LinearMap.mem_ker, HahnSeries.coeff.linearMap_apply]
  constructor
  · rintro ⟨h, h2⟩ i hi
    rcases lt_or_eq_of_le (show i ≤ -2 by omega) with hi' | rfl
    · exact h i (by omega)
    · exact h2
  · intro h
    exact ⟨fun i hi => h i (by omega), h (-2) (by omega)⟩

/-- `t⁻¹ dt² ∈ Hitch^nilp` and `t⁻² dt² ∉ Hitch^nilp`. -/
theorem single_mem_nilpHitchin : HahnSeries.single (-1 : ℤ) (1 : ℚ) ∈ nilpHitchin ℚ ∧
    HahnSeries.single (-2 : ℤ) (1 : ℚ) ∉ nilpHitchin ℚ := by
  rw [nilpHitchin_eq, mem_boundedPoleDifferentials, mem_boundedPoleDifferentials]
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · rw [HahnSeries.coeff_single, if_neg (by omega)]
  · have := h (-2) (by omega)
    rw [HahnSeries.coeff_single, if_pos rfl] at this
    exact one_ne_zero this

/-- The `𝔰𝔩₂`-oper `∂ₜ + p₋₁ + e/t` on `D°`: `∇ = ∂ₜ + M`, `M = (0, t⁻¹; 1, 0)` (monodromy
`exp(2πi e)`, unipotent and non-trivial). -/
def deligneOperForm : SlTwoOperForm ℚ⸨X⸩ where
  form := !![0, HahnSeries.single (-1 : ℤ) 1; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := isUnit_one

/-- `t∇_{∂ₜ}` of `∂ₜ + p₋₁ + e/t` on `ℚ⟦t⟧²`: `t∂ₜ + (0, 1; t, 0)`. -/
def deligneLogConnPS (f : Fin 2 → ℚ⟦X⟧) : Fin 2 → ℚ⟦X⟧ :=
  ![PowerSeries.X * PowerSeries.derivative ℚ (f 0) + f 1,
    PowerSeries.X * (PowerSeries.derivative ℚ (f 1) + f 0)]

/-- `t∇_{∂ₜ}` preserves `ℚ⟦t⟧² ⊆ ℚ⸨t⸩²`, where it is `t∂ₜ + (0, 1; t, 0)`. -/
theorem deligneLogConn_coe (f : Fin 2 → ℚ⟦X⟧) :
    (fun i => HahnSeries.single 1 1 * (LaurentSeries.derivative ℚ ((f i : ℚ⸨X⸩)) +
      deligneOperForm.form.mulVec (fun j => (f j : ℚ⸨X⸩)) i)) =
      fun i => (deligneLogConnPS f i : ℚ⸨X⸩) := by
  have hX : (HahnSeries.single 1 1 : ℚ⸨X⸩) = ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) :=
    (PowerSeries.coe_X (R := ℚ)).symm
  have hinv : (HahnSeries.single 1 1 : ℚ⸨X⸩) * HahnSeries.single (-1) 1 = 1 := by
    rw [HahnSeries.single_mul_single, mul_one]; rfl
  funext i
  fin_cases i <;>
    simp only [deligneLogConnPS, deligneOperForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      laurentDerivative_ofPowerSeries, PowerSeries.coe_add, PowerSeries.coe_mul, zero_mul,
      one_mul, add_zero, zero_add]
  · rw [mul_add, ← mul_assoc, hinv, one_mul, hX]
  · rw [hX]

/-- The standard lattice `ℚ⟦t⟧² ⊆ ℚ⸨t⸩²`. -/
def stdLatticeTwo : Submodule ℚ⟦X⟧ (Fin 2 → ℚ⸨X⸩) :=
  LinearMap.range (LinearMap.compLeft (Algebra.linearMap ℚ⟦X⟧ ℚ⸨X⸩) (Fin 2))

theorem mem_stdLatticeTwo {v : Fin 2 → ℚ⸨X⸩} :
    v ∈ stdLatticeTwo ↔ ∃ f : Fin 2 → ℚ⟦X⟧, (fun i => (f i : ℚ⸨X⸩)) = v := by
  simp only [stdLatticeTwo, LinearMap.mem_range]
  rfl

theorem coe_mem_stdLatticeTwo (f : Fin 2 → ℚ⟦X⟧) : (fun i => (f i : ℚ⸨X⸩)) ∈ stdLatticeTwo :=
  mem_stdLatticeTwo.2 ⟨f, rfl⟩

theorem fg_stdLatticeTwo : stdLatticeTwo.FG := by
  rw [stdLatticeTwo, LinearMap.range_eq_map]
  exact Submodule.FG.map _ Module.Finite.fg_top

theorem span_stdLatticeTwo : Submodule.span ℚ⸨X⸩ (stdLatticeTwo : Set (Fin 2 → ℚ⸨X⸩)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine mem_stdLatticeTwo.2 ⟨fun j => if i = j then 1 else 0, funext fun j => ?_⟩
  by_cases h : i = j <;> simp [h]

/-- `t∇_{∂ₜ} ℚ⟦t⟧² ⊆ ℚ⟦t⟧²` for `∂ₜ + p₋₁ + e/t`. -/
theorem logConn_mem_stdLatticeTwo (v : Fin 2 → ℚ⸨X⸩) (hv : v ∈ stdLatticeTwo) :
    (fun i => HahnSeries.single 1 1 *
      (LaurentSeries.derivative ℚ (v i) + deligneOperForm.form.mulVec v i)) ∈ stdLatticeTwo := by
  obtain ⟨f, rfl⟩ := mem_stdLatticeTwo.1 hv
  beta_reduce
  rw [deligneLogConn_coe]
  exact coe_mem_stdLatticeTwo _

/-- `(t∇_{∂ₜ})² ℚ⟦t⟧² ⊆ t ℚ⟦t⟧²` for `∂ₜ + p₋₁ + e/t` (residue `e`, `e² = 0`). -/
theorem residue_nilpotent_stdLatticeTwo : ∃ N : ℕ, ∀ v ∈ stdLatticeTwo, ∃ w ∈ stdLatticeTwo,
    (fun (u : Fin 2 → ℚ⸨X⸩) i => HahnSeries.single 1 1 *
      (LaurentSeries.derivative ℚ (u i) + deligneOperForm.form.mulVec u i))^[N] v =
        fun i => HahnSeries.single 1 1 * w i := by
  refine ⟨2, fun v hv => ?_⟩
  obtain ⟨f, rfl⟩ := mem_stdLatticeTwo.1 hv
  refine ⟨fun i => ((![PowerSeries.derivative ℚ (deligneLogConnPS f 0) +
      PowerSeries.derivative ℚ (f 1) + f 0,
    PowerSeries.derivative ℚ (deligneLogConnPS f 1) + deligneLogConnPS f 0] i : ℚ⟦X⟧) : ℚ⸨X⸩),
    coe_mem_stdLatticeTwo _, ?_⟩
  rw [Function.iterate_succ_apply, Function.iterate_one, deligneLogConn_coe, deligneLogConn_coe]
  funext i
  rw [← PowerSeries.coe_X (R := ℚ), ← PowerSeries.coe_mul]
  congr 1
  fin_cases i
  · simp only [deligneLogConnPS, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_fin_one]
    ring
  · rfl

/-- The Deligne extension of `∂ₜ + p₋₁ + e/t`: the standard lattice `ℚ⟦t⟧²`, on which `t∇_{∂ₜ}`
has the nilpotent residue `e`, `(t∇_{∂ₜ})² Λ ⊆ tΛ`. -/
def deligneExtensionOperStd : DeligneExtension deligneOperForm.form :=
  ⟨stdLatticeTwo, ⟨fg_stdLatticeTwo, span_stdLatticeTwo⟩, logConn_mem_stdLatticeTwo,
    residue_nilpotent_stdLatticeTwo⟩

/-- The standard lattice `ℚ⟦t⟧²` is a Deligne extension of `∂ₜ + p₋₁ + e/t` (residue `e`,
nilpotent). -/
theorem exists_deligneExtension_stdLatticeTwo :
    ∃ E : DeligneExtension deligneOperForm.form, E.lattice = stdLatticeTwo :=
  ⟨⟨stdLatticeTwo, ⟨fg_stdLatticeTwo, span_stdLatticeTwo⟩, logConn_mem_stdLatticeTwo,
    residue_nilpotent_stdLatticeTwo⟩, rfl⟩

/-- The connection `∂ₜ + 1/t` in rank one: residue `1`, not nilpotent. -/
def residueOneMatrix : Matrix (Fin 1) (Fin 1) ℚ⸨X⸩ := !![HahnSeries.single (-1 : ℤ) 1]

/-- Non-instance: the standard lattice `ℚ⟦t⟧` is not a Deligne extension of `∂ₜ + 1/t`, since
`t∇_{∂ₜ}` fixes `1`, so the residue `1` is not nilpotent. -/
theorem not_exists_deligneExtension_residueOne_std :
    ¬ ∃ E : DeligneExtension residueOneMatrix,
      E.lattice = Submodule.span ℚ⟦X⟧ {fun _ => (1 : ℚ⸨X⸩)} := by
  rintro ⟨E, hE⟩
  obtain ⟨N, hN⟩ := E.residue_nilpotent
  have hv : (fun _ => (1 : ℚ⸨X⸩)) ∈ E.lattice := by
    rw [hE]; exact Submodule.mem_span_singleton_self _
  obtain ⟨w, hw, hwv⟩ := hN _ hv
  have hd : LaurentSeries.derivative ℚ (1 : ℚ⸨X⸩) = 0 := by
    rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_one, laurentDerivative_ofPowerSeries,
      Derivation.map_one_eq_zero, map_zero]
  have hfix : (fun (u : Fin 1 → ℚ⸨X⸩) i => HahnSeries.single (1 : ℤ) (1 : ℚ) *
      (LaurentSeries.derivative ℚ (u i) + residueOneMatrix.mulVec u i)) (fun _ => 1) =
        fun _ => 1 := by
    funext i
    simp [hd, residueOneMatrix, Matrix.mulVec, dotProduct, HahnSeries.single_mul_single]
  rw [Function.iterate_fixed hfix] at hwv
  rw [hE, Submodule.mem_span_singleton] at hw
  obtain ⟨p, rfl⟩ := hw
  have h0 := congrArg (fun v : Fin 1 → ℚ⸨X⸩ => (v 0).coeff 0) hwv
  simp only [Pi.smul_apply, Algebra.smul_def, mul_one, LaurentSeries.coe_algebraMap] at h0
  have h1 : (HahnSeries.single (1 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ p).coeff 0 = 0 := by
    rw [show (0 : ℤ) = -1 + 1 by norm_num, HahnSeries.coeff_single_mul_add, PowerSeries.coeff_coe]
    simp
  rw [h1, HahnSeries.coeff_one, if_pos rfl] at h0
  exact one_ne_zero h0

/-- `F̄_B = Λ ∩ F_B`: `v ∈ F̄_B` iff `v ∈ Λ` and `v` lies on the line of `e₀` (`v₁ = 0`). -/
theorem mem_borelReduction_iff {F : SlTwoOperForm ℚ⸨X⸩} (E : DeligneExtension F.form)
    (v : Fin 2 → ℚ⸨X⸩) : v ∈ E.borelReduction ↔ v ∈ E.lattice ∧ v 1 = 0 := by
  simp only [DeligneExtension.borelReduction, Submodule.mem_inf, Submodule.restrictScalars_mem,
    Submodule.mem_span_singleton]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨v 0, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    simp
  · ext i
    fin_cases i <;> simp [h]

/-- At `∂ₜ + p₋₁ + e/t`, `F̄_B = ℚ⟦t⟧ e₀`, free of rank `1`, and saturated in `Λ = ℚ⟦t⟧²`:
`v ∈ Λ`, `t v ∈ F̄_B` imply `v ∈ F̄_B`. -/
theorem borelReduction_deligneExtensionOperStd :
    deligneExtensionOperStd.borelReduction = Submodule.span ℚ⟦X⟧ {Pi.single 0 1} ∧
      ∀ v ∈ deligneExtensionOperStd.lattice,
        (PowerSeries.X : ℚ⟦X⟧) • v ∈ deligneExtensionOperStd.borelReduction →
          v ∈ deligneExtensionOperStd.borelReduction := by
  refine ⟨Submodule.ext fun v => ?_, fun v hv h => ?_⟩
  · rw [mem_borelReduction_iff, Submodule.mem_span_singleton]
    change v ∈ stdLatticeTwo ∧ _ ↔ _
    rw [mem_stdLatticeTwo]
    constructor
    · rintro ⟨⟨f, rfl⟩, h1⟩
      have hf1 : f 1 = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_zero]; simpa using h1)
      refine ⟨f 0, funext fun i => ?_⟩
      fin_cases i <;> simp [Algebra.smul_def, hf1]
    · rintro ⟨a, rfl⟩
      refine ⟨⟨![a, 0], funext fun i => ?_⟩, by simp⟩
      fin_cases i <;> simp [Algebra.smul_def]
  · rw [mem_borelReduction_iff] at h ⊢
    refine ⟨hv, ?_⟩
    have h1 := h.2
    simp only [Pi.smul_apply, Algebra.smul_def, LaurentSeries.coe_algebraMap] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simp)

/-- The residue of `∇` preserves `F̄_{B,0}` at `∂ₜ + p₋₁ + e/t`: `t∇_{∂ₜ}F̄_B ⊆ F̄_B + tΛ`
(`t∇_{∂ₜ}(f e₀) = t f' e₀ + t f e₁`). -/
theorem logConn_mem_borelReduction_sup (v : Fin 2 → ℚ⸨X⸩)
    (hv : v ∈ deligneExtensionOperStd.borelReduction) :
    (fun i => HahnSeries.single 1 1 *
      (LaurentSeries.derivative ℚ (v i) + deligneOperForm.form.mulVec v i)) ∈
      deligneExtensionOperStd.borelReduction ⊔
        (PowerSeries.X : ℚ⟦X⟧) • deligneExtensionOperStd.lattice := by
  obtain ⟨hvL, hv1⟩ := (mem_borelReduction_iff _ v).1 hv
  obtain ⟨f, rfl⟩ := mem_stdLatticeTwo.1 hvL
  have hf1 : f 1 = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
    rw [map_zero]; simpa using hv1)
  beta_reduce
  rw [deligneLogConn_coe, Submodule.mem_sup]
  refine ⟨fun i => ((![PowerSeries.X * PowerSeries.derivative ℚ (f 0), 0] i : ℚ⟦X⟧) : ℚ⸨X⸩),
    (mem_borelReduction_iff _ _).2 ⟨coe_mem_stdLatticeTwo _, by simp⟩,
    fun i => ((![0, PowerSeries.X * f 0] i : ℚ⟦X⟧) : ℚ⸨X⸩),
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨fun i => ((![0, f 0] i : ℚ⟦X⟧) : ℚ⸨X⸩), coe_mem_stdLatticeTwo _, funext fun i => ?_⟩,
    funext fun i => ?_⟩
  · fin_cases i <;> simp [Algebra.smul_def]
  · fin_cases i <;> simp [deligneLogConnPS, hf1]

end AlgebraicGeometry

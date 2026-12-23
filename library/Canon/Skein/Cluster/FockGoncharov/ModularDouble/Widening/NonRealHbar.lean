import Canon.Skein.Cluster.FockGoncharov.ModularDouble

noncomputable section

namespace ModularDoubleWidening

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus ClusterAlgebra

/-- The standard symplectic form `B(e, f) = e₀ f₁ − e₁ f₀` on `ℤ²`. -/
def symplecticForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)

/-- The value of `symplecticForm`: `B(e, f) = e₀ f₁ − e₁ f₀`. -/
theorem symplecticForm_apply (e f : Fin 2 → ℤ) :
    symplecticForm e f = e 0 * f 1 - e 1 * f 0 := by
  simp [symplecticForm]

/-- The witness: in the modular double at `ħ = i`, `N = 1`, of `(ℤ², e₀ f₁ − e₁ f₀)`, the
generators multiply as `X_{e₀} X_{e₁} = e^{-π} X_{e₀+e₁}`: the scalar `q^{B(e₀,e₁)} = e^{-π}` is
real and positive. -/
theorem X_mul_X_at_I :
    ModularDouble.X Complex.I 1 symplecticForm (Pi.single 0 1) *
        ModularDouble.X Complex.I 1 symplecticForm (Pi.single 1 1) =
      (Real.exp (-Real.pi) : ℂ) •
        ModularDouble.X Complex.I 1 symplecticForm (Pi.single 0 1 + Pi.single 1 1) := by
  have zMul : ∀ (ω : ℂˣ) (c d : Fin 2 → ℤ), monomial ℂ ω symplecticForm c *
      monomial ℂ ω symplecticForm d = algebraMap ℂ _ ↑(ω ^ symplecticForm c d) *
        monomial ℂ ω symplecticForm (c + d) := by
    intro ω c d
    simp only [monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom ℂ _), ← map_mul]
    exact RingQuot.mkAlgHom_rel ℂ (Or.inl ⟨c, d, rfl, rfl⟩)
  have hB : symplecticForm (Pi.single 0 1) (Pi.single 1 1) = 1 := by
    simp [symplecticForm_apply]
  simp only [ModularDouble.X, Algebra.TensorProduct.tmul_mul_tmul, one_mul, zMul,
    ← Algebra.smul_def, ← TensorProduct.smul_tmul']
  congr 1
  rw [hB, zpow_one, modularParameter, Units.val_mk0, Complex.ofReal_exp]
  congr 1
  rw [mul_assoc, Complex.I_mul_I]
  push_cast
  ring

/-- The source's standing assumption fails at this instance: `ħ = i` is not real. -/
theorem I_not_real : ¬ ∃ r : ℝ, (r : ℂ) = Complex.I := by
  rintro ⟨r, hr⟩
  have him := congrArg Complex.im hr
  simp at him

/-- What the real `ħ` is needed for fails at `ħ = i`: the first factor's parameter
`q = e^{iπ·i} = e^{-π}` is fixed by complex conjugation and its conjugate is not its inverse,
`conj q ≠ q⁻¹`, the identity on which the `∗` of the modular double rests. -/
theorem conj_modularParameter_I_ne :
    starRingEnd ℂ (modularParameter Complex.I ((1 : ℕ+) : ℕ) : ℂ) ≠
      ↑(modularParameter Complex.I ((1 : ℕ+) : ℕ))⁻¹ := by
  have hval : (modularParameter Complex.I ((1 : ℕ+) : ℕ) : ℂ) = (Real.exp (-Real.pi) : ℂ) := by
    rw [modularParameter, Units.val_mk0, Complex.ofReal_exp]
    congr 1
    rw [mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  rw [Units.val_inv_eq_inv_val, hval, Complex.conj_ofReal]
  intro h
  rw [← Complex.ofReal_inv, Complex.ofReal_inj, ← Real.exp_neg, Real.exp_eq_exp] at h
  linarith [Real.pi_pos]

end ModularDoubleWidening

import Canon.RingTheory.FormalGroup.SymmetricCocycle

noncomputable section

open MvPowerSeries

namespace FormalGroup.SymmetricCocycleSanity

/-- The additive formal group law `x + y` as an object of `fgl(k)`. -/
abbrev Ga (k : Type) [CommRing k] : FGL k := ⟨𝔾ₐ⟩

/-- The multiplicative formal group law `x + y + xy` as an object of `fgl(k)`. -/
abbrev Gm (k : Type) [CommRing k] : FGL k := ⟨𝔾ₘ⟩

/-- The degree-`1`-to-`2` differential of the symmetric cocycle complex, as a linear map. -/
abbrev dOneTwo {k : Type} [CommRing k] (Γ : FGL k) :
    symmOneCocycles k →ₗ[k] symmTwoCocycles Γ :=
  ((symmCocycleComplex Γ).d 1 2).hom

/-- `xy` is a symmetric 2-cocycle of the additive formal group law `Ga` over `ℤ`. -/
theorem X0_mul_X1_mem_symmTwoCocycles_Ga :
    (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) ∈ symmTwoCocycles (Ga ℤ) := by
  have h₁ : HasSubst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℤ) := HasSubst.X_zero
  have h₂ : HasSubst (![0, X 1] : Fin 2 → MvPowerSeries (Fin 2) ℤ) := HasSubst.zero_X
  have h₃ : HasSubst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) ℤ) := HasSubst.X_X
  have h₄ : HasSubst (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 3) ℤ) := HasSubst.X_X
  have h₅ : HasSubst (![X 1, X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) := HasSubst.X_X
  have h₆ : HasSubst (![X 0 + X 1, X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  have h₇ : HasSubst (![X 0, X 1 + X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  simp only [symmTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_eqLocus,
    LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, coe_substAlgHom,
    𝔾ₐ_toPowerSeries, subst_add h₄, subst_add h₅, subst_X h₄, subst_X h₅,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [subst_mul h₁, subst_mul h₂, subst_mul h₃, subst_mul h₄, subst_mul h₅, subst_mul h₆,
    subst_mul h₇, subst_X h₁, subst_X h₂, subst_X h₃, subst_X h₄, subst_X h₅, subst_X h₆,
    subst_X h₇, Matrix.cons_val_zero, Matrix.cons_val_one]
  and_intros <;> ring

/-- The constant `1` is not a symmetric 2-cocycle: it satisfies (b) and (c) but not the
normalisation `G(x, 0) = 0`. -/
theorem one_not_mem_symmTwoCocycles_Ga :
    (1 : MvPowerSeries (Fin 2) ℤ) ∉ symmTwoCocycles (Ga ℤ) := by
  intro h
  have h₁ : HasSubst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℤ) := HasSubst.X_zero
  simp only [symmTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_eqLocus,
    LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, coe_substAlgHom] at h
  have h' : subst (![X 0, 0] : Fin 2 → MvPowerSeries (Fin 2) ℤ)
      (1 : MvPowerSeries (Fin 2) ℤ) = 0 := by tauto
  rw [← coe_substAlgHom h₁, map_one] at h'
  exact one_ne_zero h'

/-- Over `ℤ/2`, `xy²` is not a symmetric 2-cocycle for the additive law. It is a normalised
2-cocycle, since `y ↦ y²` is additive in characteristic `2`, but it is not symmetric. -/
theorem X0_mul_X1_sq_not_mem_symmTwoCocycles_Ga_zmod2 :
    (X 0 * X 1 ^ 2 : MvPowerSeries (Fin 2) (ZMod 2)) ∉ symmTwoCocycles (Ga (ZMod 2)) := by
  intro h
  have h₃ : HasSubst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) (ZMod 2)) := HasSubst.X_X
  simp only [symmTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_eqLocus,
    LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, coe_substAlgHom] at h
  have h' : subst (![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) (ZMod 2))
      (X 0 * X 1 ^ 2 : MvPowerSeries (Fin 2) (ZMod 2)) =
      X 0 * X 1 ^ 2 := by tauto
  rw [subst_mul h₃, subst_pow h₃, subst_X h₃, subst_X h₃] at h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h'
  rw [X_pow_eq, X_pow_eq, X_def, X_def, monomial_mul_monomial, monomial_mul_monomial] at h'
  have hne : (Finsupp.single 0 1 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 1 1 + Finsupp.single 0 2 := by
    intro he
    have := DFunLike.congr_fun he 0
    simp at this
  have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) h'
  rw [coeff_monomial, coeff_monomial, if_neg hne, if_pos rfl] at this
  exact absurd this (by decide)

/-- `x²y²` is not a symmetric 2-cocycle for the additive law over `ℤ`. It is normalised and
symmetric, but `δ`-type cancellation fails: the cocycle identity differs by `2xyz² - 2x²yz`. -/
theorem X0_sq_mul_X1_sq_not_mem_symmTwoCocycles_Ga :
    (X 0 ^ 2 * X 1 ^ 2 : MvPowerSeries (Fin 2) ℤ) ∉ symmTwoCocycles (Ga ℤ) := by
  intro h
  have h₄ : HasSubst (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 3) ℤ) := HasSubst.X_X
  have h₅ : HasSubst (![X 1, X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) := HasSubst.X_X
  have h₆ : HasSubst (![X 0 + X 1, X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  have h₇ : HasSubst (![X 0, X 1 + X 2] : Fin 2 → MvPowerSeries (Fin 3) ℤ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  simp only [symmTwoCocycles, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_eqLocus,
    LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, coe_substAlgHom,
    𝔾ₐ_toPowerSeries, subst_add h₄, subst_add h₅, subst_X h₄, subst_X h₅,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h' := h.2
  simp only [subst_mul h₄, subst_mul h₅, subst_mul h₆, subst_mul h₇, subst_pow h₄, subst_pow h₅,
    subst_pow h₆, subst_pow h₇, subst_X h₄, subst_X h₅, subst_X h₆, subst_X h₇,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h'
  have h'' : (2 : MvPowerSeries (Fin 3) ℤ) * (X 0 * X 1 * X 2 ^ 2) =
      2 * (X 0 ^ 2 * X 1 * X 2) := by linear_combination h'
  rw [X_pow_eq, X_pow_eq, X_def, X_def, X_def, monomial_mul_monomial, monomial_mul_monomial,
    monomial_mul_monomial, monomial_mul_monomial, two_mul, two_mul] at h''
  have hne : (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2 : Fin 3 →₀ ℕ) ≠
      Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1 := by
    intro he
    have := DFunLike.congr_fun he 0
    simp at this
  have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2)) h''
  rw [map_add, map_add, coeff_monomial, coeff_monomial, if_pos rfl, if_neg hne] at this
  norm_num at this

/-- The coordinate `x` is a symmetric 1-cocycle (it is the `g` of `f(x) = x +_Γ εx`, which is
not a strict isomorphism). -/
theorem X_mem_symmOneCocycles : (PowerSeries.X : PowerSeries ℤ) ∈ symmOneCocycles ℤ := by
  simp [symmOneCocycles]

/-- The constant `1` is not a symmetric 1-cocycle (`g(0) ≠ 0`). -/
theorem one_not_mem_symmOneCocycles : (1 : PowerSeries ℤ) ∉ symmOneCocycles ℤ := by
  simp [symmOneCocycles]

/-- For the additive law over `ℤ`, `δ(x²) = x² + y² - (x + y)² = -2xy`: the differential sits
in degrees `1 → 2` with Rezk's sign. -/
theorem dOneTwo_Ga_X_sq :
    (dOneTwo (Ga ℤ) ⟨PowerSeries.X ^ 2, by simp [symmOneCocycles]⟩ : MvPowerSeries (Fin 2) ℤ) =
      -(2 * X 0 * X 1) := by
  show ((symmCoboundary (Ga ℤ) ⟨PowerSeries.X ^ 2, _⟩ : symmTwoCocycles (Ga ℤ)) :
    MvPowerSeries (Fin 2) ℤ) = _
  have h₀ : PowerSeries.HasSubst (X 0 : MvPowerSeries (Fin 2) ℤ) := PowerSeries.HasSubst.X 0
  have h₁ : PowerSeries.HasSubst (X 1 : MvPowerSeries (Fin 2) ℤ) := PowerSeries.HasSubst.X 1
  have h₂ : PowerSeries.HasSubst (X 0 + X 1 : MvPowerSeries (Fin 2) ℤ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  simp only [symmCoboundary, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply,
    PowerSeries.coe_substAlgHom, Submodule.subtype_apply, Ga, 𝔾ₐ_toPowerSeries]
  rw [PowerSeries.subst_pow h₀, PowerSeries.subst_pow h₁, PowerSeries.subst_pow h₂,
    PowerSeries.subst_X h₀, PowerSeries.subst_X h₁, PowerSeries.subst_X h₂]
  ring

/-- For the multiplicative law over `ℤ`, `δ(x) = x + y - (x + y + xy) = -xy`: the differential
uses the Γ-sum inside `g` and the ordinary sum outside. -/
theorem dOneTwo_Gm_X :
    (dOneTwo (Gm ℤ) ⟨PowerSeries.X, by simp [symmOneCocycles]⟩ : MvPowerSeries (Fin 2) ℤ) =
      -(X 0 * X 1) := by
  show ((symmCoboundary (Gm ℤ) ⟨PowerSeries.X, _⟩ : symmTwoCocycles (Gm ℤ)) :
    MvPowerSeries (Fin 2) ℤ) = _
  have h₀ : PowerSeries.HasSubst (X 0 : MvPowerSeries (Fin 2) ℤ) := PowerSeries.HasSubst.X 0
  have h₁ : PowerSeries.HasSubst (X 1 : MvPowerSeries (Fin 2) ℤ) := PowerSeries.HasSubst.X 1
  have h₂ : PowerSeries.HasSubst (X 0 + X 1 + X 0 * X 1 : MvPowerSeries (Fin 2) ℤ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  simp only [symmCoboundary, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply,
    PowerSeries.coe_substAlgHom, Submodule.subtype_apply, Gm, 𝔾ₘ_toPowerSeries]
  rw [PowerSeries.subst_X h₀, PowerSeries.subst_X h₁, PowerSeries.subst_X h₂]
  ring

/-- Every symmetric 1-cocycle has lowest term of degree at least `1`: `F₁ Z¹_sym = Z¹_sym`. -/
theorem symmOneCocycleFiltration_one_eq_top : symmOneCocycleFiltration ℤ 1 = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  have hg : g.1.constantCoeff = 0 := by have := g.2; simp_all [symmOneCocycles]
  simpa [symmOneCocycleFiltration, PowerSeries.one_le_order_iff_constCoeff_eq_zero] using hg

/-- `x` has lowest-degree term of degree exactly `1`: it lies in `F₁ Z¹_sym` but not `F₂ Z¹_sym`. -/
theorem X_mem_symmOneCocycleFiltration :
    (⟨PowerSeries.X, X_mem_symmOneCocycles⟩ : symmOneCocycles ℤ) ∈ symmOneCocycleFiltration ℤ 1 ∧
      (⟨PowerSeries.X, X_mem_symmOneCocycles⟩ : symmOneCocycles ℤ) ∉
        symmOneCocycleFiltration ℤ 2 := by
  norm_num [symmOneCocycleFiltration, PowerSeries.order_X]

/-- `xy` has lowest-degree term of total degree exactly `2`: it lies in `F₂ Z²_sym(𝔾ₐ)` but not
in `F₃ Z²_sym(𝔾ₐ)`. -/
theorem X0_mul_X1_mem_symmTwoCocycleFiltration :
    (⟨X 0 * X 1, X0_mul_X1_mem_symmTwoCocycles_Ga⟩ : symmTwoCocycles (Ga ℤ)) ∈
        symmTwoCocycleFiltration (Ga ℤ) 2 ∧
      (⟨X 0 * X 1, X0_mul_X1_mem_symmTwoCocycles_Ga⟩ : symmTwoCocycles (Ga ℤ)) ∉
        symmTwoCocycleFiltration (Ga ℤ) 3 := by
  have ho : (X 0 * X 1 : MvPowerSeries (Fin 2) ℤ).order = 2 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one, order_monomial_of_ne_zero one_ne_zero]
    simp
  norm_num [symmTwoCocycleFiltration, ho]

end FormalGroup.SymmetricCocycleSanity

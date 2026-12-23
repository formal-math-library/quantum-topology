/-
Tests of the genus two Macdonald basis and its Gaussian operators.
-/
import Canon.DAHA.GenusTwo.Macdonald.Sanity
import Canon.DAHA.GenusTwo.Operators.Sanity
import Canon.DAHA.GenusTwo.Twist
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique
import Canon.Lemmas.Links3.DAHA.MacdonaldBasisExists
import Canon.Published3.DAHA.MacdonaldBasis

/-!
# Tests for the Macdonald basis
-/

noncomputable section

open GenusTwoDAHA GenusTwoDAHA.MacdonaldTests GenusTwoDAHA.OperatorTests

namespace Published3.GenusTwoDAHA

namespace MacdonaldBasisTests

variable {K : Type*} [Field K] {u w : Kˣ}
  {b b' : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} K (symmetricPolynomials K)}

/-- There is at most one Macdonald basis. -/
theorem isMacdonaldBasis_unique (h : IsMacdonaldBasis u w b) (h' : IsMacdonaldBasis u w b') :
    b = b' := by
  obtain ⟨Ψ, hΨ, hb⟩ := h
  obtain ⟨Ψ', hΨ', hb'⟩ := h'
  refine Module.Basis.eq_of_apply_eq fun j => Subtype.ext ?_
  rw [hb, hb', hΨ.unique hΨ']

/-- For generic parameters the Macdonald basis exists. -/
theorem exists_isMacdonaldBasis [CharZero K] (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) : ∃ b, IsMacdonaldBasis u w b :=
  exists_basis_isMacdonaldFamily hg h₂

/-- The Macdonald basis exists for the formal parameters of the source, over the rationals. -/
theorem exists_isMacdonaldBasis_formal : ∃ b, IsMacdonaldBasis (qFourth ℚ) (tFourth ℚ) b :=
  exists_isMacdonaldBasis isGeneric_parameters qtBracket_parameters_neg_one_two

/-- The Macdonald basis exists at `q = 16`, `t = 81`. -/
theorem exists_isMacdonaldBasis_two_three :
    ∃ b, IsMacdonaldBasis (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 3 three_ne_zero) b :=
  exists_basis_isMacdonaldFamily_two_three

/-- The Macdonald polynomial of the triple `(0, 0, 0)` is `1`. -/
theorem isMacdonaldBasis_zero (h : IsMacdonaldBasis u w b) :
    (b ⟨0, isAdmissible_zero⟩ : RatFun K) = 1 := by
  obtain ⟨Ψ, hΨ, hb⟩ := h
  rw [hb, hΨ.2.1]

/-- A Macdonald basis multiplied by a number other than `1` is no Macdonald basis. -/
theorem not_isMacdonaldBasis_unitsSMul (h : IsMacdonaldBasis u w b) {c : Kˣ} (hc : c ≠ 1) :
    ¬ IsMacdonaldBasis u w (b.unitsSMul fun _ => c) := fun h' => by
  have e := isMacdonaldBasis_zero h'
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul, isMacdonaldBasis_zero h,
    Algebra.smul_def, mul_one, ← map_one (algebraMap K (RatFun K))] at e
  exact hc (Units.ext ((algebraMap K (RatFun K)).injective e))

/-- The members of the Macdonald basis are eigenfunctions of the operators of the `A` loops. -/
theorem knotOperator_A_isMacdonaldBasis [CharZero K] (hg : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) (h : IsMacdonaldBasis u w b)
    (j : {j : Fin 3 → ℤ // IsAdmissible j}) (k : Fin 3) :
    knotOperator u w (.A k) (b j) =
      ((u : K) ^ (2 * j.1 k) * (w : K) ^ (2 : ℤ) + (u : K) ^ (-(2 * j.1 k)) * (w : K) ^ (-2 : ℤ)) •
        (b j : RatFun K) := by
  obtain ⟨Ψ, hΨ, hb⟩ := h
  rw [hb]
  exact (knotOperator_apply_family hg h₂ hΨ j.2 k).2

/-- The Gaussian operator multiplies the Macdonald polynomial of `j` by `q^{j_k²/4} t^{j_k/2}`. -/
theorem gaussianOperator_apply (h : IsMacdonaldBasis u w b) (k : Fin 3)
    (j : {j : Fin 3 → ℤ // IsAdmissible j}) :
    gaussianOperator u w k (b j) = ((u : K) ^ (j.1 k * j.1 k) * (w : K) ^ (2 * j.1 k)) • b j := by
  have hex : ∃ b, IsMacdonaldBasis u w b := ⟨b, h⟩
  obtain rfl : hex.choose = b := isMacdonaldBasis_unique hex.choose_spec h
  rw [gaussianOperator, dif_pos hex, Module.Basis.equiv_apply, Equiv.refl_apply,
    Module.Basis.unitsSMul_apply, Units.smul_def]
  simp

/-- The three Gaussian operators commute. -/
theorem gaussianOperator_comm (i k : Fin 3) (f : symmetricPolynomials K) :
    gaussianOperator u w i (gaussianOperator u w k f) =
      gaussianOperator u w k (gaussianOperator u w i f) := by
  by_cases hex : ∃ b, IsMacdonaldBasis u w b
  · obtain ⟨b, hb⟩ := hex
    have h : (gaussianOperator u w i).toLinearMap ∘ₗ (gaussianOperator u w k).toLinearMap =
        (gaussianOperator u w k).toLinearMap ∘ₗ (gaussianOperator u w i).toLinearMap :=
      b.ext fun j => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, gaussianOperator_apply hb, map_smul]
        exact smul_comm _ _ _
    exact LinearMap.congr_fun h f
  · rw [gaussianOperator, gaussianOperator, dif_neg hex, dif_neg hex]

/-- The adjoint action `a_k` of the library is the conjugation by the Gaussian operator. -/
theorem isAAutomorphism_iff (h : IsMacdonaldBasis u w b) {k : Fin 3}
    {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)} :
    (∃ Ψ, IsAAutomorphism u w Ψ k α) ↔ ∀ f, α f = (gaussianOperator u w k).symm.toLinearMap ∘ₗ
      f ∘ₗ (gaussianOperator u w k).toLinearMap := by
  have ⟨Φ, hΦ, hb⟩ := h
  constructor
  · rintro ⟨Ψ, hΨ, -, G, hG, hα⟩ f
    have hbΨ : ∀ j, b j = Ψ j := fun j =>
      Subtype.ext ((hb j).trans (congrFun (hΦ.unique hΨ) j))
    have e : G = gaussianOperator u w k := LinearEquiv.toLinearMap_injective (b.ext fun j =>
      (congrArg G (hbΨ j)).trans ((hG j j.2).trans
        ((congrArg _ (hbΨ j).symm).trans (gaussianOperator_apply h k j).symm)))
    rw [hα f, e]
  · classical
    intro hα
    let Ψ : (Fin 3 → ℤ) → symmetricPolynomials K := fun j =>
      if hj : IsAdmissible j then b ⟨j, hj⟩ else 0
    have hΨ : (fun j => (Ψ j : RatFun K)) = Φ := funext fun j => by
      by_cases hj : IsAdmissible j
      · simp only [Ψ, dif_pos hj, hb]
      · simp only [Ψ, dif_neg hj, hΦ.1 j hj, ZeroMemClass.coe_zero]
    refine ⟨Ψ, hΨ ▸ hΦ, ?_, gaussianOperator u w k, fun j hj => ?_, hα⟩
    · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j, dif_pos j.2⟩
    · simp only [Ψ, dif_pos hj, gaussianOperator_apply h]

/-- The Gaussian operators fix the constants. -/
theorem gaussianOperator_one (h : IsMacdonaldBasis u w b) (k : Fin 3) :
    gaussianOperator u w k ⟨1, one_mem_symmetricPolynomials⟩ =
      ⟨1, one_mem_symmetricPolynomials⟩ := by
  have e : b ⟨0, isAdmissible_zero⟩ = ⟨1, one_mem_symmetricPolynomials⟩ :=
    Subtype.ext (isMacdonaldBasis_zero h)
  have e' := gaussianOperator_apply h k ⟨0, isAdmissible_zero⟩
  simpa [e] using e'

/-- The operator `A_1` multiplies `x₁₂ + x₁₂⁻¹` by `q^{1/4} t^{1/2}`, and `A_3` fixes it. -/
theorem gaussianOperator_sumInv (h : IsMacdonaldBasis u w b) :
    gaussianOperator u w 0 ⟨X 2 + (X 2)⁻¹, add_inv_mem_symmetricPolynomials 2⟩ =
        ((u : K) * (w : K) ^ 2) • ⟨X 2 + (X 2)⁻¹, add_inv_mem_symmetricPolynomials 2⟩ ∧
      gaussianOperator u w 2 ⟨X 2 + (X 2)⁻¹, add_inv_mem_symmetricPolynomials 2⟩ =
        ⟨X 2 + (X 2)⁻¹, add_inv_mem_symmetricPolynomials 2⟩ := by
  have ⟨Φ, hΦ, hb⟩ := h
  have e : (⟨X 2 + (X 2)⁻¹, add_inv_mem_symmetricPolynomials 2⟩ : symmetricPolynomials K) =
      pieriCoefficient u w 1 1 0 0 0 • b ⟨![1, 1, 0], isAdmissible_one_one_zero⟩ :=
    Subtype.ext (by rw [Submodule.coe_smul, hb]; exact pieri_one_one_zero hΦ)
  rw [e]
  constructor
  · rw [map_smul, gaussianOperator_apply h, smul_comm]
    simp
  · rw [map_smul, gaussianOperator_apply h]
    simp

end MacdonaldBasisTests

end Published3.GenusTwoDAHA

end

/-
Tests for `Canon.Published2.IntegerSystem`.
-/
import Canon.Published2.IntegerSystem
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Projective

/-!
# Tests for certificates of systems without integer solutions

* The theorem of the alternative: a system has a certificate exactly when it has no solution in
  integers.
* Systems with two unknowns that have rational solutions, with and without integer ones.
-/

namespace Published2.IntegerSystemSanity

open Matrix IntegerSystem

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℚ} {b y : m → ℚ}

/-- A system with a certificate has no solution in integers. -/
theorem mulVec_ne_of_isCertificate (h : IsCertificate A b y) (x : n → ℤ) : A *ᵥ (fun j => (x j : ℚ)) ≠ b := by
  rintro rfl
  choose k hk using h.1
  refine h.2 ⟨∑ j, k j * x j, ?_⟩
  rw [dotProduct_mulVec]
  simp [dotProduct, hk]

/-- A system without solutions in integers has a certificate. -/
theorem exists_isCertificate (h : ∀ x : n → ℤ, A *ᵥ (fun j => (x j : ℚ)) ≠ b) :
    ∃ y, IsCertificate A b y := by
  classical
  let f : (n → ℤ) →ₗ[ℤ] (m → ℚ) :=
    (A.mulVecLin.toAddMonoidHom.comp
      (AddMonoidHom.compLeft (Int.castAddHom ℚ) n)).toIntLinearMap
  have hf : ∀ x, f x = A *ᵥ (fun j => (x j : ℚ)) := fun x => rfl
  let M : Submodule ℤ (m → ℚ) := LinearMap.range f ⊔ ℤ ∙ b
  have hfM : ∀ x, f x ∈ M := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hbM : b ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  have : Module.Finite ℤ M := Module.Finite.iff_fg.2
    (Submodule.FG.sup (Module.Finite.iff_fg.1 inferInstance) (Submodule.fg_span_singleton b))
  let N : Submodule ℤ M := (LinearMap.range f).comap M.subtype
  have hb : N.mkQ ⟨b, hbM⟩ ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    rintro ⟨x, hx⟩
    exact h x hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hb
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
    ((c.comp N.mkQ.toAddMonoidHom).toIntLinearMap) (QuotientAddGroup.mk'_surjective _)
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℚ).extension_property M.subtype
    M.injective_subtype ψ
  have hgψ : ∀ (v : m → ℚ) (hv : v ∈ M), ((g v : ℚ) : AddCircle (1 : ℚ)) = c (N.mkQ ⟨v, hv⟩) := by
    intro v hv
    have h₁ := LinearMap.congr_fun hg ⟨v, hv⟩
    exact (congrArg (QuotientAddGroup.mk : ℚ → AddCircle (1 : ℚ)) h₁).trans
      (LinearMap.congr_fun hψ ⟨v, hv⟩)
  have hy : ∀ v : m → ℚ, (fun i => g (Pi.single i 1)) ⬝ᵥ v = g v := by
    intro v
    conv_rhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (v i) = v i • (Pi.single i 1 : m → ℚ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_rat_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => g (Pi.single i 1), fun j => ?_, fun ⟨k, hk⟩ => hc ?_⟩
  · have h₁ : f (Pi.single j 1) = fun i => A i j := by
      ext i
      simp [hf, mulVec, dotProduct, Pi.single_apply]
    have h₂ : N.mkQ ⟨f (Pi.single j 1), hfM _⟩ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨_, rfl⟩
    have h₃ := hgψ _ (hfM (Pi.single j 1))
    rw [h₂, map_zero, AddCircle.coe_eq_zero_iff] at h₃
    obtain ⟨k, hk⟩ := h₃
    exact ⟨k, (hy _).trans ((congrArg g h₁).symm.trans (hk.symm.trans (zsmul_one k)))⟩
  · rw [← hgψ b hbM, ← hy, hk, AddCircle.coe_eq_zero_iff]
    exact ⟨k, zsmul_one k⟩

/-- The theorem of the alternative for systems of linear equations and integers. -/
theorem exists_isCertificate_iff :
    (∃ y, IsCertificate A b y) ↔ ¬ ∃ x : n → ℤ, A *ᵥ (fun j => (x j : ℚ)) = b :=
  ⟨fun ⟨_, h⟩ ⟨x, hx⟩ => mulVec_ne_of_isCertificate h x hx, fun h => exists_isCertificate fun x hx => h ⟨x, hx⟩⟩

/-- The equation `2 x = 1` has the certificate `1 / 2`. -/
theorem isCertificate_half : IsCertificate !![2] ![1] ![(1 : ℚ) / 2] := by
  refine ⟨fun j => ⟨1, ?_⟩, ?_⟩
  · fin_cases j
    simp [vecMul, dotProduct]
  · rintro ⟨k, hk⟩
    have h : (1 : ℚ) = ((2 * k : ℤ) : ℚ) := by
      simp [dotProduct] at hk
      push_cast
      linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast h
    omega

/-- The same weight is no certificate for `2 x = 4`, whose solution is an integer. -/
theorem not_isCertificate_half : ¬ IsCertificate !![2] ![4] ![(1 : ℚ) / 2] :=
  fun h => h.2 ⟨2, by norm_num [dotProduct]⟩

/-- Nor is the weight `1 / 4` for `2 x = 1`, as it makes the coefficient of `x` a fraction. -/
theorem not_isCertificate_quarter : ¬ IsCertificate !![2] ![1] ![(1 : ℚ) / 4] := by
  rintro ⟨h, -⟩
  obtain ⟨k, hk⟩ := h 0
  have h : (1 : ℚ) = ((2 * k : ℤ) : ℚ) := by
    simp [vecMul, dotProduct] at hk
    push_cast
    linarith
  have : (1 : ℤ) = 2 * k := by exact_mod_cast h
  omega

/-- Two equations: `x + y = 0` and `x - y = 1` have one rational solution and none in integers,
and half of their sum is the certificate. -/
theorem isCertificate_two : IsCertificate !![1, 1; 1, -1] ![0, 1] ![(1 : ℚ) / 2, 1 / 2] := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · exact ⟨1, by norm_num [vecMul, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨0, by norm_num [vecMul, dotProduct, Fin.sum_univ_two]⟩
  · rintro ⟨k, hk⟩
    have h : (1 : ℚ) = ((2 * k : ℤ) : ℚ) := by
      simp [dotProduct, Fin.sum_univ_two] at hk
      push_cast
      linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast h
    omega

end Published2.IntegerSystemSanity

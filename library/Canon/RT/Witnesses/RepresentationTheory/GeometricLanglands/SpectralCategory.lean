import Canon.RepresentationTheory.GeometricLanglands.SpectralCategory
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open GeometricLanglands Matrix

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralCategory

/-- The lower-triangular `2 × 2` matrices over `ℚ`, the Lie algebra `𝔟⁻ ⊆ 𝔤𝔩₂`. -/
def lowerBorelAlg : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {X | X 0 1 = 0}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.add_apply, hX, hY, add_zero]
  zero_mem' := rfl
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.smul_apply, hX, smul_zero]

/-- The lower Borel `B⁻ ⊆ GL₂(ℚ)`. -/
def lowerBorel : Subgroup (GL (Fin 2) ℚ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_apply, Fin.sum_univ_two] at *
    rw [hg, hh, mul_zero, zero_mul, add_zero]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have h1 := congrFun (congrFun g.inv_mul 0) 1
    have h2 := congrFun (congrFun g.inv_mul 1) 1
    simp only [mul_apply, Fin.sum_univ_two, hg, mul_zero, zero_add,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_eq] at h1 h2
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rw [h, mul_zero] at h2; exact absurd h2 zero_ne_one

/-- The matrix of `g ∈ B⁻`. -/
abbrev mat (g : lowerBorel) : Matrix (Fin 2) (Fin 2) ℚ :=
  ((g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)

/-- The matrix of `g⁻¹` for `g ∈ B⁻`. -/
abbrev matInv (g : lowerBorel) : Matrix (Fin 2) (Fin 2) ℚ :=
  (((g : GL (Fin 2) ℚ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)

lemma mat_zero_one (g : lowerBorel) : mat g 0 1 = 0 := g.2

lemma matInv_zero_one (g : lowerBorel) : matInv g 0 1 = 0 :=
  lowerBorel.inv_mem g.2

lemma mat_mul (g h : lowerBorel) : mat (g * h) = mat g * mat h := rfl

lemma matInv_mul (g h : lowerBorel) : matInv (g * h) = matInv h * matInv g := by
  simp [matInv]

lemma mat_one : mat 1 = 1 := rfl

lemma matInv_one : matInv 1 = 1 := by simp [matInv]

/-- The diagonal entries of `g ∈ B⁻` are inverse to those of `g⁻¹`. -/
lemma diag_mul_inv (g : lowerBorel) (i : Fin 2) :
    mat g i i * matInv g i i = 1 ∧ matInv g i i * mat g i i = 1 := by
  have hg := mat_zero_one g
  have hi := matInv_zero_one g
  have h1 := congrFun (congrFun (g : GL (Fin 2) ℚ).mul_inv i) i
  have h2 := congrFun (congrFun (g : GL (Fin 2) ℚ).inv_mul i) i
  simp only [mul_apply, Fin.sum_univ_two, one_apply_eq] at h1 h2
  fin_cases i <;> simp_all

/-- The adjoint action of `B⁻` on `𝔟⁻`, `X ↦ g X g⁻¹`. -/
def lowerAd : Representation ℚ lowerBorel lowerBorelAlg where
  toFun g :=
    { toFun X := ⟨mat g * X * matInv g, by
        have hg := mat_zero_one g
        have hi := matInv_zero_one g
        have hX : (X : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := X.2
        show (mat g * X * matInv g) 0 1 = 0
        simp only [mul_apply, Fin.sum_univ_two, hg, hX, hi]
        ring⟩
      map_add' X Y := Subtype.ext (by simp [mul_add, add_mul])
      map_smul' c X := Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    show mat 1 * X * matInv 1 = X
    rw [mat_one, matInv_one, one_mul, mul_one])
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by
    show mat (g * h) * X * matInv (g * h) = mat g * (mat h * X * matInv h) * matInv g
    rw [mat_mul, matInv_mul]
    simp only [mul_assoc])

/-- The Levi quotient `B⁻ → T = ℚˣ × ℚˣ`, the diagonal entries. -/
def diagQuot : lowerBorel →* ℚˣ × ℚˣ :=
  MonoidHom.mk' (fun g =>
    (⟨mat g 0 0, matInv g 0 0, (diag_mul_inv g 0).1, (diag_mul_inv g 0).2⟩,
      ⟨mat g 1 1, matInv g 1 1, (diag_mul_inv g 1).1, (diag_mul_inv g 1).2⟩))
    fun g h => by
      have hg := mat_zero_one g
      have hh := mat_zero_one h
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · show mat (g * h) 0 0 = mat g 0 0 * mat h 0 0
        rw [mat_mul, mul_apply, Fin.sum_univ_two, hg, zero_mul, add_zero]
      · show mat (g * h) 1 1 = mat g 1 1 * mat h 1 1
        rw [mat_mul, mul_apply, Fin.sum_univ_two, hh, mul_zero, zero_add]


end RT.Witnesses.RepresentationTheory.GeometricLanglands.SpectralCategory

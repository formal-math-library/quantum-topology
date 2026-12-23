import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexTerm
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.CellSaddle
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.SaddleSymmetry

/-!
# The symmetries of the simplex of a double twist knot

Each of the two colours of a double twist knot may be reflected, `u ↦ 1 - u`.  These reflections
extend to real affine symmetries of the simplex, which permute its corners and preserve the
potential.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.flip`: the symmetries, indexed by two signs.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.simplexPotential_flip`: the potential is symmetric.
* `KashaevVolumeConjecture.DoubleTwist.simplexLimit_flip`: the limit of the terms is symmetric at a
  critical point.
-/

noncomputable section

open Complex Finset
open VolumeConjecture.Expansion
open WRT.FigureEightAsymptotics (lob)
open scoped Real Matrix

namespace KashaevVolumeConjecture.DoubleTwist

open LatticeSaddle

variable {σ τ : ℝ} {z : Fin 3 → ℂ}

/-- The linear part of the symmetry that reflects the two colours according to two signs. -/
def flipMatrix (σ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![σ, 0, 0; 0, τ, 0; (σ - σ * τ) / 2, (τ - σ * τ) / 2, σ * τ]

/-- The image of the origin under this symmetry. -/
def flipVector (σ τ : ℝ) : Fin 3 → ℝ :=
  ![(1 - σ) / 2, (1 - τ) / 2, (3 - σ - τ - σ * τ) / 4]

/-- The linear part of a flip of the simplex is an involution. -/
theorem flipMatrix_mul_self (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    flipMatrix σ τ * flipMatrix σ τ = 1 := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp [flipMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- The symmetry of the simplex that reflects the two colours according to two signs. -/
def flip (σ τ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ := affineMap (flipMatrix σ τ) (flipVector σ τ) z

/-- The coordinates of a flipped point of the simplex. -/
theorem flip_apply (σ τ : ℝ) (z : Fin 3 → ℂ) : flip σ τ z =
    ![σ * z 0 + (1 - σ) / 2, τ * z 1 + (1 - τ) / 2, (σ - σ * τ) / 2 * z 0 + (τ - σ * τ) / 2 * z 1 +
      σ * τ * z 2 + (3 - σ - τ - σ * τ) / 4] := by
  ext i
  fin_cases i <;> simp [flip, affineMap, flipMatrix, flipVector, realVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The symmetry permutes the corners. -/
theorem exists_corner_flip (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ e : Equiv.Perm (Fin 4), (∀ z i, corner (flip σ τ z) i = corner z (e i)) ∧
      ∀ g : Fin 4 → ℂ, g 0 * g 1 = g 2 * g 3 → g (e 0) * g (e 1) = g 0 * g 1 := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · refine ⟨1, fun z i => ?_, fun g hg => rfl⟩
    fin_cases i <;> simp [flip_apply, corner] <;> ring
  · refine ⟨Function.Involutive.toPerm ![3, 2, 1, 0] (by unfold Function.Involutive; decide),
      fun z i => ?_, fun g hg => ?_⟩
    · fin_cases i <;> simp [flip_apply, corner] <;> ring
    · simpa [mul_comm] using hg.symm
  · refine ⟨Function.Involutive.toPerm ![2, 3, 0, 1] (by unfold Function.Involutive; decide),
      fun z i => ?_, fun g hg => ?_⟩
    · fin_cases i <;> simp [flip_apply, corner] <;> ring
    · simpa using hg.symm
  · refine ⟨Function.Involutive.toPerm ![1, 0, 3, 2] (by unfold Function.Involutive; decide),
      fun z i => ?_, fun g hg => ?_⟩
    · fin_cases i <;> simp [flip_apply, corner] <;> ring
    · simp [mul_comm]

/-- Conditions on all corners are symmetric. -/
theorem forall_corner_flip {p : ℂ → Prop} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    (∀ i, p (corner (flip σ τ z) i)) ↔ ∀ i, p (corner z i) := by
  obtain ⟨e, he, -⟩ := exists_corner_flip hσ hτ
  simp only [he]
  exact e.forall_congr_left.trans (by simp)

/-- The potential is symmetric. -/
theorem simplexPotential_flip (k l : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    simplexPotential k l (flip σ τ z) = simplexPotential k l z := by
  obtain ⟨e, he, -⟩ := exists_corner_flip hσ hτ
  have h1 : ∀ ρ : ℝ, ρ = 1 ∨ ρ = -1 → ∀ w : ℂ,
      (ρ * w + (1 - ρ) / 2 - 1 / 2) ^ 2 = (w - 1 / 2) ^ 2 := by
    rintro ρ (rfl | rfl) w <;> push_cast <;> ring
  simp only [simplexPotential, simplexRate, he, Equiv.sum_comp e fun i => lob (π * corner z i)]
  simp only [flip_apply, Matrix.cons_val, h1 σ hσ, h1 τ hτ]

/-- The limit of the terms changes by the product of the signs at a critical point. -/
theorem simplexLimit_flip (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hz : sin (π * corner z 0) * sin (π * corner z 1) =
      sin (π * corner z 2) * sin (π * corner z 3)) :
    simplexLimit (flip σ τ z) = σ * τ * simplexLimit z := by
  obtain ⟨e, he, he'⟩ := exists_corner_flip hσ hτ
  have h1 : ∀ ρ : ℝ, ρ = 1 ∨ ρ = -1 → ∀ w : ℂ,
      sin (2 * π * (ρ * w + (1 - ρ) / 2)) = ρ * sin (2 * π * w) := by
    rintro ρ (rfl | rfl) w
    · simp
    · rw [show 2 * π * (((-1 : ℝ) : ℂ) * w + (1 - ((-1 : ℝ) : ℂ)) / 2) = 2 * π - 2 * π * w by
        push_cast; ring, sin_two_pi_sub]
      simp
  rw [simplexLimit, simplexLimit, he, he, he' (fun i => sin (π * corner z i)) hz, flip_apply]
  simp only [Matrix.cons_val, h1 σ hσ, h1 τ hτ]
  ring

/-- The exponents on the four lines are symmetric up to a constant. -/
theorem linePotential_flip (k l : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    linePotential (simplexPotential k l) σ τ z =
      linePotential (simplexPotential k l) 1 1 (flip σ τ z) + π * I * (2 - σ - τ) := by
  rw [linePotential, linePotential, simplexPotential_flip k l hσ hτ, flip_apply]
  simp only [Matrix.cons_val]
  push_cast
  ring

end KashaevVolumeConjecture.DoubleTwist

end

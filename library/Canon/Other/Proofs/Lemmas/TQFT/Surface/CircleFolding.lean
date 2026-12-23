import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Fold
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.ForgetOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.OddLevelProduct

/-!
# Folding the circles of a power of the circle

An involution of the indices of circles gives a free involution of the circles, which exchanges
two circles of a pair and turns a circle paired with itself by a half turn. Its folded cylinder
consists of annuli and Möbius bands.

## Main definitions

* `circleFolding σ hσ`: the free involution.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Canon.TQFT

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- The circles exchanged by `σ`, turned as in `foldTurn`. -/
def foldMap : (circlePower n).manifold.carrier → (circlePower n).manifold.carrier :=
  circlePowerMap n fun i z ↦ circlePowerIncl n (σ i) (foldTurn σ i * z)

theorem foldMap_incl (i : Fin n) (z : Circle) :
    foldMap σ (circlePowerIncl n i z) = circlePowerIncl n (σ i) (foldTurn σ i * z) :=
  circlePowerMap_incl _ i z

theorem contMDiff_foldMap : ContMDiff (𝓡 1) (𝓡 1) ∞ (foldMap σ) := fun x ↦ by
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  refine ((isLocalDiffeomorph_circlePowerIncl n i z).contMDiffAt_comp_iff_o).1 ?_
  rw [show foldMap σ ∘ circlePowerIncl n i =
    circlePowerIncl n (σ i) ∘ fun z ↦ foldTurn σ i * z from funext (foldMap_incl σ i)]
  exact ((isLocalDiffeomorph_circlePowerIncl n (σ i)).contMDiff.comp contMDiff_mul_left) z

variable (hσ : ∀ i, σ (σ i) = i)

include hσ in
theorem foldMap_foldMap (x : (circlePower n).manifold.carrier) : foldMap σ (foldMap σ x) = x := by
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  rw [foldMap_incl, foldMap_incl, hσ, foldTurn_apply, ← mul_assoc, foldTurn_mul_self, one_mul]

theorem exp_pi_ne_one : Circle.exp π ≠ 1 := fun h ↦ by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have h1 : (m : ℝ) * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : m * 2 = 1 := by exact_mod_cast h1
  omega

theorem foldMap_ne (x : (circlePower n).manifold.carrier) : foldMap σ x ≠ x := by
  obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
  intro h
  rw [foldMap_incl] at h
  obtain ⟨hi, hz⟩ := Prod.ext_iff.1
    (circlePowerIncl_injective n (a₁ := (σ i, foldTurn σ i * z)) (a₂ := (i, z)) h)
  rw [foldTurn, if_pos hi] at hz
  exact exp_pi_ne_one (mul_right_cancel (hz.trans (one_mul z).symm))

/-- The free involution of the circles. -/
def circleFolding : (circlePower n).manifold.forget.FreeInvolution where
  toDiffeomorph :=
    { toFun := foldMap σ
      invFun := foldMap σ
      left_inv := foldMap_foldMap σ hσ
      right_inv := foldMap_foldMap σ hσ
      contMDiff_toFun := contMDiff_foldMap σ
      contMDiff_invFun := contMDiff_foldMap σ }
  apply_apply := foldMap_foldMap σ hσ
  apply_ne := foldMap_ne σ

theorem circleFolding_incl (i : Fin n) (z : Circle) :
    (circleFolding σ hσ).toDiffeomorph (circlePowerIncl n i z) =
      circlePowerIncl n (σ i) (foldTurn σ i * z) :=
  foldMap_incl σ i z

end Canon.TQFT

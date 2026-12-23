/-
The coset of a gauge deep in a cusp.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.LiftedHolonomy

/-!
# A gauge deep in a cusp

Where the group translates in the coordinate `H`, high above, every gauge takes values in the
coset `H B` of the upper triangular group: it takes values in one coset on the connected deep part
of the horoball, and the translation fixes only that one.

## Main results

* `VolumeConjecture.Expansion.exists_forall_triangular`
-/

noncomputable section

open Filter Topology Set Matrix
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The product of upper triangular matrices is upper triangular. -/
theorem mul_apply_one_zero_eq_zero {A B : SL(2, ℂ)}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) (hB : (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {g : UpperHalfSpace → SL(2, ℂ)}

/-- **High above in the coordinate of a translation of the group a gauge is triangular in that
coordinate.** -/
theorem exists_forall_triangular (hg : S.IsGauge g) {H : SL(2, ℂ)} {a : ℂ} {m : S.Γ} (ha : a ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (H • p) = H • UpperHalfSpace.shift a p) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ q : UpperHalfSpace, T < q.t →
      ((H⁻¹ * g (H • q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  obtain ⟨-, heq, K, hK, hK'⟩ := hg
  obtain ⟨T, hT, hnot⟩ := S.exists_forall_lt_t_apply_notMem ha hm hK
  refine ⟨T, hT, fun q hq => ?_⟩
  set B := (fun p : UpperHalfSpace => H • p) '' {p | T < p.t}
  let R : UpperHalfSpace → UpperHalfSpace → Prop := fun x y =>
    (((g x)⁻¹ * g y : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  have hR : ∀ x ∈ B, ∀ y ∈ B, R x y := by
    intro x hx y hy
    refine (isPreconnected_image_smul_setOf_lt_t H (zero_le_one.trans hT)).induction₂ R
      (fun z hz => ?_) (fun z₁ z₂ z₃ _ _ _ h₁ h₂ => ?_) (fun z₁ z₂ _ _ h => ?_) hx hy
    · obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨h, hmem, hh⟩ := hK' (H • p) fun γ hγ => hnot p hp γ hγ
      filter_upwards [nhdsWithin_le_nhds ((isOpen_horoball h).mem_nhds hmem)] with y' hy'
      show R (H • p) y'
      simp only [R]
      rw [show (g (H • p))⁻¹ * g y' = (h⁻¹ * g (H • p))⁻¹ * (h⁻¹ * g y') by group]
      exact mul_apply_one_zero_eq_zero (inv_lower_left_eq_zero _ (hh _ hmem)) (hh _ hy')
    · simp only [R] at h₁ h₂ ⊢
      rw [show (g z₁)⁻¹ * g z₃ = (g z₁)⁻¹ * g z₂ * ((g z₂)⁻¹ * g z₃) by group]
      exact mul_apply_one_zero_eq_zero h₁ h₂
    · simp only [R] at h ⊢
      rw [show (g z₂)⁻¹ * g z₁ = ((g z₁)⁻¹ * g z₂)⁻¹ by group]
      exact inv_lower_left_eq_zero _ h
  have hmem : H • UpperHalfSpace.shift a q ∈ B :=
    ⟨_, (show T < (UpperHalfSpace.shift a q).t from hq), rfl⟩
  have h1 := hR (H • q) ⟨q, hq, rfl⟩ _ hmem
  have hmoe : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      moebius (H * translationMatrix a * H⁻¹) := by
    rw [map_mul, map_mul, map_inv, moebius_translationMatrix]
    exact eq_conj_translation hm
  have h2 := heq _ m.2 (H • q)
  rw [hm] at h2
  rw [hmoe, ← map_mul] at h2
  set M : SL(2, ℂ) := H⁻¹ * g (H • q) with hM
  have h3 : ((M⁻¹ * translationMatrix a * M : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rcases eq_or_eq_neg_of_moebius_eq h2 with e | e
    · simp only [R, e] at h1
      rwa [show M⁻¹ * translationMatrix a * M =
        (g (H • q))⁻¹ * (H * translationMatrix a * H⁻¹ * g (H • q)) by rw [hM]; group]
    · simp only [R, e] at h1
      rw [show M⁻¹ * translationMatrix a * M =
        (g (H • q))⁻¹ * (H * translationMatrix a * H⁻¹ * g (H • q)) by rw [hM]; group]
      simpa [Matrix.mul_neg] using h1
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv,
    show ((translationMatrix a : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, a; 0, 1] from rfl]
    at h3
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h3
  have h4 : a * ((M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
    linear_combination -h3
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left ha)

end VolumeConjecture.Expansion

end

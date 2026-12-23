/-
The twist round the second and third holes as a shift of the circle.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.BraidIdentities
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic

/-!
# Shifting the circle along the chain

Conjugation by the square of the product `U` up the chain carries `x 0` to its image under the
exchanges `(x₂ x₁ x₃ x₂) (x₄ x₃ x₅ x₄)`.

## Main results

* `Surface.Wajnryb.Relations.upWord_sq_conj_zero`
-/

open Braid

namespace Surface.Wajnryb

/-- The square of the product of the six generators of the braid group on seven strands. -/
private theorem braid_sq_six :
    let S : Fin 6 → BraidGroup 7 := fun i => BraidGroup.σ i
    (S 0 * S 1 * S 2 * S 3 * S 4 * S 5) * (S 0 * S 1 * S 2 * S 3 * S 4 * S 5) =
      (S 1 * S 0 * S 2 * S 1) * (S 3 * S 2 * S 4 * S 3) * (S 4 * S 4 * S 5 * S 4) := by
  refine braid_eq_of_reducedAction ?_
  decide +kernel

namespace Relations

variable {G : Type*} [Group G] {g : ℕ} {x : ℕ → G} (R : Relations g x)
include R

/-- The square of the product of the first six members. -/
private theorem sq_six :
    (x 1 * x 2 * x 3 * x 4 * x 5 * x 6) * (x 1 * x 2 * x 3 * x 4 * x 5 * x 6) =
      (x 2 * x 1 * x 3 * x 2) * (x 4 * x 3 * x 5 * x 4) * (x 5 * x 5 * x 6 * x 5) := by
  have hg := R.three_le
  let φ : BraidGroup 7 →* G := BraidGroup.lift (n := 7) (fun i => x (i.val + 1))
    (fun i j h => R.comm (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega))
    (fun i j h => by
      rw [← h]
      exact R.braid (i.val + 1) (by omega) (by omega))
  have hφ : ∀ i : Fin 6, φ (BraidGroup.σ i) = x (i.val + 1) :=
    fun i => BraidGroup.lift_σ (n := 7) _ _ _ i
  have h := congrArg φ braid_sq_six
  simp only [map_mul, hφ] at h
  exact h

omit R in
/-- Splitting off an initial segment of the product up the chain. -/
private theorem prod_range_add (m k : ℕ) : ((List.range' 1 (m + k)).map x).prod =
    ((List.range' 1 m).map x).prod * ((List.range' (1 + m) k).map x).prod := by
  rw [← List.prod_append, ← List.map_append, List.range'_append_1]

/-- A part of the chain beyond the fourth member commutes with the circle. -/
private theorem commute_tail {m : ℕ} (hm : 4 ≤ m) {k : ℕ} (hk : m + k ≤ 2 * g) :
    Commute (x 0) ((List.range' (1 + m) k).map x).prod :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    exact R.comm_zero i (by omega) (by omega) (by omega)

/-- The square of the product carries the circle where `(x₂x₁x₃x₂)(x₄x₃x₅x₄)` does. -/
theorem upWord_sq_conj_zero :
    upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹ =
      x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4) * x 0 *
        (x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4))⁻¹ := by
  have hg := R.three_le
  obtain ⟨k, hk⟩ : ∃ k, 2 * g = 6 + k := ⟨2 * g - 6, by omega⟩
  set T := ((List.range' 7 k).map x).prod with hT
  set A := x 1 * x 2 * x 3 * x 4 * x 5 with hA
  have hU : upWord g x = A * x 6 * T := by
    rw [upWord, hk, prod_range_add 6 k]
    simp [List.range', hA, hT, mul_assoc]
  have hc : Commute (x 0) T := R.commute_tail (m := 6) (by omega) (by omega)
  have h6 : Commute (x 0) (x 6) := R.comm_zero 6 (by omega) (by omega) (by omega)
  have hAT : Commute A T := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    have h : ∀ j, 1 ≤ j → j ≤ 5 → Commute (x j) (x i) := fun j hj hj' =>
      R.comm j i hj (by omega) (by omega)
    exact ((((h 1 le_rfl (by omega)).mul_left (h 2 (by omega) (by omega))).mul_left
      (h 3 (by omega) (by omega))).mul_left (h 4 (by omega) (by omega))).mul_left
      (h 5 (by omega) le_rfl)
  have hd : Commute (x 0) (x 5 * x 5 * x 6 * x 5) := by
    have h5 : Commute (x 0) (x 5) := R.comm_zero 5 (by omega) (by omega) (by omega)
    exact ((h5.mul_right h5).mul_right h6).mul_right h5
  have fixed : ∀ {a : G}, Commute (x 0) a → a * x 0 * a⁻¹ = x 0 := fun {a} h => by
    rw [← h.eq, mul_inv_cancel_right]
  calc upWord g x * upWord g x * x 0 * (upWord g x * upWord g x)⁻¹
      = A * x 6 * (T * A) * (x 6 * T * x 0 * (x 6 * T)⁻¹) * (A * x 6 * (T * A))⁻¹ := by
        rw [hU]; group
    _ = A * x 6 * A * (T * x 0 * T⁻¹) * (A * x 6 * A)⁻¹ := by
        rw [← hAT.eq, fixed (h6.mul_right hc)]; group
    _ = A * x 6 * A * (x 6 * x 0 * (x 6)⁻¹) * (A * x 6 * A)⁻¹ := by rw [fixed hc, fixed h6]
    _ = A * x 6 * (A * x 6) * x 0 * (A * x 6 * (A * x 6))⁻¹ := by group
    _ = x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4) *
          (x 5 * x 5 * x 6 * x 5 * x 0 * (x 5 * x 5 * x 6 * x 5)⁻¹) *
          (x 2 * x 1 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4))⁻¹ := by
        rw [hA, R.sq_six]; group
    _ = _ := by rw [fixed hd]

end Relations

end Surface.Wajnryb

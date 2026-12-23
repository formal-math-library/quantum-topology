import Canon.Published2.Alternation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Tests for the alternation operator

Alternation is the only linear projector onto the alternating functions that multiplies by the sign
when the variables of a function are permuted. It commutes with the coboundary of cochains, vanishes
at the tuples with a repeated entry and does not raise the supremum norm. On multilinear maps it is
Mathlib's alternatization divided by `(k + 1)!`.
-/

namespace Published2.AlternationTests

open Alternation Equiv.Perm

variable {X V : Type*} {k : ℕ}

section Module

variable [AddCommGroup V] [Module ℝ V]

theorem alternation_apply (f : (Fin (k + 1) → X) → V) (x : Fin (k + 1) → X) :
    alternation f x = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (k + 1)), sign σ • f (x ∘ σ) :=
  rfl

/-- The alternation of a function of two variables is half the difference of its two values. -/
theorem alternation_two (f : (Fin 2 → X) → V) (x y : X) :
    alternation f ![x, y] = (2 : ℝ)⁻¹ • (f ![x, y] - f ![y, x]) := by
  have h : (![x, y] ∘ Equiv.swap 0 1 : Fin 2 → X) = ![y, x] := by
    ext i
    fin_cases i <;> simp
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [alternation_apply, hu, Finset.sum_pair (by decide), h]
  simp [sub_eq_add_neg]

/-- The function `x₀ - x₁` is its own alternation, and `x₀ + x₁` has the alternation `0`. -/
theorem alternation_sub_add :
    alternation (fun x : Fin 2 → ℝ => x 0 - x 1) = (fun x => x 0 - x 1) ∧
      alternation (fun x : Fin 2 → ℝ => x 0 + x 1) = 0 := by
  constructor <;> ext x <;>
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩ <;>
    rw [alternation_two] <;> simp <;> ring

/-- A permutation of the variables multiplies an alternation by its sign. -/
theorem alternation_apply_comp (f : (Fin (k + 1) → X) → V) (x : Fin (k + 1) → X)
    (σ : Equiv.Perm (Fin (k + 1))) :
    alternation f (x ∘ σ) = sign σ • alternation f x := by
  rw [alternation_apply, alternation_apply, smul_comm (sign σ)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  rw [Equiv.coe_mulLeft, sign_mul, smul_smul, ← mul_assoc, Int.units_mul_self, one_mul]
  rfl

/-- The alternating functions are those that alternation does not change. -/
theorem alternation_eq_self_iff (f : (Fin (k + 1) → X) → V) :
    alternation f = f ↔
      ∀ (x : Fin (k + 1) → X) (σ : Equiv.Perm (Fin (k + 1))), f (x ∘ σ) = sign σ • f x := by
  refine ⟨fun h x σ => by rw [← h, alternation_apply_comp], fun h => ?_⟩
  ext x
  have h1 : ∀ σ : Equiv.Perm (Fin (k + 1)), sign σ • f (x ∘ σ) = f x := fun σ => by
    rw [h, smul_smul, Int.units_mul_self, one_smul]
  simp only [alternation_apply, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero), one_smul]

/-- Alternation is a projector. -/
theorem alternation_alternation (f : (Fin (k + 1) → X) → V) :
    alternation (alternation f) = alternation f :=
  (alternation_eq_self_iff _).2 fun x σ => alternation_apply_comp f x σ

/-- Permuting the variables of a function first multiplies its alternation by the sign. -/
theorem alternation_comp (f : (Fin (k + 1) → X) → V) (σ : Equiv.Perm (Fin (k + 1))) :
    alternation (fun x => f (x ∘ σ)) = sign σ • alternation f := by
  ext x
  rw [Pi.smul_apply, alternation_apply, alternation_apply, smul_comm (sign σ)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  rw [Equiv.coe_mulRight, sign_mul, smul_smul, mul_comm (sign τ), ← mul_assoc, Int.units_mul_self,
    one_mul]
  rfl

/-- Alternation is the only linear operator that fixes the alternating functions and multiplies by
the sign when the variables of a function are permuted. -/
theorem eq_alternation (A : ((Fin (k + 1) → X) → V) →ₗ[ℝ] (Fin (k + 1) → X) → V)
    (h₁ : ∀ f, (∀ (x : Fin (k + 1) → X) (σ : Equiv.Perm (Fin (k + 1))),
      f (x ∘ σ) = sign σ • f x) → A f = f)
    (h₂ : ∀ (f : (Fin (k + 1) → X) → V) (σ : Equiv.Perm (Fin (k + 1))),
      A (fun x => f (x ∘ σ)) = sign σ • A f) :
    A = alternation := by
  ext1 f
  rw [← h₁ (alternation f) (alternation_apply_comp f)]
  have h : alternation f = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (k + 1)), sign σ • fun x => f (x ∘ σ) := by
    ext x
    simp [alternation_apply, Finset.sum_apply]
  have h3 : ∀ σ : Equiv.Perm (Fin (k + 1)), A (sign σ • fun x => f (x ∘ σ)) = A f := fun σ => by
    rw [Units.smul_def, map_zsmul, h₂, Units.smul_def, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  rw [h, map_smul, map_sum]
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero), one_smul]

/-- The alternation vanishes at a tuple with a repeated entry. -/
theorem alternation_apply_eq_zero (f : (Fin (k + 1) → X) → V) {x : Fin (k + 1) → X}
    (hx : ¬ Function.Injective x) : alternation f x = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
    simpa [Function.Injective] using hx
  have h := alternation_apply_comp f x (Equiv.swap i j)
  rw [sign_swap hne, show x ∘ Equiv.swap i j = x from ?_] at h
  · have h2 : (2 : ℝ) • alternation f x = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h]
      simp
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · ext l
    rcases eq_or_ne l i with rfl | hi
    · simp [hij]
    rcases eq_or_ne l j with rfl | hj
    · simp [hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- On multilinear maps alternation is Mathlib's alternatization divided by `(k + 1)!`. -/
theorem factorial_smul_alternation {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : MultilinearMap ℝ (fun _ : Fin (k + 1) => W) V) :
    ((k + 1).factorial : ℝ) • alternation (f : (Fin (k + 1) → W) → V) =
      MultilinearMap.alternatization f := by
  ext x
  rw [Pi.smul_apply, alternation_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero), one_smul,
    MultilinearMap.alternatization_apply]
  rfl

end Module

section Coboundary

variable [AddCommGroup V]

/-- The coboundary of a function of `k + 1` variables: the alternating sum over the places at which
a variable is left out. -/
def coboundary (f : (Fin (k + 1) → X) → V) (x : Fin (k + 2) → X) : V :=
  ∑ i : Fin (k + 2), (-1 : ℤˣ) ^ (i : ℕ) • f (x ∘ i.succAbove)

theorem sum_succAbove (f : (Fin (k + 1) → X) → V) (x : Fin (k + 2) → X) (i : Fin (k + 2)) :
    ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • (-1 : ℤˣ) ^ (i : ℕ) • f ((x ∘ σ) ∘ i.succAbove) =
      ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • f ((x ∘ σ) ∘ Fin.succ) := by
  refine Fintype.sum_equiv (Equiv.mulRight i.cycleRange.symm) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, sign_mul, sign_symm, Fin.sign_cycleRange, smul_smul]
  congr 2
  ext j
  simp [Fin.cycleRange_symm_succ]

theorem sum_sum_succAbove (f : (Fin (k + 1) → X) → V) (x : Fin (k + 2) → X) :
    ∑ i : Fin (k + 2), (-1 : ℤˣ) ^ (i : ℕ) •
        ∑ τ : Equiv.Perm (Fin (k + 1)), sign τ • f ((x ∘ i.succAbove) ∘ τ) =
      ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • f ((x ∘ σ) ∘ Fin.succ) := by
  have hb : Function.Bijective fun p : Fin (k + 2) × Equiv.Perm (Fin (k + 1)) =>
      p.1.cycleRange.symm * decomposeFin.symm (0, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q h => ?_, ?_⟩
    · have h0 := congr($h 0)
      simp only [mul_apply, decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero] at h0
      obtain ⟨i, σ⟩ := p
      obtain ⟨j, τ⟩ := q
      obtain rfl : i = j := h0
      simpa using h
    · exact (Fintype.card_congr decomposeFin).symm
  simp only [Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _ hb _ _ fun p => ?_
  rw [sign_mul, sign_symm, Fin.sign_cycleRange, decomposeFin.symm_sign, if_pos rfl, one_mul,
    smul_smul]
  congr 2
  ext j
  simp [decomposeFin_symm_apply_succ, Fin.cycleRange_symm_succ]

/-- Alternation is a map of cochain complexes: it commutes with the coboundary. -/
theorem alternation_coboundary [Module ℝ V] (f : (Fin (k + 1) → X) → V) :
    alternation (coboundary f) = coboundary (alternation f) := by
  ext x
  have h1 : ∀ c : ℝ, ∀ (i : Fin (k + 2)) (v : V), (-1 : ℤˣ) ^ (i : ℕ) • c • v =
      c • (-1 : ℤˣ) ^ (i : ℕ) • v := fun c i v => smul_comm _ _ _
  have h2 : ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • coboundary f (x ∘ σ) =
      ((k + 2 : ℕ) : ℝ) • ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • f ((x ∘ σ) ∘ Fin.succ) := by
    simp only [coboundary, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [sum_succAbove, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
  have h3 : coboundary (alternation f) x = ((k + 1).factorial : ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin (k + 2)), sign σ • f ((x ∘ σ) ∘ Fin.succ) := by
    simp only [alternation_apply, coboundary, h1, ← Finset.smul_sum]
    rw [sum_sum_succAbove]
  rw [alternation_apply, h2, h3, smul_smul, Nat.factorial_succ (k + 1), Nat.cast_mul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (k + 1).succ_ne_zero), one_mul]

end Coboundary

/-- Alternation does not raise the supremum norm, so it keeps bounded cochains bounded. -/
theorem norm_alternation_le [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (Fin (k + 1) → X) → V)
    {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (x : Fin (k + 1) → X) : ‖alternation f x‖ ≤ C := by
  have h : ‖∑ σ : Equiv.Perm (Fin (k + 1)), sign σ • f (x ∘ σ)‖ ≤ (k + 1).factorial * C := by
    refine (norm_sum_le_of_le (n := fun _ => C) _ fun σ _ => ?_).trans ?_
    · rcases Int.units_eq_one_or (sign σ) with hs | hs <;> simpa [hs] using hf (x ∘ σ)
    · simp [Fintype.card_perm]
  have hk : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.2 (k + 1).factorial_pos
  rw [alternation_apply, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk]
  exact h

end Published2.AlternationTests

import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Infinite order from a matrix valued functional

An action of the free group on two generators on an algebra moves some element under every power
of a word `w` as soon as a matrix valued linear map turns each generator into left and right
multiplications, the left ones being the two twist matrices up to scalars and a change of basis,
sees more than scalars, and the monodromy of `w` has no scalar power: the twist matrices have no
common fixed line in the adjoint action.

## Main results

* `Canon.TwistMonodromy.exists_apply_ne_of_functional`: the criterion.
-/

noncomputable section

open Matrix

namespace Canon.TwistMonodromy

variable {K : Type*} [Field K]

/-- Two matrices commuting with a non-scalar one commute. -/
theorem commute_of_commute {N S T : Matrix (Fin 2) (Fin 2) K} (hN : ∀ c : K, N ≠ c • 1)
    (hS : Commute S N) (hT : Commute T N) : Commute S T := by
  have hpoly : ∀ M, Commute M N → ∃ a b : K, M = a • 1 + b • N := fun M hM => by
    have e : ∀ i j, (M * N) i j = (N * M) i j := fun i j => by rw [hM.eq]
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    simp [mul_apply, Fin.sum_univ_two] at e00 e01 e10
    by_cases h01 : N 0 1 = 0
    · by_cases h10 : N 1 0 = 0
      · have hd : N 0 0 - N 1 1 ≠ 0 := fun h => hN (N 0 0) <| by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01, h10, sub_eq_zero.1 h]
        have hM01 : M 0 1 = 0 := (mul_eq_zero.1 (show M 0 1 * (N 0 0 - N 1 1) = 0 by
          linear_combination (-1 : K) * e01 + (M 0 0 - M 1 1) * h01)).resolve_right hd
        have hM10 : M 1 0 = 0 := (mul_eq_zero.1 (show M 1 0 * (N 0 0 - N 1 1) = 0 by
          linear_combination e10 + (M 0 0 - M 1 1) * h10)).resolve_right hd
        refine ⟨(M 1 1 * N 0 0 - M 0 0 * N 1 1) / (N 0 0 - N 1 1),
          (M 0 0 - M 1 1) / (N 0 0 - N 1 1), ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, hM01, hM10] <;>
          (rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring)
      · refine ⟨M 0 0 - M 1 0 / N 1 0 * N 0 0, M 1 0 / N 1 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01]
        · exact (mul_eq_zero.1 (show M 0 1 * N 1 0 = 0 by
            linear_combination e00 + M 1 0 * h01)).resolve_right h10
        · field_simp
        · field_simp
          linear_combination e10
    · refine ⟨M 0 0 - M 0 1 / N 0 1 * N 0 0, M 0 1 / N 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      · linear_combination -e00
      · linear_combination -e01
  obtain ⟨a, b, rfl⟩ := hpoly S hS
  obtain ⟨c, d, rfl⟩ := hpoly T hT
  simp only [Commute, SemiconjBy, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_add, smul_smul]
  module

/-- A matrix commuting with its conjugates by both twist matrices is scalar, unless `p ^ 4 = 1`
or `p ^ 3 = 1`. -/
theorem exists_eq_smul_one [CharZero K] {p : Kˣ} (h4 : (p : K) ^ 4 ≠ 1) (h3 : (p : K) ^ 3 ≠ 1)
    {S : Matrix (Fin 2) (Fin 2) K}
    (hS : ∀ b, Commute S ((monodromy p (.of b) : Matrix (Fin 2) (Fin 2) K) * S *
      ((monodromy p (.of b))⁻¹ : GL (Fin 2) K))) :
    ∃ c : K, S = c • 1 := by
  set q : K := (p : K) ^ 2 with hq
  set t : K := (p : K) * (1 - p) ^ 2 with ht
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 fun h => h4 (by linear_combination (q + 1) * h)
  have hq' : q + 1 ≠ 0 := fun h => h4 (by linear_combination (q - 1) * h)
  have hq0 : q ≠ 0 := pow_ne_zero _ p.ne_zero
  have hp1 : (1 : K) - p ≠ 0 := fun h => h3 (by
    linear_combination -((p : K) ^ 2 + p + 1) * h)
  have ht0 : t ≠ 0 := mul_ne_zero p.ne_zero (pow_ne_zero _ hp1)
  have hinv : (↑p⁻¹ : K) = (p : K)⁻¹ := Units.val_inv_eq_inv_val p
  set u := S 0 0 - S 1 1 with hu
  set b := S 0 1 with hb
  set c := S 1 0 with hc
  have e := fun (β : Bool) (i j : Fin 2) => congrFun (congrFun (hS β).eq i) j
  have x00 := e false 0 0
  have x01 := e false 0 1
  have x10 := e false 1 0
  have y00 := e true 0 0
  have y01 := e true 0 1
  have y10 := e true 1 0
  simp only [monodromy_of_false, monodromy_of_true, horizontal, vertical, Units.inv_mk, hinv,
    mul_apply, Fin.sum_univ_two] at x00 x01 x10 y00 y01 y10
  simp at x00 x01 x10 y00 y01 y10
  field_simp [p.ne_zero] at x00 x01 x10 y00 y01 y10
  have X1 : c * (-(q * u) - c + (q ^ 2 - 1) * b) = 0 := by
    linear_combination -x00
  have X2 : c * (u * (q - 1) + 2 * c) = 0 := by
    linear_combination x10
  have X3 : (q * u + 2 * c) * b - u * (-(q * u) - c + q ^ 2 * b) = 0 := by
    linear_combination -x01
  have Y1 : b * (t * q * u + (q ^ 2 - 1) * c - t ^ 2 * b) = 0 := by
    linear_combination y00
  have Y2 : b * (u * (q - 1) - 2 * t * b) = 0 := by
    linear_combination -y01
  suffices u = 0 ∧ b = 0 ∧ c = 0 by
    obtain ⟨h1, h2, h3'⟩ := this
    refine ⟨S 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hb, ← hc, h2, h3', sub_eq_zero.1 h1]
  by_cases hc0 : c = 0
  · by_cases hb0 : b = 0
    · refine ⟨?_, hb0, hc0⟩
      rw [hc0, hb0] at X3
      have : q * u ^ 2 = 0 := by linear_combination X3
      simpa [hq0] using this
    · have h1 := (mul_eq_zero.1 Y1).resolve_left hb0
      have h2 := (mul_eq_zero.1 Y2).resolve_left hb0
      rw [hc0] at h1
      have h1' : q * u - t * b = 0 := (mul_eq_zero.1 (show t * (q * u - t * b) = 0 by
        linear_combination h1)).resolve_left ht0
      have : u * (q + 1) = 0 := by linear_combination 2 * h1' - h2
      have hu0 := (mul_eq_zero.1 this).resolve_right hq'
      rw [hu0] at h1'
      exact absurd h1' (by simp [ht0, hb0])
  · have h1 := (mul_eq_zero.1 X1).resolve_left hc0
    have h2 := (mul_eq_zero.1 X2).resolve_left hc0
    by_cases hb0 : b = 0
    · rw [hb0] at h1
      have : u * (q + 1) = 0 := by linear_combination -2 * h1 - h2
      have hu0 := (mul_eq_zero.1 this).resolve_right hq'
      rw [hu0] at h1
      exact absurd (by linear_combination -h1 : c = 0) hc0
    · have h3' := (mul_eq_zero.1 Y2).resolve_left hb0
      have hct : c + t * b = 0 := by
        linear_combination (norm := (field_simp; ring)) (h2 - h3') / 2
      have key : b * (q + 1) * ((q - 1) ^ 2 - t) = 0 := by
        linear_combination (q - 1) * h1 + q * h2 - (q + 1) * hct
      rcases mul_eq_zero.1 key with h | h
      · exact absurd h (mul_ne_zero hb0 hq')
      · exfalso
        have : (1 - (p : K)) ^ 2 * ((p : K) ^ 2 + p + 1) = 0 := by
          rw [ht, hq] at h; linear_combination h
        have h' := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hp1)
        exact h3 (by linear_combination ((p : K) - 1) * h')

/-- **Moved elements from a functional.** If a matrix valued linear map on an algebra turns the
action of each generator into two multiplications, the left one a twist matrix up to a scalar
and a change of basis, and is not a multiple of its value at one, then every power of a
word whose monodromy has no scalar power changes the value of the map somewhere. -/
theorem exists_apply_ne_of_functional [CharZero K] {B : Type*} [Ring B] [Algebra K B] {p : Kˣ}
    (h4 : (p : K) ^ 4 ≠ 1) (h3 : (p : K) ^ 3 ≠ 1) (α : FreeGroup Bool →* (B ≃ₐ[K] B))
    (Φ : B →ₗ[K] Matrix (Fin 2) (Fin 2) K) (hone : IsUnit (Φ 1))
    (hx : ∃ x, ∀ c : K, Φ x ≠ c • Φ 1) (D : GL (Fin 2) K) (u : Bool → Kˣ)
    (Q : Bool → Matrix (Fin 2) (Fin 2) K)
    (hα : ∀ b x, Φ (α (.of b) x) =
      ((u b : K) • ((D : Matrix (Fin 2) (Fin 2) K) * monodromy p (.of b) *
        (↑D⁻¹ : Matrix (Fin 2) (Fin 2) K))) * Φ x * Q b)
    {w : FreeGroup Bool}
    (hw : ∀ k : ℕ, k ≠ 0 → ∀ c : K,
      ((monodromy p w : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ^ k ≠ c • 1)
    {k : ℕ} (hk : k ≠ 0) : ∃ x, Φ (α (w ^ k) x) ≠ Φ x := by
  by_contra! hfix
  obtain ⟨G, hG⟩ := hone
  let ψ : B → Matrix (Fin 2) (Fin 2) K := fun x =>
    (↑D⁻¹ : Matrix (Fin 2) (Fin 2) K) * (Φ x * (↑G⁻¹ : Matrix (Fin 2) (Fin 2) K)) * D
  have hgen : ∀ b x, ψ (α (.of b) x) =
      (monodromy p (.of b) : Matrix (Fin 2) (Fin 2) K) * ψ x *
      ((monodromy p (.of b))⁻¹ : GL (Fin 2) K) := fun b x => by
    set m := monodromy p (.of b)
    have h1 := hα b 1
    rw [map_one, ← hG] at h1
    have hQ : Q b = (↑G⁻¹ : Matrix (Fin 2) (Fin 2) K) * (((u b)⁻¹ : Kˣ) : K) •
        ((D : Matrix (Fin 2) (Fin 2) K) * (↑m⁻¹ : Matrix (Fin 2) (Fin 2) K) *
        (↑D⁻¹ : Matrix (Fin 2) (Fin 2) K)) * G := by
      conv_rhs => rw [h1]
      simp only [m, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv,
        one_smul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    show (↑D⁻¹ : Matrix (Fin 2) (Fin 2) K) *
      (Φ (α (.of b) x) * (↑G⁻¹ : Matrix (Fin 2) (Fin 2) K)) * D = _
    rw [hα, hQ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Units.inv_mul, Units.mul_inv, one_smul,
      mul_assoc, Units.inv_mul_cancel_left, ψ, m, mul_one]
  have hall : ∀ g x, ψ (α g x) = (monodromy p g : Matrix (Fin 2) (Fin 2) K) * ψ x *
      ((monodromy p g)⁻¹ : GL (Fin 2) K) := fun g => by
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of b => exact hgen b
    | inv_of b h =>
      intro x
      have := h (α (.of b)⁻¹ x)
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
      rw [this, map_inv, map_inv, inv_inv]
      simp [mul_assoc]
    | mul g h hg hh =>
      intro x
      rw [map_mul, AlgEquiv.mul_apply, hg, hh, map_mul, _root_.mul_inv_rev, Units.val_mul,
        Units.val_mul]
      simp only [mul_assoc]
  set S := ((monodromy p (w ^ k) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) with hSdef
  have hS : ∀ x, Commute S (ψ x) := fun x => by
    have h := hall (w ^ k) x
    have hψ : ψ (α (w ^ k) x) = ψ x := by simp only [ψ, hfix]
    rw [hψ] at h
    show S * ψ x = ψ x * S
    conv_rhs => rw [h]
    simp only [hSdef, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨x, hx⟩ := hx
  have hN : ∀ c : K, ψ x ≠ c • 1 := fun c h => hx c <| by
    have h' := congrArg (fun M => (D : Matrix (Fin 2) (Fin 2) K) * M *
      (↑D⁻¹ : Matrix (Fin 2) (Fin 2) K) * G) h
    simp only [ψ, mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at h'
    rwa [← hG]
  obtain ⟨c, hc⟩ := exists_eq_smul_one h4 h3 fun b => by
    set m := monodromy p (.of b)
    have h1 : Commute S
        ((m : Matrix (Fin 2) (Fin 2) K) * ψ x * (↑m⁻¹ : Matrix (Fin 2) (Fin 2) K)) :=
      hgen b x ▸ hS _
    have h2 : Commute ((m : Matrix (Fin 2) (Fin 2) K) * S * (↑m⁻¹ : Matrix (Fin 2) (Fin 2) K))
        ((m : Matrix (Fin 2) (Fin 2) K) * ψ x * (↑m⁻¹ : Matrix (Fin 2) (Fin 2) K)) := by
      simp only [Commute, SemiconjBy, mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc S, (hS x).eq, mul_assoc]
    refine commute_of_commute (fun c h => hN c ?_) h1 h2
    have h' := congrArg
      (fun M => (↑m⁻¹ : Matrix (Fin 2) (Fin 2) K) * M * (m : Matrix (Fin 2) (Fin 2) K)) h
    simpa [mul_assoc] using h'
  exact hw k hk c (by rw [← hc, hSdef, map_pow, Units.val_pow_eq_pow_val])

end Canon.TwistMonodromy

end

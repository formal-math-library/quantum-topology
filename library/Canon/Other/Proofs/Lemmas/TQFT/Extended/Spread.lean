import Canon.Other.Proofs.TQFT.Extended.OneBordism
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fresh coordinates in `ℓ²` and the linear algebra of interpolation through them

A point of `ℝ × ℓ²` and its image under a diffeomorphism of bordisms are joined through two copies
of `ℓ²` inside `ℓ²`, on the coordinates `3k + 3` and `3k + 4`, with the two times recorded in the
coordinates `1` and `2`. The interpolation is linear in the pair of points once its coefficients
are fixed, so one lemma gives injectivity on points and on tangent vectors.

## Main definitions

* `spreadCoords σ`: the isometry of `ℓ²` along an injective map of indices.
* `interpPosition`: the interpolated position.
-/

open Set Real
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Canon

theorem orthonormal_single_comp {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    Orthonormal ℝ fun i : ℕ => (lp.single 2 (σ i) 1 : BordismAmbient) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne (hσ.ne h), h]

/-- The isometry of `ℓ²` carrying the coordinate `k` to the coordinate `σ k`. -/
def spreadCoords (σ : ℕ → ℕ) (hσ : Function.Injective σ) : BordismAmbient →ₗᵢ[ℝ] BordismAmbient :=
  (orthonormal_single_comp hσ).orthogonalFamily.linearIsometry

theorem inner_single_spreadCoords {σ : ℕ → ℕ} (hσ : Function.Injective σ) (j : ℕ)
    (v : BordismAmbient) :
    HasSum (fun i => v i * (if j = σ i then 1 else 0)) (spreadCoords σ hσ v j) := by
  have h := ((orthonormal_single_comp hσ).orthogonalFamily.hasSum_linearIsometry v).mapL
    (innerSL ℝ (lp.single 2 j 1 : BordismAmbient))
  have he : (fun i => (innerSL ℝ) (lp.single 2 j 1 : BordismAmbient)
      (LinearIsometry.toSpanSingleton ℝ BordismAmbient
        ((orthonormal_single_comp hσ).1 i) (v i))) = fun i => v i * (if j = σ i then 1 else 0) := by
    funext i
    rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right,
      lp.inner_single_left, lp.single_apply]
    rcases eq_or_ne j (σ i) with hji | hji
    · simp [hji]
    · simp [hji]
  rw [← he]
  simpa [spreadCoords, lp.inner_single_left] using h

theorem spreadCoords_apply {σ : ℕ → ℕ} (hσ : Function.Injective σ) (k : ℕ) (v : BordismAmbient) :
    spreadCoords σ hσ v (σ k) = v k := by
  refine (inner_single_spreadCoords hσ (σ k) v).unique ?_
  convert hasSum_single (f := fun i => v i * (if σ k = σ i then 1 else 0)) k
    (fun i hi => by simp [(hσ.ne hi).symm]) using 1
  simp

theorem spreadCoords_apply_of_forall_ne {σ : ℕ → ℕ} (hσ : Function.Injective σ) {j : ℕ}
    (hj : ∀ i, σ i ≠ j) (v : BordismAmbient) : spreadCoords σ hσ v j = 0 := by
  refine (inner_single_spreadCoords hσ j v).unique ?_
  convert hasSum_zero with i
  simp [(hj i).symm]

/-- The first copy of `ℓ²`, on the coordinates `3k + 3`. -/
def freshLeft : BordismAmbient →ₗᵢ[ℝ] BordismAmbient :=
  spreadCoords (fun k => 3 * k + 3) fun _ _ h => by simpa using h

/-- The second copy of `ℓ²`, on the coordinates `3k + 4`. -/
def freshRight : BordismAmbient →ₗᵢ[ℝ] BordismAmbient :=
  spreadCoords (fun k => 3 * k + 4) fun _ _ h => by simpa using h

theorem freshLeft_apply (v : BordismAmbient) (j : ℕ) :
    freshLeft v j = if j % 3 = 0 ∧ 3 ≤ j then v (j / 3 - 1) else 0 := by
  split_ifs with h
  · conv_lhs => rw [show j = 3 * (j / 3 - 1) + 3 by omega]
    exact spreadCoords_apply _ _ v
  · exact spreadCoords_apply_of_forall_ne _ (fun i => by omega) v

theorem freshRight_apply (v : BordismAmbient) (j : ℕ) :
    freshRight v j = if j % 3 = 1 ∧ 4 ≤ j then v (j / 3 - 1) else 0 := by
  split_ifs with h
  · conv_lhs => rw [show j = 3 * (j / 3 - 1) + 4 by omega]
    exact spreadCoords_apply _ _ v
  · exact spreadCoords_apply_of_forall_ne _ (fun i => by omega) v

/-- The marks recording the two times. -/
def timeMark (i : ℕ) : BordismAmbient := lp.single 2 i 1

theorem timeMark_apply (i j : ℕ) : timeMark i j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [timeMark, h]

/-- The position interpolating between `p` and `p'`: with `α` it passes into the fresh copies,
with `κ` it records times there, with `a` it passes from `p` to `p'`. -/
def interpPosition (α κ a : ℝ) (p p' : ℝ × BordismAmbient) : BordismAmbient :=
  (1 - α) • ((1 - a) • p.2 + a • p'.2) + α • ((1 - a) • freshLeft p.2 + a • freshRight p'.2) +
    κ • (((1 - a) * p.1) • timeMark 1 + (a * p'.1) • timeMark 2)

theorem interpPosition_sub (α κ a : ℝ) (p p' q q' : ℝ × BordismAmbient) :
    interpPosition α κ a (p - q) (p' - q') =
      interpPosition α κ a p p' - interpPosition α κ a q q' := by
  simp only [interpPosition, Prod.fst_sub, Prod.snd_sub, map_sub]
  module

theorem interpPosition_apply (α κ a : ℝ) (p p' : ℝ × BordismAmbient) (j : ℕ) :
    interpPosition α κ a p p' j = (1 - α) * ((1 - a) * p.2 j + a * p'.2 j) +
      α * ((1 - a) * freshLeft p.2 j + a * freshRight p'.2 j) +
      κ * ((1 - a) * p.1 * (if j = 1 then 1 else 0) + a * p'.1 * (if j = 2 then 1 else 0)) := by
  simp only [interpPosition, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    timeMark_apply]

theorem interpPosition_zero (a : ℝ) (p p' : ℝ × BordismAmbient) :
    interpPosition 0 0 a p p' = (1 - a) • p.2 + a • p'.2 := by
  simp [interpPosition]

theorem eq_zero_of_spread {α a : ℝ} {w : BordismAmbient}
    (h : (1 - α) • w + α • ((1 - a) • freshLeft w + a • freshRight w) = 0) : w = 0 := by
  have hc : ∀ j, (1 - α) * w j + α * ((1 - a) * freshLeft w j + a * freshRight w j) = 0 :=
    fun j => by
      have := congrArg (fun x : BordismAmbient => x j) h
      simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.coeFn_zero, Pi.zero_apply] using this
  refine lp.ext (funext fun j => ?_)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    show w j = 0
    by_cases hα : α = 1
    · have h1 := hc (3 * j + 3)
      have h2 := hc (3 * j + 4)
      rw [freshLeft_apply, freshRight_apply, if_pos (by omega), if_neg (by omega),
        show (3 * j + 3) / 3 - 1 = j by omega] at h1
      rw [freshLeft_apply, freshRight_apply, if_neg (by omega), if_pos (by omega),
        show (3 * j + 4) / 3 - 1 = j by omega] at h2
      subst hα
      linarith
    · have h0 : freshLeft w j = 0 ∧ freshRight w j = 0 := by
        constructor <;>
          simp only [freshLeft_apply, freshRight_apply] <;> split_ifs with h' <;>
          first | rfl | exact ih _ (by omega)
      have := hc j
      rw [h0.1, h0.2] at this
      simpa [sub_ne_zero.2 (Ne.symm hα)] using this

/-- The interpolation with fixed coefficients determines one of the two points. -/
theorem eq_zero_or_eq_zero_of_interpPosition {α κ a a₂ : ℝ} {w w' : ℝ × BordismAmbient}
    (ht : (1 - a₂) * w.1 + a₂ * w'.1 = 0) (hU : interpPosition α κ a w w' = 0)
    (hcase : (a = 0 ∧ a₂ = 0) ∨ (a = 1 ∧ a₂ = 1) ∨ (α = 1 ∧ κ = 1 ∧ (a₂ ≠ 0 → a = 1)) ∨
      (w'.2 = w.2 ∧ (κ = 0 ∨ α = 1) ∧ (w.2 = 0 → w'.1 = w.1))) :
    w = 0 ∨ w' = 0 := by
  have hmark : ∀ j, interpPosition α κ a w w' j = 0 := fun j => by simp [hU]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, ha⟩ | ⟨hw, hκ, hd⟩
  · have ht0 : w.1 = 0 := by simpa using ht
    refine Or.inl (Prod.ext ht0 (eq_zero_of_spread (α := α) (a := 0) ?_))
    simpa [interpPosition, ht0] using hU
  · have ht0 : w'.1 = 0 := by simpa using ht
    refine Or.inr (Prod.ext ht0 (eq_zero_of_spread (α := α) (a := 1) ?_))
    simpa [interpPosition, ht0] using hU
  · have hl : ∀ k, (1 - a) * w.2 k = 0 := fun k => by
      simpa [interpPosition_apply, freshLeft_apply, freshRight_apply,
        show (3 * k + 3) % 3 = 0 by omega, show (3 * k + 3) / 3 - 1 = k by omega,
        show ¬(3 * k + 3 = 1) by omega, show ¬(3 * k + 3 = 2) by omega] using hmark (3 * k + 3)
    have hr : ∀ k, a * w'.2 k = 0 := fun k => by
      simpa [interpPosition_apply, freshLeft_apply, freshRight_apply,
        show (3 * k + 4) % 3 = 1 by omega, show (3 * k + 4) / 3 - 1 = k by omega,
        show ¬(3 * k + 4 = 1) by omega, show ¬(3 * k + 4 = 2) by omega] using hmark (3 * k + 4)
    by_cases ha1 : a = 1
    · subst ha1
      refine Or.inr (Prod.ext ?_ (lp.ext (funext fun k => by simpa using hr k)))
      simpa [interpPosition_apply, freshLeft_apply, freshRight_apply] using hmark 2
    · have ha0 : a₂ = 0 := by
        by_contra h
        exact ha1 (ha h)
      subst ha0
      refine Or.inl (Prod.ext (by simpa using ht) (lp.ext (funext fun k => ?_)))
      simpa [sub_ne_zero.2 (Ne.symm ha1)] using hl k
  · have hu : w.2 = 0 := by
      rcases hκ with rfl | rfl
      · refine eq_zero_of_spread (α := α) (a := a) ?_
        simpa [interpPosition, hw, ← add_smul] using hU
      · refine lp.ext (funext fun k => ?_)
        have h1 : (1 - a) * w.2 k = 0 := by
          simpa [interpPosition_apply, freshLeft_apply, freshRight_apply,
            show (3 * k + 3) % 3 = 0 by omega, show (3 * k + 3) / 3 - 1 = k by omega,
            show ¬(3 * k + 3 = 1) by omega, show ¬(3 * k + 3 = 2) by omega]
            using hmark (3 * k + 3)
        have h2 : a * w.2 k = 0 := by
          simpa [interpPosition_apply, hw, freshLeft_apply, freshRight_apply,
            show (3 * k + 4) % 3 = 1 by omega, show (3 * k + 4) / 3 - 1 = k by omega,
            show ¬(3 * k + 4 = 1) by omega, show ¬(3 * k + 4 = 2) by omega]
            using hmark (3 * k + 4)
        show w.2 k = 0
        linarith
    refine Or.inl (Prod.ext ?_ hu)
    rw [hd hu] at ht
    simpa [← add_mul] using ht

end Canon

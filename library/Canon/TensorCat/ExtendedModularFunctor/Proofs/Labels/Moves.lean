/-
The bijections of the circles of the twist and braiding moves.
-/
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The circles under the twist and braiding moves

The full turn about a hole of a standard sphere fixes the centre of every hole, so a morphism it
represents fixes every circle; the half twist about two neighbours exchanges their centres and
fixes the others, so a morphism it represents exchanges the two circles.

## Main results

* `BordismPresentation.ModularFunctor.Labels.perm_of_isTurnAt`,
  `BordismPresentation.ModularFunctor.Labels.perm_of_isHalfTwistAt`.
-/

open BordismB BordismB.ParametrizedSurface Surface.Planar
open Metric Set

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

/-- A turn fixes its centre. -/
theorem turn_self (a : ℂ) (t r s : ℝ) : turn a t r s a = a := by
  simp [turn]

/-- A turn fixes the points beyond its annulus. -/
theorem turn_of_le {a z : ℂ} (t : ℝ) {r s : ℝ} (hrs : r < s) (h : s ≤ ‖z - a‖) :
    turn a t r s z = z := by
  have h0 : profile r s ‖z - a‖ = 0 := by
    rw [profile, max_eq_left]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  simp [turn, h0]

/-- A half turn negates the points inside its annulus. -/
theorem turn_pi_of_le {z : ℂ} {r s : ℝ} (hrs : r < s) (h : ‖z‖ ≤ r) :
    turn 0 Real.pi r s z = -z := by
  have h0 : profile r s ‖z‖ = 1 := by
    have h1 : 1 ≤ (s - ‖z‖) / (s - r) := (one_le_div (by linarith)).2 (by linarith)
    rw [profile, min_eq_left h1, max_eq_right zero_le_one]
  simp [turn, h0, Complex.exp_pi_mul_I]

/-- The distance of two different integers is at least one. -/
theorem one_le_norm_intCast_sub {m p : ℤ} (h : m ≠ p) : 1 ≤ ‖(m : ℂ) - p‖ := by
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)

/-- The half twist exchanges the two centres. -/
theorem halfTwist_center (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : halfTwist ε = -ε := by
  rcases hε with rfl | rfl
  · simp only [halfTwist, Function.comp_apply, turn_self]
    rw [turn_of_le (-Real.pi) (a := -1) (by norm_num) (by norm_num), turn_pi_of_le (by norm_num)
      (by norm_num)]
  · simp only [halfTwist, Function.comp_apply]
    rw [turn_of_le (-Real.pi) (a := 1) (by norm_num) (by norm_num), turn_self,
      turn_pi_of_le (by norm_num) (by norm_num)]

/-- The half twist fixes the points far from the two centres. -/
theorem halfTwist_of_le {z : ℂ} (h : 3 ≤ ‖z‖) : halfTwist z = z := by
  have h1 : (3 / 5 : ℝ) ≤ ‖z - 1‖ := by
    have := norm_le_norm_sub_add z 1
    rw [norm_one] at this
    linarith
  have h2 : (3 / 5 : ℝ) ≤ ‖z - (-1)‖ := by
    have := norm_le_norm_sub_add z (-1)
    rw [norm_neg, norm_one] at this
    linarith
  simp only [halfTwist, Function.comp_apply]
  rw [turn_of_le _ (by norm_num) h1, turn_of_le _ (by norm_num) h2,
    turn_of_le _ (by norm_num) (by rw [sub_zero]; linarith)]

variable {S T : ParametrizedSurface} {n : ℕ}

/-- The centres of the discs of a standard sphere. -/
theorem disc_zero (P : StandardSphere S n) (j : Fin n) :
    S.disc (P.order j) 0 = P.model ((2 * (j : ℕ) : ℂ) : OnePoint ℂ) := by
  rw [P.disc_eq j 0 (by simp)]
  simp

/-- A circle goes to the one whose centre is the image of its centre. -/
theorem perm_eq_of_center {f : Morphism S T} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) {i : S.index} {j : T.index} (hc : h (S.disc i 0) = T.disc j 0) :
    f.perm i = j := by
  obtain ⟨⟨-, hd⟩, -⟩ := hf
  by_contra hne
  exact Set.disjoint_left.1 (T.disjoint_disc hne)
    ⟨0, by simp, (hd i 0 (by simp)).symm.trans hc⟩ ⟨0, by simp, rfl⟩

/-- A morphism which a full turn about a hole represents fixes every circle. -/
theorem perm_of_isTurnAt (P : StandardSphere S n) {k : ℕ} {f : Morphism S S}
    {h : S.surface.carrier ≃ₜ S.surface.carrier} (hf : f.IsRepresentedBy h)
    (ht : P.IsTurnAt k h) (i : S.index) : f.perm i = i := by
  obtain ⟨j, rfl⟩ := P.order.surjective i
  refine perm_eq_of_center hf ?_
  rw [disc_zero, ht]
  congr 2
  rcases eq_or_ne (j : ℕ) k with hjk | hjk
  · rw [hjk, turn_self]
  · refine turn_of_le _ (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ ‖((2 * (j : ℕ) : ℤ) : ℂ) - (2 * k : ℤ)‖ :=
      one_le_norm_intCast_sub (by omega)
    push_cast at h1
    linarith

/-- A morphism which the half twist about two neighbouring holes represents exchanges their
circles and keeps the others. -/
theorem perm_of_isHalfTwistAt (P : StandardSphere S n) (Q : StandardSphere T n) {k : ℕ}
    {f : Morphism S T} {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h)
    (ht : P.IsHalfTwistAt Q k h) {i j : Fin n} (hij : (i : ℕ) = Equiv.swap k (k + 1) (j : ℕ)) :
    f.perm (P.order j) = Q.order i := by
  refine perm_eq_of_center hf ?_
  rw [disc_zero, disc_zero, ht]
  congr 2
  rw [Equiv.swap_apply_def] at hij
  split_ifs at hij with h1 h2
  · rw [h1, hij, show (2 * (k : ℕ) - (2 * k + 1) : ℂ) = -1 by ring, halfTwist_center _ (.inr rfl)]
    push_cast
    ring
  · rw [h2, hij, show (2 * ((k + 1 : ℕ) : ℂ) - (2 * k + 1) : ℂ) = 1 by push_cast; ring,
      halfTwist_center _ (.inl rfl)]
    ring
  · rw [hij, halfTwist_of_le]
    · ring
    · rw [show (2 * (j : ℕ) - (2 * k + 1) : ℂ) =
        ((2 * (j : ℕ) - (2 * k + 1) : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast]
      have : (3 : ℤ) ≤ |2 * ((j : ℕ) : ℤ) - (2 * k + 1)| := le_abs.2 (by omega)
      exact_mod_cast this

end BordismPresentation.ModularFunctor.Labels

end

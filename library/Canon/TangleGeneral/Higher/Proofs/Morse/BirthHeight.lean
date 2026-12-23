import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The heights of birth members

On a plane with coordinates and one of them, the axis, the height of a birth member is a profile of
the axis coordinate minus the squares of the coordinates before the axis plus those of the ones
after it.  Its critical points lie on the axis, over those of the profile, where its second
differential has the signs of the coordinates and the second derivative of the profile.

## Main definitions

* `TangleGeneral.Higher.axisSign p`: the signs of the squares.
* `TangleGeneral.Higher.birthHeight p μ`: the height.

## Main results

* `TangleGeneral.Higher.fderiv_birthHeight_inl`: its differential along the plane.
* `TangleGeneral.Higher.fderiv_birthHeight_eq_zero_iff`: the critical points.
-/

open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {n l : ℕ}

/-- The signs of the squares: negative before the axis, none on it, positive after it. -/
def axisSign (p i : Fin (n + 1)) : ℝ :=
  if i < p then -1 else if i = p then 0 else 1

/-- The axis has no square. -/
theorem axisSign_self (p : Fin (n + 1)) : axisSign p p = 0 := by
  simp [axisSign]

/-- The other coordinates have one. -/
theorem axisSign_ne_zero {p i : Fin (n + 1)} (h : i ≠ p) : axisSign p i ≠ 0 := by
  rcases lt_or_gt_of_ne h with hi | hi
  · simp [axisSign, hi]
  · simp [axisSign, h, not_lt.2 hi.le]

/-- The height of a birth member: the profile of the axis with the signed squares of the other
coordinates. -/
def birthHeight (p : Fin (n + 1)) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  μ (q.1 p, q.2) + ∑ i, axisSign p i * q.1 i ^ 2

variable {p : Fin (n + 1)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- It is smooth with the profile. -/
theorem contDiff_birthHeight (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (birthHeight p μ) := by
  have h : ∀ i : Fin (n + 1), ContDiff ℝ ∞
      fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ q.1 i := fun i ↦
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  exact (hμ.comp ((h p).prodMk contDiff_snd)).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul ((h i).pow 2))

/-- On the axis it is the profile. -/
theorem birthHeight_single (X : ℝ) (s : Fin (l + 1) → ℝ) :
    birthHeight p μ (Pi.single p X, s) = μ (X, s) := by
  have h : ∀ i, axisSign p i * (Pi.single p X : Fin (n + 1) → ℝ) i ^ 2 = 0 := fun i ↦ by
    rcases eq_or_ne i p with rfl | h
    · simp [axisSign_self]
    · simp [h]
  simp [birthHeight, h]

/-- **Its differential along the plane.** -/
theorem fderiv_birthHeight_inl (hμ : ContDiff ℝ ∞ μ) (τ v : Fin (n + 1) → ℝ)
    (s : Fin (l + 1) → ℝ) :
    fderiv ℝ (birthHeight p μ) (τ, s) (v, 0) =
      v p * deriv (fun X ↦ μ (X, s)) (τ p) + ∑ i, 2 * axisSign p i * τ i * v i := by
  have hh : HasFDerivAt (birthHeight p μ) (fderiv ℝ (birthHeight p μ) (τ, s)) (τ, s) :=
    ((contDiff_birthHeight hμ).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((τ + t • v, s) : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (v, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add τ).prodMk
      (hasDerivAt_const (0 : ℝ) s)
  have h₁ : HasDerivAt (fun t : ℝ ↦ birthHeight p μ (τ + t • v, s))
      (fderiv ℝ (birthHeight p μ) (τ, s) (v, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := birthHeight p μ) 0 (by simpa using hh) hline
  have hc : ∀ i, HasDerivAt (fun t : ℝ ↦ τ i + t * v i) (v i) 0 := fun i ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (τ i)
  have hp : HasDerivAt (fun t : ℝ ↦ μ (τ p + t * v p, s))
      (deriv (fun X ↦ μ (X, s)) (τ p) * v p) 0 := by
    have hd : HasDerivAt (fun X ↦ μ (X, s)) (deriv (fun X ↦ μ (X, s)) (τ p)) (τ p) :=
      ((hμ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
    exact HasDerivAt.comp (h₂ := fun X ↦ μ (X, s)) (0 : ℝ) (by simpa using hd) (hc p)
  have h₂ : HasDerivAt (fun t : ℝ ↦ birthHeight p μ (τ + t • v, s))
      (deriv (fun X ↦ μ (X, s)) (τ p) * v p + ∑ i, 2 * axisSign p i * τ i * v i) 0 := by
    simp only [birthHeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine hp.add (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hi := ((hc i).pow 2).const_mul (axisSign p i)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hi
  rw [h₁.unique h₂, mul_comm]

/-- **The critical points**: on the axis, over those of the profile. -/
theorem fderiv_birthHeight_eq_zero_iff (hμ : ContDiff ℝ ∞ μ) (τ : Fin (n + 1) → ℝ)
    (s : Fin (l + 1) → ℝ) :
    (∀ v, fderiv ℝ (birthHeight p μ) (τ, s) (v, 0) = 0) ↔
      τ = Pi.single p (τ p) ∧ deriv (fun X ↦ μ (X, s)) (τ p) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hτ, hd⟩ v ↦ ?_⟩
  · have hax : τ = Pi.single p (τ p) := funext fun i ↦ by
      rcases eq_or_ne i p with rfl | hi
      · simp
      have e := h (Pi.single i 1)
      rw [fderiv_birthHeight_inl hμ, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp),
        Pi.single_eq_of_ne hi.symm, Pi.single_eq_same] at e
      rw [Pi.single_eq_of_ne hi]
      simpa [axisSign_ne_zero hi] using e
    refine ⟨hax, ?_⟩
    have e := h (Pi.single p 1)
    rw [fderiv_birthHeight_inl hμ, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero,
      Pi.single_eq_same, one_mul] at e
    · exact e
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · simp [hi]
  · rw [fderiv_birthHeight_inl hμ, hd, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i p with rfl | hi
    · simp [axisSign_self]
    · simp [show τ i = 0 by rw [hτ]; exact Pi.single_eq_of_ne hi _]

end TangleGeneral.Higher

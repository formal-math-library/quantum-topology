/-
Tests for the relators of the skein algebra of the torus.
-/
import Canon.EllipticHall.Basic.Sanity
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Published3.Skein.SwitchSmooth

/-!
# Tests of the global switch and smooth relators

* The relator changes its sign with the order of the two vectors, and for vectors on one line it is
  the commutator.
* The relator of the unit vectors.
* The relators vanish on the shifts of the quantum torus and on the generators of the elliptic Hall
  algebra.
* The orientation matters, and the relators do not vanish on a family of commuting elements.
-/

namespace Published3

open EllipticHall

section Ring

variable {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A] {s : Kˣ} {w : ℤ × ℤ → A}
  {x y : ℤ × ℤ}

/-- Property. The relators vanish on a family of elements if and only if the commutators of the
family are the multiples of the sums. -/
theorem lift_switchSmoothRelator_eq_zero :
    FreeAlgebra.lift K w (switchSmoothRelator s x y) = 0 ↔
      w x * w y - w y * w x =
        (((s ^ det x y : Kˣ) : K) - ((s ^ (-det x y) : Kˣ) : K)) • w (x + y) := by
  simp only [switchSmoothRelator, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, sub_eq_zero]

/-- Property. The relator changes its sign with the order of the two vectors. -/
theorem switchSmoothRelator_swap : switchSmoothRelator s y x = -switchSmoothRelator s x y := by
  have hd : det y x = -det x y := by simp only [det]; ring
  rw [switchSmoothRelator, switchSmoothRelator, hd, neg_neg, add_comm y x, neg_sub', neg_sub,
    ← neg_smul, neg_sub]

/-- Property. For vectors on one line the relator is the commutator. -/
theorem switchSmoothRelator_of_det_eq_zero (h : det x y = 0) :
    switchSmoothRelator s x y =
      FreeAlgebra.ι K x * FreeAlgebra.ι K y - FreeAlgebra.ι K y * FreeAlgebra.ι K x := by
  rw [switchSmoothRelator, h, neg_zero, sub_self, zero_smul, sub_zero]

/-- Value. For the unit vectors the factor is `s - s⁻¹`. -/
theorem switchSmoothRelator_unit :
    switchSmoothRelator s (1, 0) (0, 1) =
      FreeAlgebra.ι K (1, 0) * FreeAlgebra.ι K (0, 1) -
        FreeAlgebra.ι K (0, 1) * FreeAlgebra.ι K (1, 0) -
          ((s : K) - ((s⁻¹ : Kˣ) : K)) • FreeAlgebra.ι K (1, 1) := by
  simp [switchSmoothRelator, det]

end Ring

section Field

variable {K : Type*} [Field K] (s : Kˣ)

/-- Value. The relators vanish on the shifts `X^x` of the quantum torus, with
`X^x X^y = s^(det (x, y)) X^(x+y)`. -/
theorem lift_torusShift (x y : ℤ × ℤ) :
    FreeAlgebra.lift K (torusShift s) (switchSmoothRelator s x y) = 0 := by
  have h := torusShift_commutator s y x
  have hd : det y x = -det x y := by simp only [det]; ring
  rwa [hd, neg_neg, add_comm y x, ← lift_switchSmoothRelator_eq_zero] at h

/-- Value. The relators vanish on the generators of the elliptic Hall algebra on the diagonal,
multiplied by `s^(-d) - s^d` for a vector of degree `d`. -/
theorem lift_diagonalAlgebra (hs : ∀ n : ℕ, 0 < n → (s : K) ^ n ≠ 1)
    (w : ℤ × ℤ → DiagonalAlgebra s) (h0 : w 0 = 0)
    (hw : ∀ x : Index, w x =
      ((s : K)⁻¹ ^ deg (x : ℤ × ℤ) - (s : K) ^ deg (x : ℤ × ℤ)) • DiagonalAlgebra.u s x)
    (x y : ℤ × ℤ) : FreeAlgebra.lift K w (switchSmoothRelator s x y) = 0 := by
  rw [lift_switchSmoothRelator_eq_zero, EllipticHall.Tests.diagonal_bracket s hs w h0 hw x y]
  simp

/-- Non-example. The orientation matters: the relators for `s` do not vanish on the shifts for
`s⁻¹`, unless `s² = 1`. -/
theorem lift_torusShift_inv_ne_zero (hs : s ^ 2 ≠ 1) (h2 : (2 : K) ≠ 0) :
    FreeAlgebra.lift K (torusShift s⁻¹) (switchSmoothRelator s (1, 0) (0, 1)) ≠ 0 := by
  intro h
  rw [lift_switchSmoothRelator_eq_zero,
    lift_switchSmoothRelator_eq_zero.1 (lift_torusShift s⁻¹ (1, 0) (0, 1)), ← sub_eq_zero,
    ← sub_smul, smul_eq_zero] at h
  have h3 := h.resolve_right (torusShift_ne_zero s⁻¹ (1, 1))
  simp only [det, mul_one, mul_zero, sub_zero, zpow_one, zpow_neg, inv_inv] at h3
  have h4 : (2 : K) * (((s⁻¹ : Kˣ) : K) - s) = 0 := by linear_combination h3
  have h5 := Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h2))
  exact hs ((sq s).trans (mul_eq_one_iff_eq_inv.2 h5.symm))

/-- Non-example. The relators do not vanish on commuting elements: not on the constant family
`1`. -/
theorem lift_one_ne_zero (hs : s ^ 2 ≠ 1) :
    FreeAlgebra.lift K (fun _ => (1 : K)) (switchSmoothRelator s (1, 0) (0, 1)) ≠ 0 := by
  intro h
  rw [lift_switchSmoothRelator_eq_zero] at h
  have h1 : (s : K) - ((s⁻¹ : Kˣ) : K) = 0 := by simpa [det] using h.symm
  exact hs ((sq s).trans (mul_eq_one_iff_eq_inv.2 (Units.ext (sub_eq_zero.1 h1))))

end Field

end Published3

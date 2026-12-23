import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductFormula
import Canon.Other.Proofs.Lemmas.Skein.Torus.VacuumRepresentation

/-!
# Independence of the threaded curves on the torus

A linear form on the skein algebra of the torus that is `1` on the empty link, multiplies by the
value of a circle when a longitude is stacked on top or a meridian underneath, and has the value
of a once twisted circle on the diagonal takes on every threaded curve the value of the vacuum
representation. Where such a form exists over a domain with a parameter that is no root of unity
the threaded curves, one for each pair up to sign, are independent together with the empty link.
-/

noncomputable section

namespace Canon.Skein.Torus

open Vacuum

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The conditions on a linear form on the skein algebra of the torus under which it is the form
of the standard torus in space: longitudes on top and meridians underneath bound discs. -/
structure IsSpaceForm (φ : SkeinAlgebra orientation R A →ₗ[R] R) : Prop where
  map_one : φ 1 = 1
  longitude_mul : ∀ x, φ (threaded A 1 0 * x) = circleValue A * φ x
  mul_meridian : ∀ x, φ (x * threaded A 0 1) = circleValue A * φ x
  diagonal : φ (threaded A 1 1) = -(↑A⁻¹ : R) ^ 3 * circleValue A

variable {φ : SkeinAlgebra orientation R A →ₗ[R] R}

/-- The product-to-sum formula read on pairs. -/
lemma threaded_mul_threaded_pair (A : Rˣ) (v w : ℤ × ℤ) :
    threaded A v.1 v.2 * threaded A w.1 w.2 =
      ((A ^ (v.1 * w.2 - v.2 * w.1) : Rˣ) : R) • threaded A (v + w).1 (v + w).2 +
        ((A ^ (-(v.1 * w.2 - v.2 * w.1)) : Rˣ) : R) • threaded A (v - w).1 (v - w).2 :=
  threaded_mul_threaded A v.1 v.2 w.1 w.2

/-- A space form is the vacuum coefficient on every threaded curve. -/
theorem IsSpaceForm.apply_threaded (hφ : IsSpaceForm φ) (v : ℤ × ℤ) :
    φ (threaded A v.1 v.2) = symm A v (qInt (A ^ 2)) 1 := by
  refine eq_coefficient A (F := fun v => φ (threaded A v.1 v.2)) (fun v => ?_) ?_ ?_ ?_
    hφ.diagonal (fun v => ?_) (fun v => ?_) v
  · simp [threaded_neg]
  · show φ (threaded A 0 0) = 2
    rw [threaded_zero_zero, show (2 : SkeinAlgebra orientation R A) = 1 + 1 from
      one_add_one_eq_two.symm, map_add, hφ.map_one]
    exact one_add_one_eq_two
  · simpa [hφ.map_one] using hφ.longitude_mul 1
  · simpa [hφ.map_one] using hφ.mul_meridian 1
  · have h := congrArg φ (threaded_mul_threaded_pair A (1, 0) v)
    rw [hφ.longitude_mul, map_add, map_smul, map_smul] at h
    simpa using h.symm
  · have h := congrArg φ (threaded_mul_threaded_pair A v (0, 1))
    rw [hφ.mul_meridian, map_add, map_smul, map_smul] at h
    simpa using h.symm

/-- A space form on a product of two threaded curves. -/
lemma IsSpaceForm.apply_mul (hφ : IsSpaceForm φ) (v w : ℤ × ℤ) :
    φ (threaded A v.1 v.2 * threaded A w.1 w.2) = symm A v (symm A w (qInt (A ^ 2))) 1 := by
  rw [threaded_mul_threaded_pair, map_add, map_smul, map_smul, symm_symm, hφ.apply_threaded,
    hφ.apply_threaded]
  rfl

/-- A space form on a product of three threaded curves. -/
lemma IsSpaceForm.apply_mul_mul (hφ : IsSpaceForm φ) (u v w : ℤ × ℤ) :
    φ (threaded A u.1 u.2 * threaded A v.1 v.2 * threaded A w.1 w.2) =
      symm A u (symm A v (symm A w (qInt (A ^ 2)))) 1 := by
  rw [threaded_mul_threaded_pair A u v, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul,
    map_smul, hφ.apply_mul, hφ.apply_mul, symm_symm A u v]
  rfl

/-- The empty link and the threaded curves, one for each pair of integers up to sign other than
`(0, 0)`. -/
def threadedFamily (A : Rˣ) : Option Half → SkeinAlgebra orientation R A
  | none => 1
  | some v => threaded A v.1.1 v.1.2

/-- A space form at a parameter of infinite order in a domain makes the threaded curves
independent. -/
theorem IsSpaceForm.linearIndependent [IsDomain R] (hφ : IsSpaceForm φ)
    (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) : LinearIndependent R (threadedFamily A) := by
  refine linearIndependent_iff.2 fun l hl => ?_
  rw [Finsupp.linearCombination_option] at hl
  have hsum : Finsupp.linearCombination R (threadedFamily A ∘ some) l.some =
      l.some.sum fun v r => r • threaded A v.1.1 v.1.2 := by
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun v _ => rfl
  rw [hsum] at hl
  suffices h : l none = 0 ∧ l.some = 0 from Finsupp.ext fun
    | none => h.1
    | some v => DFunLike.congr_fun h.2 v
  refine eq_zero_of_pairing hA fun a m => ?_
  generalize ((m : ℤ), (0 : ℤ)) = w
  rcases a with _ | u
  · show (_ + _ : ℤ → R) 1 = 0
    have h := congrArg (fun x => φ (x * threaded A w.1 w.2)) hl
    simp only [add_mul, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, map_add, map_sum, map_smul,
      zero_mul, map_zero] at h
    rw [show threadedFamily A none = 1 from rfl, one_mul, hφ.apply_threaded] at h
    simp only [hφ.apply_mul] at h
    simpa [Finsupp.sum] using h
  · show symm A u (_ + _ : ℤ → R) 1 = 0
    have h := congrArg
      (fun x => φ (threaded A u.1 u.2 * x * threaded A w.1 w.2)) hl
    simp only [mul_add, add_mul, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, map_add, map_sum, map_smul, zero_mul, mul_zero, map_zero] at h
    rw [show threadedFamily A none = 1 from rfl, mul_one, hφ.apply_mul] at h
    simp only [hφ.apply_mul_mul] at h
    simpa [Finsupp.sum] using h

end Canon.Skein.Torus

end

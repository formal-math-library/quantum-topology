/-
The entries of the inverse of Kashaev's R-matrix.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The inverse of Kashaev's R-matrix

The inverse of Kashaev's R-matrix is its complex conjugate in the coordinates `(x, y) ↦ (-y, -x)`
modulo `N`: the change of basis that carries the R-matrix to the braiding of quantum `sl₂` carries
the reversed conjugate matrix to the inverse braiding.

## Main results

* `VolumeConjecture.Expansion.rMatrix_inv_apply`: the entries of the inverse.
-/

noncomputable section

open Finset
open Matrix (of)
open Canon.MelvinMorton
open Canon.Kashaev (quarterRoot squareRoot gaugeFactor twistFactor fourier fourierInv pairBase
  colourMatrix)
open scoped ComplexConjugate Kronecker

namespace VolumeConjecture.Expansion

/-- A negative crossing is a positive one at the inverse variables, up to a power of `A`. -/
theorem colourEntry_false_eq {R : Type*} [CommRing R] (A Z : Rˣ) (a b k : ℕ) :
    colourEntry A Z false a b k =
      ((A ^ (-4 * (k : ℤ) * ((a : ℤ) - b - k)) : Rˣ) : R) * colourEntry A⁻¹ Z⁻¹ true a b k := by
  have hl : ∀ i, loweringFactor A⁻¹ Z⁻¹ true a i = loweringFactor A Z false a i := fun i => by
    simp [loweringFactor, inv_zpow', neg_sub, mul_comm]
  have hs : -(entryShift true a b k) + -4 * (k : ℤ) * ((a : ℤ) - b - k) =
      entryShift false a b k := by
    simp [entryShift]
    ring
  rw [colourEntry, colourEntry, inv_pow, Canon.qBinom_inv, prod_congr rfl fun i _ => hl i,
    show leadingUnit Z⁻¹ true = leadingUnit Z false by simp [leadingUnit],
    show A ^ entryShift false a b k =
        A⁻¹ ^ entryShift true a b k * A ^ (-4 * (k : ℤ) * ((a : ℤ) - b - k)) by
      rw [inv_zpow', ← zpow_add, hs]]
  simp only [Units.val_mul]
  ring

variable {N : ℕ}

/-- Conjugation inverts the variable `A`. -/
theorem map_conj_quarterRoot (N : ℕ) :
    Units.map (starRingEnd ℂ : ℂ →* ℂ) (quarterRoot N) = (quarterRoot N)⁻¹ := by
  refine Units.ext ?_
  rw [Units.val_inv_eq_inv_val]
  simp [quarterRoot, ← Complex.exp_conj, ← Complex.exp_neg, map_ofNat, neg_div]

/-- Conjugation inverts the powers of `A`. -/
theorem conj_quarterRoot_zpow (N : ℕ) (x : ℤ) :
    conj ((quarterRoot N : ℂ) ^ x) = (quarterRoot N : ℂ) ^ (-x) := by
  have h := congrArg Units.val (map_conj_quarterRoot N)
  rw [Units.coe_map, Units.val_inv_eq_inv_val] at h
  rw [map_zpow₀, show conj (quarterRoot N : ℂ) = _ from h, inv_zpow']

/-- The factor that conjugation and the reversal put on a vector of the gauge. -/
def flipGauge (N : ℕ) (u : Fin N × Fin N) : ℂ :=
  (quarterRoot N : ℂ) ^
    (-2 * (u.1 : ℤ) ^ 2 - 2 * (u.2 : ℤ) ^ 2 + 2 * (u.1 : ℤ) + 2 * (u.2 : ℤ))

variable [NeZero N]

/-- The conjugate of the normalisation of the transform. -/
theorem conj_gaugeFactor (y : Fin N) :
    conj (gaugeFactor N y) =
      (-1) ^ (y : ℕ) * (quarterRoot N : ℂ) ^ (-2 * (y : ℤ) ^ 2) * gaugeFactor N y := by
  have hq := Canon.Kashaev.isPrimitiveRoot_squareRoot (N := N)
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hc : ((((y : ℕ) + 1).choose 2 : ℕ) : ℤ) * 2 = (y : ℤ) * ((y : ℤ) + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact_mod_cast (Nat.div_mul_cancel
      (mul_comm (y : ℕ) ((y : ℕ) + 1) ▸ (y : ℕ).even_mul_succ_self).two_dvd).trans (mul_comm _ _)
  have hP := Canon.Kashaev.qPochhammer_ne_zero hq y.isLt
  have hpoch : conj (Canon.qPochhammer (squareRoot N) y) =
      Canon.qPochhammer (squareRoot N)⁻¹ y := by
    simp only [Canon.qPochhammer, map_prod, map_sub, map_one, map_pow,
      Canon.Kashaev.squareRoot_eq_zpow, conj_quarterRoot_zpow, _root_.zpow_neg]
  rw [gaugeFactor, map_div₀, map_mul, map_pow, map_neg, map_one, conj_quarterRoot_zpow, hpoch,
    Canon.Kashaev.qPochhammer_inv (Canon.Kashaev.root_ne_zero hq),
    Canon.Kashaev.squareRoot_eq_zpow, ← zpow_natCast _ (Nat.choose _ 2), ← zpow_mul]
  rw [Canon.Kashaev.squareRoot_eq_zpow] at hP
  have e : (quarterRoot N : ℂ) ^ (-(2 * (y : ℤ) ^ 2 + (y : ℤ))) *
      (quarterRoot N : ℂ) ^ (4 * ((((y : ℕ) + 1).choose 2 : ℕ) : ℤ)) =
      (quarterRoot N : ℂ) ^ (-2 * (y : ℤ) ^ 2) *
        (quarterRoot N : ℂ) ^ (2 * (y : ℤ) ^ 2 + (y : ℤ)) := by
    rw [← zpow_add₀ hA, ← zpow_add₀ hA]
    congr 1
    linear_combination 2 * hc
  have hA' : (quarterRoot N : ℂ) ^ (4 * ((((y : ℕ) + 1).choose 2 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ hA
  have hS : (((-1 : ℂ) ^ (y : ℕ)) ^ 2) = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← mul_div_assoc, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hA')) hP) hP]
  set S := (-1 : ℂ) ^ (y : ℕ)
  set P := Canon.qPochhammer ((quarterRoot N : ℂ) ^ (4 : ℤ)) (y : ℕ)
  set X := (quarterRoot N : ℂ) ^ (-(2 * (y : ℤ) ^ 2 + (y : ℤ)))
  set Y := (quarterRoot N : ℂ) ^ (-2 * (y : ℤ) ^ 2)
  set Z := (quarterRoot N : ℂ) ^ (2 * (y : ℤ) ^ 2 + (y : ℤ))
  set W := (quarterRoot N : ℂ) ^ (4 * ((((y : ℕ) + 1).choose 2 : ℕ) : ℤ))
  linear_combination (S * P * W⁻¹) * e + (S * P * X) * (mul_inv_cancel₀ hA').symm +
    (Y * Z * W⁻¹ * P * S) * hS.symm

/-- The conjugate of the transform at the reversed row. -/
theorem conj_fourier_neg (t y : Fin N) :
    conj (fourier N (-t) y) =
      (-1) ^ (y : ℕ) * (quarterRoot N : ℂ) ^ (-2 * (y : ℤ) ^ 2) * fourier N t y := by
  have hq := Canon.Kashaev.isPrimitiveRoot_squareRoot (N := N)
  simp only [fourier, Matrix.of_apply, map_mul, conj_gaugeFactor]
  rw [map_zpow₀, show conj (squareRoot N) = (squareRoot N)⁻¹ by
    rw [Canon.Kashaev.squareRoot_eq_zpow, conj_quarterRoot_zpow, _root_.zpow_neg], inv_zpow',
    Canon.Kashaev.zpow_eq_zpow hq (y := (t : ℤ) * ((y : ℕ) + 1))]
  · ring
  · have h : (N : ℤ) ∣ ((-t : Fin N) : ℤ) + (t : ℤ) := by
      have h := congrArg Fin.val (neg_add_cancel t)
      simp only [Fin.val_add, Fin.val_zero] at h
      exact_mod_cast Nat.dvd_of_mod_eq_zero h
    obtain ⟨g, hg⟩ := h
    exact ⟨-g * ((y : ℕ) + 1), by linear_combination (-((y : ℕ) : ℤ) - 1) * hg⟩

/-- The change of basis conjugated and reversed is the change of basis with the strands
exchanged. -/
theorem conj_pairBase_flip (r u : Fin N × Fin N) :
    conj (pairBase N (-r.2, -r.1) u) = flipGauge N u * pairBase N r u.swap := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  simp only [pairBase, Matrix.of_apply, map_mul, conj_fourier_neg, twistFactor, map_pow, map_neg,
    map_one, conj_quarterRoot_zpow, Prod.swap, flipGauge]
  have e : (quarterRoot N : ℂ) ^ (-2 * (u.1 : ℤ) ^ 2) *
      (quarterRoot N : ℂ) ^ (-2 * (u.2 : ℤ) ^ 2) * (quarterRoot N : ℂ) ^ (-(-2 * (u.2 : ℤ))) =
      (quarterRoot N : ℂ) ^
        (-2 * (u.1 : ℤ) ^ 2 - 2 * (u.2 : ℤ) ^ 2 + 2 * (u.1 : ℤ) + 2 * (u.2 : ℤ)) *
        (quarterRoot N : ℂ) ^ (-2 * (u.1 : ℤ)) := by
    rw [← zpow_add₀ hA, ← zpow_add₀ hA, ← zpow_add₀ hA]
    congr 1
    ring
  have hS : (((-1 : ℂ) ^ (u.2 : ℕ)) ^ 2) = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination ((-1 : ℂ) ^ (u.1 : ℕ) * (((-1 : ℂ) ^ (u.2 : ℕ)) ^ 2) *
      fourier N r.1 u.2 * fourier N r.2 u.1) * e +
    ((-1 : ℂ) ^ (u.1 : ℕ) * fourier N r.1 u.2 * fourier N r.2 u.1 *
      (quarterRoot N : ℂ) ^
        (-2 * (u.1 : ℤ) ^ 2 - 2 * (u.2 : ℤ) ^ 2 + 2 * (u.1 : ℤ) + 2 * (u.2 : ℤ)) *
      (quarterRoot N : ℂ) ^ (-2 * (u.1 : ℤ))) *
        hS

omit [NeZero N] in
/-- The two crossings are exchanged by conjugation with the strands exchanged. -/
theorem conj_colourMatrix_swap (u t : Fin N × Fin N) :
    flipGauge N u * conj (colourMatrix N true u.swap t.swap) =
      colourMatrix N false u t * flipGauge N t := by
  have hA : (quarterRoot N : ℂ) ≠ 0 := (quarterRoot N).ne_zero
  have hmap := map_conj_quarterRoot N
  simp only [colourMatrix, Matrix.of_apply, if_true, Bool.false_eq_true, if_false, Prod.swap,
    colourWeight, apply_ite conj, map_zero]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
    have hM := map_colourEntry (quarterRoot N) (quarterRoot N ^ (N : ℤ)) (starRingEnd ℂ) true
      (u.2 : ℕ) (u.1 : ℕ) ((u.2 : ℕ) - t.1)
    rw [map_zpow, show Units.map (starRingEnd ℂ).toMonoidHom (quarterRoot N) = _ from hmap,
      inv_zpow] at hM
    rw [colourEntry_false_eq, ← hM, flipGauge, flipGauge, mul_right_comm,
      Units.val_zpow_eq_zpow_val, ← zpow_add₀ hA]
    congr 2
    have hk' : (u.2 : ℤ) = (t.1 : ℤ) + k := by exact_mod_cast hk
    have ht : (t.2 : ℤ) = (u.1 : ℤ) + k := by omega
    rw [show (((u.2 : ℕ) - t.1 : ℕ) : ℤ) = k by omega, ht, hk']
    ring
  · ring

/-- **The inverse of Kashaev's R-matrix** is its conjugate in the coordinates
`(x, y) ↦ (-y, -x)`. -/
theorem rMatrix_inv_apply (s t : Fin N × Fin N) :
    (Kashaev.rMatrix N)⁻¹ s t = conj (Kashaev.rMatrix N (-s.2, -s.1) (-t.2, -t.1)) := by
  rw [Kashaev.rMatrix_eq_rMatrix]
  set R := Canon.Kashaev.rMatrix N
  set R' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    of fun s t => conj (R (-s.2, -s.1) (-t.2, -t.1))
  suffices h : R⁻¹ = R' from congrFun (congrFun h s) t
  have hRX := Canon.Kashaev.rMatrix_mul_pairBase (N := N)
  have hinvX := Canon.Kashaev.ite_rMatrix_mul_pairBase (N := N) false
  simp only [Bool.false_eq_true, if_false] at hinvX
  have hX : IsUnit (pairBase N).det := by
    have hF := Canon.Kashaev.fourierInv_mul_fourier (N := N)
    have hK : IsUnit (fourier N ⊗ₖ fourier N).det :=
      Matrix.isUnit_det_of_left_inverse (B := fourierInv N ⊗ₖ fourierInv N)
        (by rw [← Matrix.mul_kronecker_mul, hF, Matrix.one_kronecker_one])
    have hfac : pairBase N = (fourier N ⊗ₖ fourier N) *
        Matrix.diagonal fun u : Fin N × Fin N => twistFactor N u.2 := by
      ext a b
      simp [Matrix.mul_diagonal, pairBase]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    refine hK.mul (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun u _ => ?_))
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (quarterRoot N).ne_zero)
  have hR'X : R' * pairBase N = R⁻¹ * pairBase N := by
    rw [hinvX]
    ext s t
    have hκ : conj (-Canon.Kashaev.root N) = (-Canon.Kashaev.root N)⁻¹ := by
      rw [map_neg, ← neg_inv, ← Canon.Kashaev.quarterRoot_sq, conj_quarterRoot_zpow,
        _root_.zpow_neg]
    have hd : ∀ u : Fin N × Fin N, flipGauge N u ≠ 0 := fun u =>
      zpow_ne_zero _ (quarterRoot N).ne_zero
    have hds : ∀ u : Fin N × Fin N, flipGauge N u.swap = flipGauge N u := fun u => by
      simp only [flipGauge, Prod.swap]
      ring_nf
    set flip : Fin N × Fin N ≃ Fin N × Fin N :=
      (Equiv.prodComm _ _).trans ((Equiv.neg _).prodCongr (Equiv.neg _))
    refine mul_left_cancel₀ (hd t) ?_
    calc flipGauge N t * (R' * pairBase N) s t
        = conj ((R * pairBase N) (-s.2, -s.1) t.swap) := by
          rw [Matrix.mul_apply, mul_sum, Matrix.mul_apply, map_sum]
          refine Fintype.sum_equiv flip _ _ fun r => ?_
          rw [map_mul, show flip r = (-r.2, -r.1) from rfl, conj_pairBase_flip, Prod.swap_swap,
            hds]
          simp [R']
          ring
      _ = flipGauge N t * (((-Canon.Kashaev.root N) ^ (-1 : ℤ)) •
            (pairBase N * colourMatrix N false)) s t := by
          rw [hRX, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hκ,
            _root_.zpow_neg_one, Matrix.mul_apply, Matrix.mul_apply, map_sum, mul_sum, mul_sum,
            mul_sum]
          refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun u => ?_
          have hc := conj_colourMatrix_swap u.swap t
          rw [Prod.swap_swap, hds] at hc
          rw [map_mul, conj_pairBase_flip, Equiv.prodComm_apply]
          linear_combination ((-Canon.Kashaev.root N)⁻¹ * pairBase N s u.swap) * hc
  have h := congrArg (· * (pairBase N)⁻¹) hR'X
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.mul_one] using h.symm

end VolumeConjecture.Expansion

end

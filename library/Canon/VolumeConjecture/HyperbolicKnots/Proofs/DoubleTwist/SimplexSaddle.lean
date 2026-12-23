import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.FourTetrahedra
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SaddleExistence
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Simplex

/-!
# The saddle of a double twist knot on the simplex

The saddle of the two octahedra of a double twist knot is a critical point of the potential on the
simplex: the corners of this point are the angles of the four tetrahedra, and the value is the sum
of the values of the octahedra.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.simplexPoint`: the point of the simplex.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.simplexPoint_mem`
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.fderiv_simplexPotential`
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.re_simplexPotential`
-/

noncomputable section

open Complex Finset KashaevVolumeConjecture.TwistKnots
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lob)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

variable {k l : ℤ} {z₁ z₂ w₁ w₂ : ℂ} {z : Fin 3 → ℂ}

/-- The point of the simplex that belongs to two octahedra. -/
def simplexPoint (z₁ z₂ : ℂ) : Fin 3 → ℂ :=
  ![1 / 2 + (z₁ + z₂) / 2, 1 / 2 + (innerSlope z₂ - innerSlope z₁) / (2 * π * I),
    1 - tetrahedronAngle (-z₁) (-z₂)]

section Strip

variable (h₁ : z₁.re ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) (h₂ : z₂.re ∈ Set.Ioo (-(1 / 2) : ℝ) (1 / 2))
include h₁ h₂

/-- The corners of this point are the angles of the four tetrahedra. -/
theorem corner_simplexPoint : corner (simplexPoint z₁ z₂) =
    ![tetrahedronAngle (-z₂) (-z₁), tetrahedronAngle z₂ z₁, tetrahedronAngle z₁ z₂,
      tetrahedronAngle (-z₁) (-z₂)] := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := tetrahedronAngle_eq h₁ h₂ rfl rfl rfl
  simp only [corner, simplexPoint, e₁, e₂, e₃, e₄, Matrix.cons_val]
  congrm ![?_, ?_, ?_, ?_] <;> ring

/-- The point lies over the interior of the simplex. -/
theorem simplexPoint_mem : simplexPoint z₁ z₂ ∈ simplexDomain := by
  intro i
  rw [corner_simplexPoint h₁ h₂]
  fin_cases i
  exacts [(re_tetrahedronAngle_mem (neg_re_mem h₂) (neg_re_mem h₁)).1,
    (re_tetrahedronAngle_mem h₂ h₁).1, (re_tetrahedronAngle_mem h₁ h₂).1,
    (re_tetrahedronAngle_mem (neg_re_mem h₁) (neg_re_mem h₂)).1]

end Strip

/-- The corners change linearly along a line. -/
theorem corner_add_smul (z v : Fin 3 → ℂ) (t : ℂ) (i : Fin 4) : corner (z + t • v) i =
    corner z i + t * ![v 2 - v 0, v 2 - v 1, v 0 + v 1 - v 2, -v 2] i := by
  fin_cases i <;> simp [corner] <;> ring

/-- The derivative of the potential along a line. -/
theorem hasDerivAt_simplexPotential (hz : z ∈ simplexDomain) (v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℂ => simplexPotential k l (z + t • v))
      (∑ i, lobDeriv (π * corner z i) * ![v 2 - v 0, v 2 - v 1, v 0 + v 1 - v 2, -v 2] i +
        2 * π * I * (k * (z 0 - 1 / 2) * v 0 + l * (z 1 - 1 / 2) * v 1)) 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ∀ i, HasDerivAt (fun t : ℂ => lob (π * corner (z + t • v) i))
      (lobDeriv (π * corner z i) * (π * ![v 2 - v 0, v 2 - v 1, v 0 + v 1 - v 2, -v 2] i)) 0 := by
    intro i
    have h := hasDerivAt_lob (pi_mul_corner_mem hz i).1 (pi_mul_corner_mem hz i).2
    simp only [corner_add_smul]
    generalize ![v 2 - v 0, v 2 - v 1, v 0 + v 1 - v 2, -v 2] i = c
    have h2 : HasDerivAt (fun t : ℂ => π * (corner z i + t * c)) (π * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).mul_const c).const_add (corner z i)).const_mul (π : ℂ)
    exact h.comp_of_eq 0 h2 (by simp)
  have h2 : ∀ i, HasDerivAt (fun t : ℂ => ((z + t • v) i - 1 / 2) ^ 2)
      (2 * (z i - 1 / 2) * v i) 0 := fun i => by
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v i)).const_add (z i)).sub_const
      (1 / 2)).fun_pow 2
    simpa using h
  have h3 := ((HasDerivAt.fun_sum (u := univ) fun i _ => h1 i).div_const (π : ℂ)).add
    ((((h2 0).const_mul (k : ℂ)).add ((h2 1).const_mul (l : ℂ))).const_mul (π * I))
  refine h3.congr_deriv ?_
  rw [sum_div]
  congr 1
  · exact sum_congr rfl fun i _ => by field_simp
  · ring

/-- **The saddle of the two octahedra** is a critical point of the potential on the simplex. -/
theorem IsCritical.fderiv_simplexPotential (hw : IsCritical k l 1 1 w₁ w₂) :
    fderiv ℂ (fun z => simplexPotential k l z - 2 * π * I * (z 0 + z 1)) (simplexPoint w₁ w₂) =
      0 := by
  have hp := simplexPoint_mem hw.re_mem_fst hw.re_mem_snd
  have hd := (differentiableOn_simplexPotential k l).differentiableAt
    (isOpen_simplexDomain.mem_nhds hp)
  obtain ⟨e1, e2, e3⟩ := lobDeriv_add hw.re_mem_fst hw.re_mem_snd rfl rfl rfl rfl
  have a1 := hw.add_eq
  have a2 := hw.sub_eq
  have a3 : 2 * π * I * ((innerSlope w₂ - innerSlope w₁) / (2 * π * I)) =
    innerSlope w₂ - innerSlope w₁ := mul_div_cancel₀ _ two_pi_I_ne_zero
  push_cast at a1 a2
  ext v
  rw [← (hd.fun_sub (by fun_prop)).lineDeriv_eq_fderiv, lineDeriv]
  have h : HasDerivAt (fun t : ℂ => simplexPotential k l (simplexPoint w₁ w₂ + t • v) -
      2 * π * I * ((simplexPoint w₁ w₂ + t • v) 0 + (simplexPoint w₁ w₂ + t • v) 1)) _ 0 :=
    ((hasDerivAt_simplexPotential hp v).fun_sub
      ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0 + v 1)).const_add
        (simplexPoint w₁ w₂ 0 + simplexPoint w₁ w₂ 1)).const_mul (2 * π * I))).congr_of_eventuallyEq
          (.of_forall fun t => by simp; ring)
  rw [h.deriv, corner_simplexPoint hw.re_mem_fst hw.re_mem_snd]
  simp only [Fin.sum_univ_four, Matrix.cons_val, simplexPoint, zero_apply]
  linear_combination v 0 * ((e1 + e3) / 2 + a1) + v 1 * ((e2 + e3) / 2 + a2 + l * a3) - v 2 * e3

/-- **The value at the saddle** is the sum of the values of the two octahedra. -/
theorem IsCritical.re_simplexPotential (hw : IsCritical k l 1 1 w₁ w₂) :
    π * (simplexPotential k l (simplexPoint w₁ w₂) -
      2 * π * I * (simplexPoint w₁ w₂ 0 + simplexPoint w₁ w₂ 1)).re =
        shapeValue w₁ + shapeValue w₂ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := sum_lob hw.re_mem_fst hw.re_mem_snd
  have a1 := hw.add_eq
  have a2 := hw.sub_eq
  have a3 : 2 * π * I * ((innerSlope w₂ - innerSlope w₁) / (2 * π * I)) =
    innerSlope w₂ - innerSlope w₁ := mul_div_cancel₀ _ two_pi_I_ne_zero
  push_cast at a1 a2
  have h : simplexPotential k l (simplexPoint w₁ w₂) -
      2 * π * I * (simplexPoint w₁ w₂ 0 + simplexPoint w₁ w₂ 1) =
      innerRate w₁ + innerRate w₂ - (w₁ * innerSlope w₁ + w₂ * innerSlope w₂) / 2 -
        π * I * (w₁ + w₂) / 2 - (innerSlope w₂ - innerSlope w₁) / 2 - 2 * π * I := by
    rw [simplexPotential, simplexRate, corner_simplexPoint hw.re_mem_fst hw.re_mem_snd]
    simp only [Fin.sum_univ_four, Matrix.cons_val, simplexPoint]
    rw [show ∀ a b c d : ℂ, a + b + c + d = c + b + a + d by intros; ring, hs,
      mul_div_cancel_left₀ _ hπ]
    generalize (innerSlope w₂ - innerSlope w₁) / (2 * π * I) = v at *
    linear_combination (w₁ + w₂) / 4 * a1 + v / 2 * a2 + (l * v / 2 - (w₁ - w₂) / 4 - 1 / 2) * a3
  have b1 := congrArg re a1
  have b2 := congrArg im a1
  have b3 := congrArg re a2
  have b4 := congrArg im a2
  rw [h, shapeValue_eq hw.re_mem_fst, shapeValue_eq hw.re_mem_snd, ← re_innerRate hw.re_mem_fst,
    ← re_innerRate hw.re_mem_snd]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, div_ofNat_re, intCast_re, intCast_im, one_re, one_im] at b1 b2 b3 b4 ⊢
  linear_combination -π / 4 * ((w₁.re + w₂.re) * b1 + (w₁.im + w₂.im) * b2) +
    1 / 4 * (((innerSlope w₂).re - (innerSlope w₁).re) * b4 -
      ((innerSlope w₂).im - (innerSlope w₁).im) * b3)

end KashaevVolumeConjecture.DoubleTwist

end

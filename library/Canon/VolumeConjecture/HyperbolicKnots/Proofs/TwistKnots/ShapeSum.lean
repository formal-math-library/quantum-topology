import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Gluing
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Matrices

/-!
# The Bloch–Wigner values of the tetrahedra of a twist knot

The images of the four tetrahedra under an equivariant map have the cross-ratios `-s`, `1/s`, `s`
and `-1/s`, where the second meridian acts by the matrix `!![1, 0; s - s⁻¹, 1]`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.blochWignerHom_sum_tetrahedron`
-/

noncomputable section

open Matrix Hyperbolic FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.TwistKnots

variable {G B : Type*} [Group G] [MulAction G B] {y m : G} {a e : B} {φ : B → OnePoint ℂ}
  {s b : ℂ} {N : SL(2, ℂ)}

/-- A fixed point of the commutator. -/
theorem moebiusAtInfinity_commutatorMatrix (hs : s ≠ 0) (hs' : s - 1 ≠ 0) :
    moebiusAtInfinity (commutatorMatrix (s - s⁻¹)) ((s / (s - 1) : ℂ) : OnePoint ℂ) =
      ((s / (s - 1) : ℂ) : OnePoint ℂ) := by
  have h := coe_commutatorMatrix (s - s⁻¹)
  have e00 : commutatorMatrix (s - s⁻¹) 0 0 = 1 - (s - s⁻¹) := congrFun (congrFun h 0) 0
  have e01 : commutatorMatrix (s - s⁻¹) 0 1 = s - s⁻¹ := congrFun (congrFun h 0) 1
  have e10 : commutatorMatrix (s - s⁻¹) 1 0 = -(s - s⁻¹) ^ 2 := congrFun (congrFun h 1) 0
  have e11 : commutatorMatrix (s - s⁻¹) 1 1 = (s - s⁻¹) ^ 2 + (s - s⁻¹) + 1 :=
    congrFun (congrFun h 1) 1
  have h1 : -(s - s⁻¹) ^ 2 * (s / (s - 1)) + ((s - s⁻¹) ^ 2 + (s - s⁻¹) + 1) = (s ^ 2)⁻¹ := by
    field_simp
    ring
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e00, e01, e10, e11, h1,
    if_neg (inv_ne_zero (pow_ne_zero 2 hs)), OnePoint.coe_eq_coe]
  field_simp
  ring

/-- **The sum of the Bloch–Wigner values of the four tetrahedra.** -/
theorem blochWignerHom_sum_tetrahedron (hs : s ≠ 0) (hs' : s ^ 2 ≠ 1)
    (hN : N.1 = !![-(s - s⁻¹) * b, b; -(s - s⁻¹) * b, 2 * b])
    (hy : ∀ w, φ (y • w) = moebiusAtInfinity (parabolicMatrix 0 (s - s⁻¹)) (φ w))
    (hm : ∀ w, φ (m • w) = moebiusAtInfinity N (φ w))
    (ha : φ a = ∞) (he : φ e = ((s / (s - 1) : ℂ) : OnePoint ℂ)) :
    blochWignerHom (∑ t, orientation t • PreBloch.tupleSymbol (φ ∘ tetrahedron y m a e t)) =
      -2 * (Complex.blochWigner s + Complex.blochWigner (-s⁻¹)) := by
  have hs1 : s - 1 ≠ 0 := fun h => hs' (by rw [sub_eq_zero.1 h, one_pow])
  have hs2 : s + 1 ≠ 0 := fun h => hs' (by linear_combination (s - 1) * h)
  have ht : s - s⁻¹ ≠ 0 := fun h => hs' (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hs)
  have hb : b ≠ 0 := by
    rintro rfl
    have h := N.2
    rw [hN] at h
    simp at h
  have e00 : N 0 0 = -(s - s⁻¹) * b := congrFun (congrFun hN 0) 0
  have e01 : N 0 1 = b := congrFun (congrFun hN 0) 1
  have e10 : N 1 0 = -(s - s⁻¹) * b := congrFun (congrFun hN 1) 0
  have e11 : N 1 1 = 2 * b := congrFun (congrFun hN 1) 1
  obtain ⟨f00, f01, f10, f11⟩ := parabolicMatrix_apply 0 (s - s⁻¹)
  have h0 : φ (y • a) = ((1 / (s - s⁻¹) : ℂ) : OnePoint ℂ) := by
    rw [hy, ha, moebiusAtInfinity, Kleinian.toGL_smul_infty, f10, if_neg ht, f00, mul_zero,
      add_zero]
  have h1 : φ (m • a) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hm, ha, moebiusAtInfinity, Kleinian.toGL_smul_infty, e10,
      if_neg (mul_ne_zero (neg_ne_zero.2 ht) hb), e00, div_self (mul_ne_zero (neg_ne_zero.2 ht) hb)]
  have h2 : φ ((m * y) • a) = ((0 : ℂ) : OnePoint ℂ) := by
    have h : -(s - s⁻¹) * b * (1 / (s - s⁻¹)) = -b := by
      rw [mul_one_div, neg_mul, neg_div, mul_div_cancel_left₀ _ ht]
    rw [mul_smul, hm, h0, moebiusAtInfinity, Kleinian.toGL_smul_coe, e00, e01, e10, e11, h,
      neg_add_cancel, zero_div, if_neg]
    simpa [two_mul] using hb
  have h3 : φ ((m * m * y) • a) = ((1 / 2 : ℂ) : OnePoint ℂ) := by
    rw [mul_assoc, mul_smul, hm, h2, moebiusAtInfinity, Kleinian.toGL_smul_coe, e00, e01, e10, e11,
      mul_zero, zero_add, zero_add, if_neg (mul_ne_zero two_ne_zero hb), OnePoint.coe_eq_coe]
    field_simp
  have h4 : φ (y⁻¹ • e) = ((-1 / (s - 1) : ℂ) : OnePoint ℂ) := by
    have h := congrArg (moebiusAtInfinity (parabolicMatrix 0 (s - s⁻¹))⁻¹) (hy (y⁻¹ • e))
    obtain ⟨g00, g01, g10, g11⟩ := parabolicMatrix_apply 0 (-(s - s⁻¹))
    have h5 : -(s - s⁻¹) * (s / (s - 1)) + (1 - -(s - s⁻¹) * 0) = -s := by
      field_simp
      ring
    rw [smul_inv_smul, he, moebiusAtInfinity_inv_apply, parabolicMatrix_inv, moebiusAtInfinity,
      Kleinian.toGL_smul_coe, g00, g01, g10, g11, h5, if_neg (neg_ne_zero.2 hs)] at h
    rw [← h, OnePoint.coe_eq_coe]
    field_simp
    ring
  have d1 : 1 - s / (s - 1) = -1 / (s - 1) := by
    field_simp
    ring
  have d2 : 1 - -1 / (s - 1) = s / (s - 1) := by
    field_simp
    ring
  have d3 : 1 / 2 - s / (s - 1) = -(s + 1) / (2 * (s - 1)) := by
    field_simp
    ring
  have d4 : 1 / 2 - -1 / (s - 1) = (s + 1) / (2 * (s - 1)) := by
    field_simp
    ring
  have c0 : PreBloch.crossRatio (φ e) (φ (y⁻¹ • e)) (φ (m • a)) (φ a) = -s := by
    rw [he, h4, h1, ha, crossRatio_coe_infty, d1, d2]
    field_simp
  have c1 : PreBloch.crossRatio (φ e) (φ (y⁻¹ • e)) (φ ((m * m * y) • a)) (φ (m • a)) = s⁻¹ := by
    rw [he, h4, h1, h3, crossRatio_coe, d1, d2, d3, d4]
    field_simp
  have c2 : PreBloch.crossRatio (φ e) (φ (y⁻¹ • e)) (φ ((m * m * y) • a)) (φ ((m * y) • a)) =
      s := by
    rw [he, h4, h2, h3, crossRatio_coe, d3, d4]
    field_simp
    ring
  have c3 : PreBloch.crossRatio (φ e) (φ (y⁻¹ • e)) (φ ((m * y) • a)) (φ a) = -s⁻¹ := by
    rw [he, h4, h2, ha, crossRatio_coe_infty, zero_sub, zero_sub]
    field_simp
  have e0 : blochWignerHom (PreBloch.tupleSymbol (φ ∘ tetrahedron y m a e 0)) =
      -Complex.blochWigner (-s⁻¹) := by
    rw [blochWignerHom_tupleSymbol, ← blochWigner_inv, ← neg_inv, inv_inv]
    exact congrArg _ c0
  have e1 : blochWignerHom (PreBloch.tupleSymbol (φ ∘ tetrahedron y m a e 1)) =
      -Complex.blochWigner s := by
    rw [blochWignerHom_tupleSymbol, ← blochWigner_inv]
    exact congrArg _ c1
  have e2 : blochWignerHom (PreBloch.tupleSymbol (φ ∘ tetrahedron y m a e 2)) =
      Complex.blochWigner s := by
    rw [blochWignerHom_tupleSymbol]
    exact congrArg _ c2
  have e3 : blochWignerHom (PreBloch.tupleSymbol (φ ∘ tetrahedron y m a e 3)) =
      Complex.blochWigner (-s⁻¹) := by
    rw [blochWignerHom_tupleSymbol]
    exact congrArg _ c3
  rw [map_sum, Fin.sum_univ_four]
  simp only [map_zsmul, e0, e1, e2, e3]
  simp [orientation]
  ring

end KashaevVolumeConjecture.TwistKnots

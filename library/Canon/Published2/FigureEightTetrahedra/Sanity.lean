import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.Hyperbolic.CuspCompactification
import Canon.Published2.FigureEightTetrahedra
import Canon.Published2.RileyGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Tests for the ideal tetrahedra of the figure-eight knot

Both tetrahedra are regular.  Each face pairing carries the vertices of a face of the first
tetrahedron to those of a face of the second, and the gluing is that of `FigureEightKnot.gluing`.
The face pairings generate a group that is conjugate to Riley's group.
-/

namespace Published2.FigureEightTetrahedraSanity

open Complex UpperHalfSpace Hyperbolic FigureEightTetrahedra
open scoped MatrixGroups OnePoint Real

/-! ### The number `ω` -/

/-- The number `ω` satisfies `ω² = ω - 1`. -/
theorem omega_sq : omega ^ 2 = omega - 1 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [omega]
  linear_combination (1 / 4 * I ^ 2) * h + 3 / 4 * I_sq

/-- The number `ω` lies in the upper half plane. -/
theorem omega_im_pos : 0 < omega.im := by
  simp [omega]

/-- The number `ω` is `exp (π i / 3)`. -/
theorem omega_eq_exp : omega = exp (π / 3 * I) := by
  rw [exp_mul_I, show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three, omega]
  push_cast
  ring

theorem omega_ne_zero : omega ≠ 0 := fun h => by
  simpa [h] using omega_im_pos

/-- The opposite number is a primitive cube root of unity. -/
theorem isPrimitiveRoot_neg_omega : IsPrimitiveRoot (-omega) 3 := by
  rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.cyclotomic_three]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  linear_combination omega_sq

/-! ### The tetrahedra -/

/-- The first tetrahedron has the shape `ω`. -/
theorem shapeParameter_zero :
    shapeParameter (vertex 0 3) (vertex 0 0) (vertex 0 1) (vertex 0 2) = omega := by
  change (omega - 0) / (1 - 0) = omega
  simp

/-- The second tetrahedron has the shape `ω`. -/
theorem shapeParameter_one :
    shapeParameter (vertex 1 3) (vertex 1 0) (vertex 1 2) (vertex 1 1) = omega := by
  change (omega - 1) / (omega + 1 - 1) = omega
  rw [add_sub_cancel_right, div_eq_iff omega_ne_zero]
  linear_combination -omega_sq

/-- A tetrahedron with the shape `ω` is regular: its three edge parameters are equal. -/
theorem edgeParameters_omega (j : Fin 3) : edgeParameters omega j = omega := by
  have h0 := omega_ne_zero
  have h1 : 1 - omega ≠ 0 := fun h => by
    have h2 : omega = 1 := by linear_combination -h
    simpa [h2] using omega_im_pos
  fin_cases j
  · rfl
  · change 1 / (1 - omega) = omega
    rw [div_eq_iff h1]
    linear_combination omega_sq
  · change 1 - 1 / omega = omega
    field_simp
    linear_combination -omega_sq

/-! ### The face pairings -/

/-- The number `ω` satisfies `ω³ = -1`. -/
theorem omega_pow_three : omega ^ 3 = -1 := by
  linear_combination (omega + 1) * omega_sq

/-- The matrix `T_B` as in the source, with the factor `i/√ω`. -/
theorem coe_facePairing_one : (facePairing 1 : Matrix (Fin 2) (Fin 2) ℂ) =
    (I / omega ^ (1 / 2 : ℂ)) • !![1, 1; 1, -omega ^ 2] := by
  have h : I / omega ^ (1 / 2 : ℂ) = omega := by
    have h1 : omega ^ (1 / 2 : ℂ) = exp (π / 6 * I) := by
      have h2 : log omega = π / 3 * I := by
        have him : (π / 3 * I : ℂ).im = π / 3 := by simp
        rw [omega_eq_exp, log_exp] <;> rw [him] <;> linarith [Real.pi_pos]
      rw [cpow_def_of_ne_zero omega_ne_zero, h2]
      ring_nf
    rw [h1, div_eq_iff (exp_ne_zero _), omega_eq_exp, ← exp_add]
    trans exp (π / 2 * I)
    · exact exp_pi_div_two_mul_I.symm
    · ring_nf
  rw [h]
  change !![omega, omega; omega, -omega ^ 3] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ']

/-- A Möbius transformation at a complex number that is not its pole. -/
theorem moebiusAtInfinity_coe {g : SL(2, ℂ)} {z w : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0)
    (hw : g 0 0 * z + g 0 1 = w * (g 1 0 * z + g 1 1)) :
    moebiusAtInfinity g (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  classical
  have h1 : moebiusAtInfinity g (z : OnePoint ℂ) = _ := OnePoint.smul_some_eq_ite
  exact (h1.trans (if_neg h)).trans (congrArg _ ((div_eq_iff h).2 hw))

/-- The face opposite to the vertex `j` of the first tetrahedron is carried to a face of the second:
the table gives the images of its vertices. -/
theorem facePairing_vertex {j i : Fin 4} (h : i ≠ j) :
    moebiusAtInfinity (facePairing j) (vertex 0 i) =
      vertex 1 (![![2, 0, 1, 3], ![1, 3, 2, 0], ![1, 2, 0, 3], ![3, 0, 2, 1]] j i) := by
  classical
  have h0 := omega_ne_zero
  have h2 := omega_sq
  have h3 : omega - 1 ≠ 0 := by rw [← h2]; exact pow_ne_zero 2 h0
  have hA (p : OnePoint ℂ) : moebiusAtInfinity (facePairing 0) p = p := by
    change moebiusAtInfinity 1 p = p
    simp [moebiusAtInfinity]
  fin_cases j <;> fin_cases i
  · exact absurd rfl h
  · exact hA _
  · exact hA _
  · exact hA _
  · refine moebiusAtInfinity_coe (w := omega) ?_ ?_
    · change omega * 0 + -omega ^ 3 ≠ 0
      simp [omega_pow_three]
    · change omega * 0 + omega = omega * (omega * 0 + -omega ^ 3)
      simp [omega_pow_three]
  · exact absurd rfl h
  · refine moebiusAtInfinity_coe (w := omega + 1) ?_ ?_
    · change omega * omega + -omega ^ 3 ≠ 0
      rw [show omega * omega + -omega ^ 3 = omega by linear_combination h2 - omega_pow_three]
      exact h0
    · change omega * omega + omega = (omega + 1) * (omega * omega + -omega ^ 3)
      linear_combination (-omega - 1) * h2 + (omega + 1) * omega_pow_three
  · have h1 : moebiusAtInfinity (facePairing 1) ∞ = _ := OnePoint.smul_infty_eq_ite _
    exact (h1.trans (if_neg h0)).trans (congrArg _ (div_self h0))
  · refine moebiusAtInfinity_coe (w := omega) ?_ ?_
    · change (0 : ℂ) * 0 + 1 ≠ 0
      simp
    · change 1 * 0 + omega = omega * (0 * 0 + 1)
      simp
  · refine moebiusAtInfinity_coe (w := omega + 1) ?_ ?_
    · change (0 : ℂ) * 1 + 1 ≠ 0
      simp
    · change 1 * 1 + omega = (omega + 1) * (0 * 1 + 1)
      ring
  · exact absurd rfl h
  · exact OnePoint.smul_infty_eq_self_iff.2 rfl
  · have h1 : moebiusAtInfinity (facePairing 3) ((0 : ℂ) : OnePoint ℂ) = _ :=
      OnePoint.smul_some_eq_ite
    exact h1.trans (if_pos (by change (1 : ℂ) * 0 + 0 = 0; simp))
  · refine moebiusAtInfinity_coe (w := 1) ?_ ?_
    · change (1 : ℂ) * 1 + 0 ≠ 0
      simp
    · change (2 : ℂ) * 1 + -1 = 1 * (1 * 1 + 0)
      ring
  · refine moebiusAtInfinity_coe (w := omega + 1) ?_ ?_
    · change 1 * omega + 0 ≠ 0
      simpa using h0
    · change 2 * omega + -1 = (omega + 1) * (1 * omega + 0)
      linear_combination -h2
  · exact absurd rfl h

/-- The gluing of the two tetrahedra is that of `FigureEightKnot.gluing`, for numberings `π₀` and
`π₁` of their vertices. -/
theorem exists_gluingPerm : ∃ π₀ π₁ : Equiv.Perm (Fin 4), ∀ j i, i ≠ j →
    moebiusAtInfinity (facePairing (π₀ j)) (vertex 0 (π₀ i)) =
      vertex 1 (π₁ (FigureEightKnot.gluingPerm j i)) := by
  refine ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
    ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩, fun j i h => ?_⟩
  rw [facePairing_vertex ((Equiv.injective _).ne h)]
  revert j i
  exact fun j i h => congrArg _ (by revert j i; decide)

/-! ### The group -/

/-- The face pairing `T_B` is a product of the others. -/
theorem facePairing_one_eq : facePairing 1 =
    facePairing 2 * (facePairing 3)⁻¹ * (facePairing 2)⁻¹ * facePairing 3 := by
  refine Subtype.ext ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  change !![omega, omega; omega, -omega ^ 3] = !![1, omega; 0, 1] * !![2, -1; 1, 0].adjugate *
    !![1, omega; 0, 1].adjugate * !![2, -1; 1, 0]
  simp only [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, omega_pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination -omega_sq

/-- The face pairings generate a group that is conjugate to Riley's group of the figure-eight knot,
in the group of the orientation-preserving isometries of hyperbolic 3-space. -/
theorem exists_conj_rileyGroup : ∃ U : PSL(2, ℂ),
    (Subgroup.closure (Set.range fun j => (facePairing j : PSL(2, ℂ)))).map
      (MulAut.conj U).toMonoidHom = RileyGroup.rileyGroup (-omega) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℂ, s ≠ 0 ∧ omega = s * s :=
    ⟨exp (π / 6 * I), exp_ne_zero _, by rw [omega_eq_exp, ← exp_add]; ring_nf⟩
  let U : SL(2, ℂ) := ⟨!![s⁻¹, -s⁻¹; 0, s], by simp [hs0]⟩
  have hC : U * facePairing 2 = RileyGroup.meridian * U := by
    refine Subtype.ext ?_
    change !![s⁻¹, -s⁻¹; 0, s] * !![1, omega; 0, 1] = !![1, 1; 0, 1] * !![s⁻¹, -s⁻¹; 0, s]
    simp [hs, hs0, neg_add_eq_sub, ← sub_eq_add_neg]
  have hD : U * facePairing 3 = RileyGroup.secondMeridian (-omega) * U := by
    refine Subtype.ext ?_
    change !![s⁻¹, -s⁻¹; 0, s] * !![2, -1; 1, 0] =
      !![1, 0; - -omega, 1] * !![s⁻¹, -s⁻¹; 0, s]
    simp [hs, hs0]
    ring
  let p : SL(2, ℂ) →* PSL(2, ℂ) := QuotientGroup.mk' _
  have hr : Subgroup.closure (Set.range fun j => p (facePairing j)) =
      Subgroup.closure {p (facePairing 2), p (facePairing 3)} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) (Subgroup.closure_mono ?_)
    · have h2 : p (facePairing 2) ∈ Subgroup.closure {p (facePairing 2), p (facePairing 3)} :=
        Subgroup.subset_closure (Or.inl rfl)
      have h3 : p (facePairing 3) ∈ Subgroup.closure {p (facePairing 2), p (facePairing 3)} :=
        Subgroup.subset_closure (Or.inr rfl)
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change p 1 ∈ _
        rw [map_one]
        exact one_mem _
      · change p (facePairing 1) ∈ _
        rw [facePairing_one_eq]
        simp only [map_mul, map_inv]
        exact mul_mem (mul_mem (mul_mem h2 (inv_mem h3)) (inv_mem h2)) h3
      · exact h2
      · exact h3
    · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  refine ⟨p U, ?_⟩
  change (Subgroup.closure (Set.range fun j => p (facePairing j))).map _ =
    Subgroup.closure {p RileyGroup.meridian, p (RileyGroup.secondMeridian (-omega))}
  rw [hr, MonoidHom.map_closure, Set.image_pair]
  change Subgroup.closure {p U * p (facePairing 2) * (p U)⁻¹, p U * p (facePairing 3) * (p U)⁻¹} = _
  rw [← map_mul, ← map_mul, hC, hD, map_mul, map_mul, mul_inv_cancel_right, mul_inv_cancel_right]

end Published2.FigureEightTetrahedraSanity

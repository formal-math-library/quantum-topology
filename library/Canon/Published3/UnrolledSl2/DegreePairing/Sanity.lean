/-
Tests for the pairing of degrees and transparent objects of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.UnrolledSl2.DegreePairing
import Canon.QuantumGroup.UnrolledBraiding.Sanity

namespace Published3.UnrolledSl2

namespace DegreePairingSanity

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

private theorem coe_degreePairing (μ : ℂ) (t : ℤ) :
    (degreePairing r μ t : ℂ) = CGP.qPow r ((if Even r then t else 2 * t : ℤ) * r * μ) := rfl

/-- The pairing is additive in the degree. -/
theorem degreePairing_add_left (g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (t : ℤ) :
    degreePairing r (g + h) t = degreePairing r g t * degreePairing r h t := by
  induction g using QuotientAddGroup.induction_on with | _ μ
  induction h using QuotientAddGroup.induction_on with | _ ν
  refine Units.ext ?_
  rw [Units.val_mul, ← QuotientAddGroup.mk_add, coe_degreePairing, coe_degreePairing,
    coe_degreePairing, mul_add, CGP.QPow.add]

/-- The pairing is additive in the integer. -/
theorem degreePairing_add_right (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (s t : ℤ) :
    degreePairing r g (s + t) = degreePairing r g s * degreePairing r g t := by
  induction g using QuotientAddGroup.induction_on with | _ μ
  refine Units.ext ?_
  rw [Units.val_mul, coe_degreePairing, coe_degreePairing, coe_degreePairing, ← CGP.QPow.add]
  refine CGP.QPow.congr r ?_
  split_ifs <;> push_cast <;> ring

/-- The double braiding of `σ ^ t` with a module of degree `g` is the multiplication by the scalar
of `g` and `t`. -/
theorem braiding_comp_braiding {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V : WeightModuleB r}
    (hV : WeightModuleB.hasDegree r g V) (t : ℤ) :
    (β_ V (sigmaModule r t)).hom ≫ (β_ (sigmaModule r t) V).hom =
      (degreePairing r g t : ℂ) • 𝟙 (V ⊗ sigmaModule r t) := by
  have hs (s : Fin 1 → ℂ) : s = s 0 • (Pi.single 0 1 : Fin 1 → ℂ) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  obtain ⟨h1, h2, h3⟩ := oneDimModule_actions (r := r) (if Even r then t else 2 * t)
  have key (v : V.obj.V) : (β_ (sigmaModule r t) V).hom.hom.1 ((β_ V (sigmaModule r t)).hom.hom.1
      (v ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ))) =
      (degreePairing r g t : ℂ) • (v ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) := by
    have hv : v ∈ ⨆ μ : ℂ, Module.End.eigenspace (V.obj.ρ H) μ := by
      rw [((isWeightModule_iff _).1 V.property).1]
      trivial
    induction hv using Submodule.iSup_induction' with
    | mem μ v hv =>
      rcases eq_or_ne v 0 with rfl | h0
      · simp
      have hg : ((μ : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g :=
        hV μ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, h0⟩)
      have hv := Module.End.mem_eigenspace_iff.1 hv
      rw [WeightModuleB.braiding_hom_tmul_of_F_apply_eq_zero hv h1 h3, map_smul,
        WeightModuleB.braiding_hom_tmul_of_E_apply_eq_zero h1 hv h2, smul_smul, ← CGP.QPow.add,
        ← hg, coe_degreePairing]
      congr 2
      ring
    | zero => simp
    | add v w _ _ hv hw => rw [TensorProduct.add_tmul, map_add, map_add, hv, hw, smul_add]
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun v s => ?_
  rw [hs s, TensorProduct.tmul_smul, map_smul, map_smul]
  exact congrArg (s 0 • ·) (key v)

private theorem qPow_shift (α : ℂ) (t : ℤ) :
    CGP.qPow r ((2 * t : ℤ) * r * (α + r - 1)) = CGP.qPow r (2 * r * t * α) := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  refine Eq.trans ?_ ((congrArg (_ * ·) (Complex.exp_int_mul_two_pi_mul_I (t * (r - 1)))).trans
    (mul_one (CGP.qPow r (2 * r * t * α))))
  rw [CGP.qPow, CGP.qPow, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- For odd `r`, the value at the degree of the typical module with the parameter `α` is
`q ^ (2 r t α)`. -/
theorem degreePairing_of_odd (hr : Odd r) (α : ℂ) (t : ℤ) :
    (degreePairing r (α + r - 1 : ℂ) t : ℂ) = CGP.qPow r (2 * r * t * α) := by
  rw [coe_degreePairing, if_neg (Nat.not_even_iff_odd.2 hr), qPow_shift]

/-- For even `r`, the value `q ^ (2 r t α)` belongs to the double of `t`. -/
theorem degreePairing_of_even (hr : Even r) (α : ℂ) (t : ℤ) :
    (degreePairing r (α + r - 1 : ℂ) (2 * t) : ℂ) = CGP.qPow r (2 * r * t * α) := by
  rw [coe_degreePairing, if_pos hr, qPow_shift]

/-- The modules of degree `1 / 2` see the module `σ`, for every odd `r`: the scalar is `-1`. -/
theorem degreePairing_half (hr : Odd r) : degreePairing r (1 / 2 : ℂ) 1 = -1 := by
  refine Units.ext ?_
  have h0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  rw [coe_degreePairing, if_neg (Nat.not_even_iff_odd.2 hr), Units.val_neg, Units.val_one,
    ← Complex.exp_pi_mul_I, CGP.qPow]
  congr 1
  push_cast
  field_simp

end DegreePairingSanity

end Published3.UnrolledSl2

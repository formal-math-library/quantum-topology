import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.FrobeniusCartan
import Canon.Models.RootDatumSl2

noncomputable section

namespace FrobeniusCartanSanity

open RootPairing RootDatumSl2

/-- The Gram matrix of `SL₂` is `(2)`: `d_α ⟨α, α^∨⟩ = 1 · 2` (not `1`). -/
theorem drinfeldJimboGram_sl2 (i j : Unit) :
    sl2Base.drinfeldJimboGram sl2Symmetriser simpleRootEquiv i j = 2 := by
  simp only [Base.drinfeldJimboGram, Matrix.of_apply, RootPairing.pairing_same, sl2Symmetriser,
    Nat.cast_one, one_mul]

/-- The Gram matrix of `SL₂` through Mathlib's Cartan matrix: `d_α · ⟨α, α^∨⟩ = 1 · 2`. -/
theorem drinfeldJimboGram_eq_cartanMatrix_sl2 :
    sl2Base.drinfeldJimboGram sl2Symmetriser simpleRootEquiv (simpleRootEquiv simpleRoot)
      (simpleRootEquiv simpleRoot) = 2 := by
  rw [sl2Base.drinfeldJimboGram_eq_cartanMatrix, Base.cartanMatrix,
    Base.cartanMatrixIn_apply_same]
  rfl

/-- At `SL₂`, `A_{αα} / 2 = 1 = d_α` (`v_α = v`). -/
theorem drinfeldJimboGram_sl2_div_two :
    sl2Base.drinfeldJimboGram sl2Symmetriser simpleRootEquiv () () / 2 = 1 := by
  rw [(sl2Base.drinfeldJimboGram_diag sl2Symmetriser simpleRootEquiv ()).2]
  rfl

/-- The source's data `P = A = (2)`, `C = 1` meets the dictionary at `SL₂`. -/
theorem isDrinfeldJimboData_sl2 :
    sl2Base.IsDrinfeldJimboData sl2Symmetriser simpleRootEquiv (Matrix.of fun _ _ => 2)
      (Matrix.of fun _ _ => 2) 1 := by
  have h : (Matrix.of fun _ _ => (2 : ℤ) : Matrix Unit Unit ℤ) =
      sl2Base.drinfeldJimboGram sl2Symmetriser simpleRootEquiv := by
    ext i j
    rw [drinfeldJimboGram_sl2, Matrix.of_apply]
  rw [h]
  exact sl2Base.isDrinfeldJimboData_gram sl2Symmetriser simpleRootEquiv

/-- Non-example: `C = (2)` (the torus vector of `K_α` taken as `2 e`, i.e. `K_α` read as `K_α²`)
breaks the dictionary at `SL₂`: `C P = (4) ≠ (2) = A`. -/
theorem not_isDrinfeldJimboData_sl2_two :
    ¬ sl2Base.IsDrinfeldJimboData sl2Symmetriser simpleRootEquiv (Matrix.of fun _ _ => 2)
      (Matrix.of fun _ _ => 2) (Matrix.of fun _ _ => 2) := by
  rintro ⟨-, h⟩
  have h' := congrFun (congrFun h ()) ()
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at h'
  norm_num at h'

/-- Non-example: the Gram matrix normalised with `(α, α) = 1` is not the dictionary's `A`. -/
theorem not_isDrinfeldJimboData_sl2_one :
    ¬ sl2Base.IsDrinfeldJimboData sl2Symmetriser simpleRootEquiv (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) 1 := by
  rintro ⟨h, -⟩
  have h' := congrFun (congrFun h ()) ()
  rw [drinfeldJimboGram_sl2, Matrix.of_apply] at h'
  norm_num at h'

/-- Under the dictionary at `SL₂` (`P = A = (2)`, `C = 1`), the shift exponent of `K_α` at the
weight `α` is `d_α ⟨α, α^∨⟩ = 2 = (C P)_{αα}`. -/
theorem cartanExponent_root_sl2 :
    sl2Base.cartanExponent sl2Symmetriser (sl2.root simpleRoot)
        (Finsupp.single simpleRoot 1) = 2 := by
  rw [isDrinfeldJimboData_sl2.cartanExponent_root]
  simp only [simpleRootEquiv, Equiv.coe_fn_mk, Matrix.one_mul, Matrix.of_apply]

/-- Under the dictionary at `SL₂`, `ζ = 2` in `ℚ`: the Case 2 character at the weight `α` takes
`K_α` to `ζ^{(C P)_{αα}} = 2² = 4`, the scalar of `K_α E_α K_α^{-1} = ζ² E_α`. -/
theorem weightCharacter_root_sl2 :
    sl2Base.weightCharacter sl2Symmetriser (Units.mk0 (2 : ℚ) two_ne_zero) (sl2.root simpleRoot)
        (AddMonoidAlgebra.single (Finsupp.single simpleRoot 1) 1) = 4 := by
  rw [isDrinfeldJimboData_sl2.weightCharacter_root]
  simp only [simpleRootEquiv, Equiv.coe_fn_mk, Matrix.one_mul, Matrix.of_apply,
    Units.val_zpow_eq_zpow_val, Units.val_mk0]
  norm_num

end FrobeniusCartanSanity

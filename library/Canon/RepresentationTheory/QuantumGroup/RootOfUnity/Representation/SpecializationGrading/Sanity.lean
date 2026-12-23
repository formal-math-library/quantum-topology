import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.SpecializationGrading
import Canon.Models.FrobeniusCaseTwoSl2
import Canon.Models.WeightShiftSl2

noncomputable section

namespace SpecializationGradingSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2 FrobeniusCaseTwoSl2

/-- The simple root `α = e_()` of `SL₂` in simple-root coordinates. -/
abbrev alpha : Unit → ℤ := Pi.single () 1

/-- `α ≠ -α` in the root lattice of `SL₂`. -/
theorem alpha_ne_neg : alpha ≠ -alpha := fun h => by
  have := congrFun h ()
  simp only [Pi.neg_apply, Pi.single_eq_same] at this
  omega

/-- `α ≠ 0` in the root lattice of `SL₂`. -/
theorem alpha_ne_zero : alpha ≠ 0 := fun h => by
  have := congrFun h ()
  simp only [Pi.zero_apply, Pi.single_eq_same] at this
  omega

/-- `-α ≠ 0` in the root lattice of `SL₂`. -/
theorem neg_alpha_ne_zero : -alpha ≠ 0 := fun h => alpha_ne_zero (neg_eq_zero.1 h)

/-- At `SL₂`, `(α, α) = 2 > 0`. -/
theorem gram_pos (i : Unit) : 0 < gramSl2 i i := by
  show (0 : ℤ) < 2
  decide

/-- At `SL₂`, `(α, α) = 2` divides `2 (α, α) = 4`. -/
theorem gram_dvd (i j : Unit) : gramSl2 i i ∣ 2 * gramSl2 j i := by
  show (2 : ℤ) ∣ 2 * 2
  decide

/-- The Gram matrix of `SL₂` is symmetric. -/
theorem gram_isSymm : gramSl2.IsSymm := Matrix.IsSymm.ext fun _ _ => rfl

/-- At `SL₂` there is no `j ≠ i`: the condition `(α_i, α_j) ≤ 0` is empty in rank one. -/
theorem gram_neg (i j : Unit) (h : j ≠ i) : gramSl2 i j ≤ 0 :=
  (h (Subsingleton.elim _ _)).elim

/-- The degree of a word: `s_α α = -α` and `s_α s_α α = α` at `SL₂` (a reading that forgets the
reflection would give `α` for the one-letter word). -/
theorem braidDegree_sl2 :
    braidDegree gramSl2 [()] alpha = -alpha ∧ braidDegree gramSl2 [(), ()] alpha = alpha := by
  have h1 : braidDegree gramSl2 [()] alpha = -alpha :=
    simpleReflection_gram_single_self (gram_pos ()).ne'
  refine ⟨h1, ?_⟩
  show simpleReflection gramSl2 gramSl2 1 () (braidDegree gramSl2 [()] alpha) = alpha
  rw [h1, simpleReflection_gram_neg (gram_dvd ()), simpleReflection_gram_single_self
    (gram_pos ()).ne', neg_neg]

/-- `ν ↦ ν_α α` at `SL₂`: the root-lattice element `ν` goes to the weight `2 ν_α` (a reading
that identifies `ℤ^ι` with `X` would give `ν_α`). -/
theorem rootLatticeToWeight_sl2 (ν : Unit → ℤ) :
    sl2Base.rootLatticeToWeight simpleRootEquiv ν = 2 * ν () := by
  show ∑ i, ν i • sl2.root (simpleRootEquiv.symm i) = _
  simp [sl2, simpleRootEquiv, simpleRoot, mul_comm]

end SpecializationGradingSanity

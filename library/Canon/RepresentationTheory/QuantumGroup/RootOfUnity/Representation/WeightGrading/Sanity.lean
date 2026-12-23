import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.WeightGrading
import Canon.Models.FrobeniusCaseTwoSl2
import Canon.Models.WeightShiftSl2
import Canon.Models.EvaluationSl2
import Canon.Models.RegimeSl2
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

noncomputable section

namespace WeightGradingSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2 FrobeniusCaseTwoSl2

/-- The simple root `α = e_()` of `SL₂` in simple-root coordinates. -/
abbrev alpha : Unit → ℤ := Pi.single () 1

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

/-- `ν ↦ ν_α α` at `SL₂`: the root-lattice element `ν` goes to the weight `2 ν_α` (a reading
that identifies `ℤ^ι` with `X` would give `ν_α`). -/
theorem rootLatticeToWeight_sl2 (ν : Unit → ℤ) :
    sl2Base.rootLatticeToWeight simpleRootEquiv ν = 2 * ν () := by
  show ∑ i, ν i • sl2.root (simpleRootEquiv.symm i) = _
  simp [sl2, simpleRootEquiv, simpleRoot, mul_comm]

/-- `rootLatticeToWeight_injective` at `SL₂`: `ν ↦ 2 ν_α` is injective, and `α ↦ 2`. -/
theorem rootLatticeToWeight_injective_sl2 :
    Function.Injective (sl2Base.rootLatticeToWeight simpleRootEquiv) ∧
      sl2Base.rootLatticeToWeight simpleRootEquiv alpha = 2 :=
  ⟨sl2Base.rootLatticeToWeight_injective simpleRootEquiv, by
    rw [rootLatticeToWeight_sl2]
    simp [alpha]⟩

/-- The field `ℚ(ω)`, `ω` a primitive cube root of unity. -/
abbrev Kω : Type := CyclotomicField 3 ℚ

/-- `3 ≠ 0` in `ℚ`, as a local instance of these checks. -/
local instance neZeroThree : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩

/-- `ℚ(ω)` is the third cyclotomic extension of `ℚ`, as a local instance of these checks. -/
local instance cycloThree : IsCyclotomicExtension {3} ℚ Kω :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

/-- `ω`, a primitive cube root of unity, as a unit of `ℚ(ω)`. -/
def omegaUnit : Kωˣ := ((IsCyclotomicExtension.zeta_spec 3 ℚ Kω).isUnit (by norm_num)).unit

/-- The print's regime is met: `ω` is a primitive `p`-th root of unity for `p = 3` (odd, prime to
the entry `2` of the Cartan matrix of `SL₂`); in particular `ω ≠ 1` and `ω³ = 1`. -/
theorem omegaUnit_primitive :
    IsPrimitiveRoot (omegaUnit : Kω) 3 ∧ (omegaUnit : Kω) ≠ 1 ∧ (omegaUnit : Kω) ^ 3 = 1 := by
  have h : IsPrimitiveRoot (omegaUnit : Kω) 3 := by
    rw [omegaUnit, IsUnit.unit_spec]
    exact IsCyclotomicExtension.zeta_spec 3 ℚ Kω
  exact ⟨h, h.ne_one (by norm_num), h.pow_eq_one⟩

/-- The print's regime holds at `k = ℚ(ω)`, `ζ = ω`, `p = 3` (`IsCaseTwoRegime` at `SL₂`):
`3 > 1` is prime to the Cartan entry `2`, `ω` is a primitive cube root of unity, and every element
of `ℚ(ω)` is a rational polynomial in `ω`. -/
theorem regime_omega : sl2Base.IsCaseTwoRegime omegaUnit 3 := by
  refine ⟨by norm_num, fun α β _ => ?_, omegaUnit_primitive.1, fun x => ?_⟩
  · obtain rfl := eq_simpleRoot α
    obtain rfl := eq_simpleRoot β
    rw [sl2_pairing]
    norm_num [simpleRoot]
    exact ⟨1, rfl⟩
  · have htop : Algebra.adjoin ℚ {(omegaUnit : Kω)} = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top omegaUnit_primitive.1
    have hx : x ∈ Algebra.adjoin ℚ {(omegaUnit : Kω)} := by
      rw [htop]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q, hq⟩ := hx
    refine ⟨q, ?_⟩
    rw [← hq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def]
    congr 1

/-- A non-example: the checks over `ℚ` at `ζ = 2` are outside the regime (`2` is not a root of
unity: `2³ = 8 ≠ 1`); a reading that forgets the regime would admit them. -/
theorem not_regime_two : ¬ sl2Base.IsCaseTwoRegime twoUnit 3 := fun h => by
  have h3 := h.2.2.1.pow_eq_one
  norm_num [twoUnit] at h3

end WeightGradingSanity

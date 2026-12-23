import Canon.RepresentationTheory.Lie.IntegralWeight
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace EigenspaceNotationWidening

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Heisenberg algebra: the strictly upper triangular `3 × 3` matrices over `ℚ`, a Lie
subalgebra of `gl₃(ℚ)` under the commutator bracket.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
def heisenberg : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  add_mem' {A B} hA hB i j h := by
    simp only [Matrix.add_apply, hA i j h, hB i j h, add_zero]
  zero_mem' i j _ := rfl
  smul_mem' c A hA i j h := by
    simp only [Matrix.smul_apply, hA i j h, smul_zero]
  lie_mem' {A B} hA hB i j h := by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro k _
      rcases le_total k i with hk | hk
      · rw [hB i k hk, zero_mul]
      · rw [hA k j (h.trans hk), mul_zero]
    · intro k _
      rcases le_total k i with hk | hk
      · rw [hA i k hk, zero_mul]
      · rw [hB k j (h.trans hk), mul_zero]

/-- A product of three strictly upper triangular `3 × 3` matrices is zero.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
theorem heisenberg_mul_mul_eq_zero {A B C : Matrix (Fin 3) (Fin 3) ℚ} (hA : A ∈ heisenberg)
    (hB : B ∈ heisenberg) (hC : C ∈ heisenberg) : A * B * C = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k ≤ i
  · rw [hA i k hki, zero_mul, zero_mul]
  by_cases hlk : l ≤ k
  · rw [hB k l hlk, mul_zero, zero_mul]
  by_cases hjl : j ≤ l
  · rw [hC l j hjl, mul_zero]
  exfalso
  simp only [not_le, Fin.lt_def] at hki hlk hjl
  have := j.isLt
  omega

/-- The Heisenberg algebra is nilpotent: `[L, [L, L]] = 0`.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
instance heisenberg_isNilpotent : LieRing.IsNilpotent heisenberg := by
  have h3 (x y z : heisenberg) : ⁅x, ⁅y, z⁆⁆ = 0 := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc]
    rw [heisenberg_mul_mul_eq_zero x.2 y.2 z.2, heisenberg_mul_mul_eq_zero x.2 z.2 y.2,
      heisenberg_mul_mul_eq_zero y.2 z.2 x.2, heisenberg_mul_mul_eq_zero z.2 y.2 x.2]
    simp
  refine LieModule.IsNilpotent.mk (R := ℚ) (L := heisenberg) heisenberg (k := 2) ?_
  rw [LieModule.lowerCentralSeries_succ, ← LieModule.le_max_triv_iff_bracket_eq_bot,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lie_le_iff]
  intro x _ m _
  rw [LieModule.mem_maxTrivSubmodule]
  exact fun y => h3 y x m

/-- The matrix unit `E₀₁` of the Heisenberg algebra.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
def e01 : heisenberg :=
  ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The matrix unit `E₁₂` of the Heisenberg algebra.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
def e12 : heisenberg :=
  ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

/-- The `(0, 2)` entry of `⁅E₀₁, E₁₂⁆` is `1`.

See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
theorem bracket_e01_e12_apply : (⁅e01, e12⁆ : heisenberg).1 0 2 = 1 := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [e01, e12]

/-- The widening, at the Heisenberg algebra acting on itself: (1) the rendering of `U(λ)`,
`LieModule.genWeightSpace`, at the zero function is the whole module, which is not zero, so `0`
underlies a `LieModule.Weight`; (2) the Lie algebra is not abelian (`⁅E₀₁, E₁₂⁆ ≠ 0`),
while the source's `h` is a Cartan subalgebra of a semisimple `g`, hence abelian.
See more: milicic-localization-book, §2, p. 44, prose, unnumbered (pdf p. 48).
Catalogue: rt-not-generalized-eigenspace-notation-u. -/
theorem genWeightSpace_heisenberg_zero :
    LieModule.genWeightSpace heisenberg (0 : heisenberg → ℚ) = ⊤ ∧
      (∃ χ : LieModule.Weight ℚ heisenberg heisenberg, (χ : heisenberg → ℚ) = 0) ∧
      ¬ IsLieAbelian heisenberg := by
  have htop : LieModule.genWeightSpace heisenberg (0 : heisenberg → ℚ) = ⊤ :=
    LieModule.zero_genWeightSpace_eq_top_of_nilpotent' heisenberg
  have hne : e01 ≠ 0 := fun h => by
    have := congrArg (fun x : heisenberg => x.1 0 1) h
    simp [e01] at this
  refine ⟨htop, ⟨⟨0, ?_⟩, rfl⟩, ?_⟩
  · rw [htop]
    intro h
    have : e01 ∈ (⊥ : LieSubmodule ℚ heisenberg heisenberg) := h ▸ LieSubmodule.mem_top e01
    exact hne ((LieSubmodule.mem_bot e01).1 this)
  · intro h
    have h0 : ⁅e01, e12⁆ = 0 := h.trivial e01 e12
    have := bracket_e01_e12_apply
    rw [h0] at this
    simp at this

end EigenspaceNotationWidening

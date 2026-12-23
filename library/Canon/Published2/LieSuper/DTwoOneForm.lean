/-
The invariant bilinear form of the exceptional Lie superalgebra D(2,1;α).
-/
import Canon.LieSuper.Classical

/-!
# The invariant bilinear form of `D(2,1;α)`

The Lie superalgebra `D(2,1;α)` has the even part `sl(2) × sl(2) × sl(2)` and the odd part
`k² ⊗ k² ⊗ k²`. Its invariant form is a combination of the trace forms on the even part, and the
product of the three symplectic forms on the odd part.

## Main definitions

* `Published2.LieSuper.dTwoOneForm σ₁ σ₂ σ₃`: this form for the bracket with the parameters `σ₁`,
  `σ₂`, `σ₃`.
-/

namespace Published2.LieSuper

open LieSuperalgebraB Matrix

variable {K : Type*} [Field K]

/-- The **invariant form** that belongs to the bracket with the nonzero parameters `σ₁`, `σ₂`, `σ₃`
on `sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)`: on the `p`-th copy of `sl(2)` it is the trace form
divided by `σ_p`, and on the tensors it is `-2 ω ⊗ ω ⊗ ω`, where `ω` is the symplectic form of the
plane. It is written here on the larger space `gl(2) × gl(2) × gl(2) × (k² ⊗ k² ⊗ k²)`.

For the parameters `1 + α`, `-1`, `-α` this is an invariant form of `D(2,1;α)`.

See more: lieberum-vassiliev-not-from-semisimple p.4
Convention: invariant forms are unique up to a factor; here the diagonal matrices `H_p` with the entries `1`, `-1` have the square lengths `2 / (1 + α)`, `-2` and `-2 / α`. -/
noncomputable def dTwoOneForm (σ₁ σ₂ σ₃ : K) : LinearMap.BilinForm K (DTwoOneSpace K) :=
  LinearMap.mk₂ K
    (fun X Y => Matrix.trace (X.1.1 * Y.1.1) / σ₁ + Matrix.trace (X.1.2.1 * Y.1.2.1) / σ₂ +
      Matrix.trace (X.1.2.2 * Y.1.2.2) / σ₃ -
      2 * ∑ i, ∑ i', symplecticTwo K i i' * contractFirst X.2 Y.2 i i')
    (fun X X' Y => by
      simp only [Prod.fst_add, Prod.snd_add, trace_add, contractFirst, of_apply,
        Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c X Y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, trace_smul, contractFirst, of_apply,
        Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun X Y Y' => by
      simp only [Prod.fst_add, Prod.snd_add, trace_add, contractFirst, of_apply,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c X Y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, trace_smul, contractFirst, of_apply,
        Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc, ← Finset.mul_sum]
      ring)

end Published2.LieSuper

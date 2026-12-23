/-
The Lie subalgebra of `L ⊕ L` attached to a classical r-matrix.
-/
import Canon.Published.Lie.ModifiedYangBaxter
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Subalgebra

/-!
# The subalgebra of a classical r-matrix

Let `R` be a solution of the modified classical Yang–Baxter equation with constant `1` on a Lie
algebra `L` in which one can divide by `2`. The operators `R₊ = ½ (R + 1)` and `R₋ = ½ (R - 1)`
satisfy `R₊ - R₋ = 1`, and the pairs `(R₊ x, R₋ x)` form a Lie subalgebra of `L ⊕ L`. It is a
complement of the diagonal: this is the factorisation `x = R₊ x - R₋ x`.

## Main definitions

* `Published.Lie.rPlus`, `Published.Lie.rMinus`: the operators `R₊` and `R₋`.
* `Published.Lie.rMatrixSubalgebra`: the subalgebra of the pairs `(R₊ x, R₋ x)`.
-/

namespace Published.Lie

variable {K L : Type*} [CommRing K] [Invertible (2 : K)] [LieRing L] [LieAlgebra K L]

/-- The operator `R₊ = ½ (R + 1)` of a classical r-matrix `R`. -/
def rPlus (R : L →ₗ[K] L) : L →ₗ[K] L :=
  ⅟(2 : K) • (R + LinearMap.id)

/-- The operator `R₋ = ½ (R - 1)` of a classical r-matrix `R`. -/
def rMinus (R : L →ₗ[K] L) : L →ₗ[K] L :=
  ⅟(2 : K) • (R - LinearMap.id)

variable {B : LinearMap.BilinForm K L} {R : L →ₗ[K] L}

/-- The operators `R₊` and `R₋` of a solution carry the second bracket, half of
`⁅R x, y⁆ + ⁅x, R y⁆`, to the bracket of `L`. -/
theorem lie_rPlus_and_lie_rMinus (hR : IsModifiedYangBaxter B 1 R) (x y : L) :
    ⁅rPlus R x, rPlus R y⁆ = rPlus R (⅟(2 : K) • (⁅R x, y⁆ + ⁅x, R y⁆)) ∧
      ⁅rMinus R x, rMinus R y⁆ = rMinus R (⅟(2 : K) • (⁅R x, y⁆ + ⁅x, R y⁆)) := by
  have h : ⁅R x, R y⁆ = R ⁅R x, y⁆ + R ⁅x, R y⁆ - ⁅x, y⁆ := by
    rw [sub_eq_add_neg, ← map_add, ← sub_eq_iff_eq_add', hR.yangBaxter x y, one_smul]
  constructor <;>
  · simp only [rPlus, rMinus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, smul_lie, lie_smul, add_lie, lie_add, sub_lie, lie_sub, map_smul, map_add,
      h]
    module

variable (R) in
/-- The Lie subalgebra of `L ⊕ L` attached to a **classical r-matrix** `R`, a solution of the
modified classical Yang–Baxter equation with constant `1`: the image of
`x ↦ (R₊ x, R₋ x)`, where `R₊ = ½ (R + 1)` and `R₋ = ½ (R - 1)`. It does not depend on the form `B`
for which `R` is skew-symmetric; `B = 0` is allowed and puts no condition on `R`.

Original citation: Semenov-Tian-Shansky, What is a classical r-matrix?.
See more: standard notion (Semenov-Tian-Shansky, Integrable Systems and Factorization Problems,
arXiv:nlin/0209057, §4, (4.5) and Proposition 4.3 (after Semenov-Tian-Shansky, 1983); Sevostyanov, A
proof of De Concini–Kac–Procesi conjecture I, arXiv:1303.2001)
-/
def rMatrixSubalgebra (hR : IsModifiedYangBaxter B 1 R) : LieSubalgebra K (L × L) where
  toSubmodule := LinearMap.range ((rPlus R).prod (rMinus R))
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨⅟(2 : K) • (⁅R x, y⁆ + ⁅x, R y⁆), ?_⟩
    simp only [LinearMap.prod_apply, Function.prod, LieAlgebra.Prod.bracket_apply,
      lie_rPlus_and_lie_rMinus hR x y]

end Published.Lie

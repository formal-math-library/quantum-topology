/-
The spin representation of the orthogonal Lie algebra and the pairing of two spinors.
-/
import Canon.Lemmas.Links2.Algebra.GammaMatrices
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The spin representation of `so(n)`

The gamma matrices are operators `γ i` on a vector space `S`, the space of spinors, one for each of
the `n` coordinates, with `γ i * γ i = -1` and `γ i * γ j = - γ j * γ i` for `i ≠ j`.  They make `S`
a representation of the Lie algebra `so(n)` of skew-symmetric matrices, and a bilinear form on `S`
gives a pairing of two spinors with values in `so(n)`.

## Main definitions

* `Published2.SpinRepresentation.representation γ hγ`: the action of `so(n)` on spinors.
* `Published2.SpinRepresentation.pairing γ B`: the pairing of two spinors with values in `so(n)`.
-/

universe u v w

namespace Published2.SpinRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Type u} [Field K] {S : Type v} [AddCommGroup S] [Module K S]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The spin representation of the orthogonal Lie algebra `so(n)` of skew-symmetric matrices on a
space `S` of spinors with gamma matrices `γ i`, that is operators which satisfy the Clifford
relations `γ i γ j + γ j γ i = -2 δ i j`.  A skew-symmetric matrix `X` acts on the spinors by
`-¼ ∑ X i j γ i γ j`.

See more: standard textbooks
Convention: the gamma matrices have square `-1`, which gives the sign in front of the sum; the space of spinors need not be irreducible over the gamma matrices. -/
noncomputable def representation [NeZero (2 : K)] (γ : ι → Module.End K S)
    (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then -2 else 0) :
    LieAlgebra.Orthogonal.so ι K →ₗ⁅K⁆ Module.End K S where
  toFun X := (-4⁻¹ : K) • ∑ i, ∑ j, X.1 i j • (γ i * γ j)
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← add_smul]
    rfl
  map_smul' c X := by
    rw [RingHom.id_apply, smul_comm, Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
    rfl
  map_lie' {X Y} := by
    have h4 : (4 : K) ≠ 0 := by
      have h : (4 : K) = 2 * 2 := by norm_num
      exact h ▸ mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)
    rw [smul_lie, lie_smul, GammaMatrices.sum_lie_sum hγ
      ((LieAlgebra.Orthogonal.mem_so ι K _).mp X.2) Y.1, smul_smul (-4⁻¹ : K) (-4)]
    rw [neg_mul_neg, inv_mul_cancel₀ h4, one_smul]
    rfl

/-- The pairing of two spinors `s` and `t` with values in the orthogonal Lie algebra `so(n)`, for
gamma matrices `γ i` and a bilinear form `B` on the space of spinors: the skew-symmetric matrix with
entries `B ((γ j γ i - γ i γ j) s) t`.  For the eight-dimensional spinors of `so(7)` this is the
component in `so(7)` of the bracket of two odd elements of the exceptional Lie superalgebra `F(4)`.

See more: standard textbooks
Convention: such a pairing is fixed up to a factor; here the trace of X times the pairing of s and t is -8 B(X s, t), where the skew-symmetric matrix X acts on s by the spin representation. -/
def pairing (γ : ι → Module.End K S) (B : LinearMap.BilinForm K S) :
    S →ₗ[K] S →ₗ[K] LieAlgebra.Orthogonal.so ι K :=
  LinearMap.mk₂ K
    (fun s t => ⟨Matrix.of fun i j => B ((γ j * γ i - γ i * γ j) s) t,
      (LieAlgebra.Orthogonal.mem_so ι K _).mpr (by ext i j; simp)⟩)
    (fun s s' t => by ext i j; simp [add_sub_add_comm])
    (fun c s t => by ext i j; simp)
    (fun s t t' => by ext i j; simp [add_sub_add_comm])
    (fun c s t => by ext i j; simp)

end Published2.SpinRepresentation

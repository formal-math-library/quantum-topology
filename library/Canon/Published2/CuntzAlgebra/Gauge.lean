/-
The gauge actions on the Cuntz algebras and their spectral subspaces.
-/
import Canon.Published2.CuntzAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Gauge actions on the Cuntz algebras

Real weights `w i` of the letters give a one-parameter group of automorphisms of the Cuntz algebra,
which multiplies the generator `s i` by `exp (i t w i)` at the time `t`. The elements that it
multiplies by `exp (i t k)` are the spectral subspace of degree `k`. For weights that are all one
this is the gauge action of the circle.

## Main definitions

* `Published2.CuntzAlgebra.gaugeAction w t`: the gauge action with the weights `w`.
* `Published2.CuntzAlgebra.spectralSubspace w k`: its spectral subspace of degree `k`.
* `Published2.monomialSpan R v w k`: the span of the monomials of degree `k` in a family `v`.
-/

noncomputable section

universe u

namespace Published2

/-- The span of the **monomials of degree `k`** in a family of elements `v i` of a `*`-algebra, for
weights `w i` of the letters `i`: the monomials are the products `v μ * star (v ν)` for two words
`μ`, `ν`, where `v μ` is the product of the `v i` along `μ`, and the degree is the difference of the
weights of `μ` and `ν`. For the generators of the Cuntz algebra its closure is the spectral subspace
of degree `k` of the gauge action with the weights `w`.

Original citation: Evans, On O_n.
See more: standard notion (Conti, Hong, Szymański, Endomorphisms of the Cuntz algebras, arXiv:1102.4875 (after
Evans, 1980))
Convention: for any family in a `*`-algebra over any ring, with weights and degrees in any abelian group. -/
def monomialSpan (R : Type*) {ι A G : Type*} [Semiring R] [Semiring A] [Module R A] [StarRing A]
    [AddCommGroup G] (v : ι → A) (w : ι → G) (k : G) : Submodule R A :=
  Submodule.span R {x | ∃ μ ν : List ι, (μ.map w).sum - (ν.map w).sum = k ∧
    x = (μ.map v).prod * star (ν.map v).prod}

namespace CuntzAlgebra

variable {ι : Type u} [Fintype ι]

/-- The generators of the Cuntz algebra multiplied by complex numbers of modulus one are a Cuntz
family. -/
theorem isCuntzFamily_smul_gen (z : ι → Circle) :
    IsCuntzFamily fun i => (z i : ℂ) • (gen i : CuntzAlgebra ι) := by
  have h (i : ι) : star (z i : ℂ) * z i = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  refine .of_isometry (fun i => ?_) ?_
  · rw [star_smul, smul_mul_smul_comm, h, one_smul, isCuntzFamily_gen.star_mul_self]
  · simp only [star_smul, smul_mul_smul_comm, mul_comm _ (star _), h, one_smul]
    exact isCuntzFamily_gen.sum_mul_star

/-- The **gauge action** on the Cuntz algebra with the real weights `w i`, also called a quasi-free
action: at the time `t` it is the automorphism that sends the generator `s i` to
`exp (i t w i) • s i`.

Original citation: Evans, On O_n.
See more: standard notion (Katsura, The ideal structures of crossed products of Cuntz algebras by quasi-free
actions of abelian groups, arXiv:math/0108047, Definition 2.1 (after Evans, 1980)) -/
def gaugeAction (w : ι → ℝ) (t : ℝ) : CuntzAlgebra ι →⋆ₐ[ℂ] CuntzAlgebra ι :=
  lift (isCuntzFamily_smul_gen fun i => Circle.exp (t * w i))

/-- The **spectral subspace** of degree `k` of the gauge action with the weights `w` on the Cuntz
algebra: the elements that are multiplied by `exp (i t k)` at every time `t`.

Original citation: Evans, On O_n.
See more: standard notion (Conti, Hong, Szymański, Endomorphisms of the Cuntz algebras, arXiv:1102.4875 (after
Evans, 1980)) -/
def spectralSubspace (w : ι → ℝ) (k : ℝ) : Submodule ℂ (CuntzAlgebra ι) where
  carrier := {x | ∀ t : ℝ, gaugeAction w t x = (Circle.exp (t * k) : ℂ) • x}
  zero_mem' t := by rw [map_zero, smul_zero]
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

end CuntzAlgebra

end Published2

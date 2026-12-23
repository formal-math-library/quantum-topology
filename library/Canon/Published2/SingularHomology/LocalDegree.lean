/-
The local degree, or winding number, of a singular chain of Euclidean space about a point.
-/
import Canon.Lemmas.Links2.SingularHomology.SimplexAround

/-!
# The local degree of a chain at a point

A singular `n`-chain of `ℝⁿ` whose boundary misses the point `a` is a cycle of `ℝⁿ` relative to
the complement of `a`. The relative homology group `H_n(ℝⁿ, ℝⁿ ∖ a)` is infinite cyclic, and the
standard orientation of `ℝⁿ` singles out one of its two generators, the class of a positively
oriented simplex around `a`. The local degree of the chain at `a` is the multiple of this generator
which it represents.

## Main definitions

* `Published2.SingularHomology.localDegree a`: the local degree at `a`.
-/

noncomputable section

namespace Published2.SingularHomology

variable {n : ℕ}

/-- The **local degree** at the point `a` of `ℝⁿ`, also called the winding number about `a`, of a
singular `n`-chain `z` of `ℝⁿ` with integer coefficients whose boundary misses `a`: the integer
`d` such that `z` has the class `d • [σ]` in `H_n(ℝⁿ, ℝⁿ ∖ a)`, for a positively oriented affine
simplex `σ` around `a`. In other words `z - d • σ` is a boundary up to a chain of `ℝⁿ ∖ a`. There
is exactly one such integer, and it is additive in `z`.

See more: standard textbooks
Convention: the generator is fixed by the standard orientation of `ℝⁿ`: the simplex with vertices `v_0, …, v_n` is positive when `v_1 - v_0, …, v_n - v_0` is a positively oriented basis. -/
def localDegree (a : EuclideanSpace ℝ (Fin n)) :
    relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n →+ ℤ :=
  AddMonoidHom.mk' (fun z => (existsUnique_sub_zsmul_simplexAround_mem a z).choose) fun z w => by
    refine (existsUnique_sub_zsmul_simplexAround_mem a (z + w)).unique
      (existsUnique_sub_zsmul_simplexAround_mem a (z + w)).choose_spec.1 ?_
    convert Submodule.add_mem _ (existsUnique_sub_zsmul_simplexAround_mem a z).choose_spec.1
      (existsUnique_sub_zsmul_simplexAround_mem a w).choose_spec.1 using 1
    rw [Submodule.coe_add]
    module

end Published2.SingularHomology

end

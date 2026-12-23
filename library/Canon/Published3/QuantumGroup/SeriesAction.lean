/-
The action of an infinite series of tensors on a tensor product of modules.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The action of a series with coefficients in `U ⊗ U'`

The quasi-R-matrix of a quantum group `U` is an infinite sum `Θ = ∑ Θ_ν` with `Θ_ν` in `U ⊗ U`.  On
a vector of a tensor product `V ⊗ W` of suitable modules only finitely many `Θ_ν` do not vanish, so
that `Θ` acts on `V ⊗ W` by a finite sum on each vector.

## Main definitions

* `Published3.seriesAction ρ σ hΘ`: the operator on `V ⊗ W` by which `∑ Θ_ν` acts.
-/

namespace Published3

open TensorProduct

variable {R : Type*} [CommRing R] {U U' : Type*} [Ring U] [Algebra R U] [Ring U'] [Algebra R U']
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The operator on `V ⊗ W` by which a series `∑ Θ_ν` with terms in `U ⊗ U'` acts, for
representations `ρ` of `U` on `V` and `σ` of `U'` on `W`, when each vector of `V ⊗ W` is killed by
all but finitely many `Θ_ν`: it sends `t` to the finite sum of the `Θ_ν t`.

See more: balagovic-kolb-universal-k-matrix p.17
Convention: for any two algebras, any representations and any family of terms; the source has the quasi-R-matrix of a quantum group and integrable modules, where only finitely many terms act on a vector. -/
noncomputable def seriesAction {ι : Type*} (ρ : U →ₐ[R] Module.End R V)
    (σ : U' →ₐ[R] Module.End R W) {Θ : ι → U ⊗[R] U'}
    (hΘ : ∀ t : V ⊗[R] W, {ν | Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (Θ ν)) t ≠ 0}.Finite) : Module.End R (V ⊗[R] W) where
  toFun t := ∑ᶠ ν, Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
    (Algebra.TensorProduct.map ρ σ (Θ ν)) t
  map_add' s t := by
    simp only [map_add]
    exact finsum_add_distrib (hΘ s) (hΘ t)
  map_smul' c t := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (hΘ t)).symm

end Published3

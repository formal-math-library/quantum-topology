/-
The comultiplication of an inclusion of algebras of finite index.
-/
import Canon.Lemmas.Links3.Subfactor.InclusionTensor

/-!
# The comultiplication of an inclusion

Let `N` be a subalgebra of an algebra `M` with a conditional expectation of `M` onto `N` that has
finite dual bases, as for a subfactor of finite index.  The dual bases give a comultiplication on
`M`, in the category of `N`-`N`-bimodules.

## Main definitions

* `Published3.Subfactor.inclusionComul`: the comultiplication, from `M` to `M ⊗_N M`.
-/

namespace Published3.Subfactor

open CategoryTheory MonoidalCategory MulOpposite TensorProduct _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

variable {N : Subalgebra k M} {ι : Type*} [Fintype ι] {E : M →ₗ[k] N} {b c : ι → M}

/-- The **comultiplication** of an inclusion `N ⊆ M` of algebras of finite index: the map of
`N`-`N`-bimodules from `M` to `M ⊗_N M` that sends `m` to `∑ i, (m * b i) ⊗ c i`, where `b` and `c`
are dual bases for a linear map `E` from `M` to `N`, such as a conditional expectation.  So it
multiplies the Frobenius element `∑ i, b i ⊗ c i` by `m`.

See more: muger-subfactors-categories-i p.39
See more: standard notion (L. Kadison, New Examples of Frobenius Extensions, 1999)
See more: muger-subfactors-categories-i p.4
Convention: `b` and `c` are dual bases when `∑ i, b i * E (c i * m) = m = ∑ i, E (m * b i) * c i` for all `m`. -/
noncomputable def inclusionComul (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m)
    (hc : ∀ m, ∑ i, (E (m * b i) : M) * c i = m) :
    inclusionBimodule N ⟶ inclusionBimodule N ⊗ inclusionBimodule N :=
  bimodTensor.homOfPure (A := N) (B := N) (X := (inclusionBimodule N).toModuleCat)
    (Z := (inclusionBimodule N ⊗ inclusionBimodule N).toModuleCat)
    (AddMonoidHom.mk'
      (fun x => ∑ i, inclusionTmul N ((inclusionBimodule.equiv N).symm x * b i) (c i))
      (fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [inclusionTmul, map_add, add_mul]
        exact bimodTensor.add_tmul _ _ _))
    (fun a d x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [inclusionBimodule.equiv_symm_smul, Finset.smul_sum]
      simp only [smul_inclusionTmul, ← mul_assoc]
      exact (sum_inclusionTmul_eq hb hc _ _).symm)

end Published3.Subfactor

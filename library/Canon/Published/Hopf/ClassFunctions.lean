import Canon.Hopf.Dual
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.Antipode

/-!
# Class functions on a Hopf algebra

On a Hopf algebra `A` with antipode `S` the linear forms that are invariant under the adjoint action
are the forms `f` with `f (x y) = f (y S²(x))`. On the group algebra of a group they are the class
functions. For two such forms the product `x ↦ ∑ f x₁ * g x₂` has the same property, so that they
are a subalgebra of the dual algebra of `A`.

## Main definitions

* `Published.Hopf.classFunctions R A`: the algebra of class functions on `A`.
-/

namespace Published.Hopf

open Coalgebra HopfAlgebra TensorProduct

variable (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The algebra of *class functions* on a Hopf algebra `A`: the subalgebra of the dual algebra of
`A` that consists of the linear forms that are invariant under the adjoint action.

See more: shimizu-non-degeneracy-conditions p.20 ; sawin-roots-of-unity p.13
Convention: the scalars are any commutative semiring and `A` need not be finite. -/
def classFunctions : Subalgebra R (_root_.Hopf.Dual R A) where
  carrier := {f | _root_.Hopf.IsAdInvariant R (_root_.Hopf.Dual.linearEquiv R A f)}
  mul_mem' := by
    intro f g hf hg
    have hf' := (_root_.Hopf.map_adjoint_eq_counit_smul_iff _).1 hf
    have hg' := (_root_.Hopf.map_adjoint_eq_counit_smul_iff _).1 hg
    refine (_root_.Hopf.map_adjoint_eq_counit_smul_iff _).2 fun x y => ?_
    have h1 : comul (antipode R (antipode R x)) =
        ∑ i ∈ (ℛ R x).index, antipode R (antipode R ((ℛ R x).left i)) ⊗ₜ[R]
          antipode R (antipode R ((ℛ R x).right i)) :=
      _root_.Hopf.comul_antipode_eq_sum _ _ _
        (_root_.Hopf.comul_antipode_eq_sum _ _ _ (ℛ R x).eq.symm)
    change LinearMap.mul' R R (TensorProduct.map (_root_.Hopf.Dual.linearEquiv R A f)
        (_root_.Hopf.Dual.linearEquiv R A g) (comul (x * y))) =
      LinearMap.mul' R R (TensorProduct.map (_root_.Hopf.Dual.linearEquiv R A f)
        (_root_.Hopf.Dual.linearEquiv R A g) (comul (y * antipode R (antipode R x))))
    rw [Bialgebra.comul_mul, Bialgebra.comul_mul, h1, ← (ℛ R x).eq, ← (ℛ R y).eq,
      Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg₂ (· * ·) (hf' _ _) (hg' _ _)
  add_mem' hf hg := _root_.Hopf.IsAdInvariant.add hf hg
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact _root_.Hopf.IsAdInvariant.smul _root_.Hopf.isAdInvariant_counit c

end Published.Hopf

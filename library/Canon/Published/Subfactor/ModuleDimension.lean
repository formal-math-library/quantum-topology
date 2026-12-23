/-
The dimension of a finitely generated projective module over a ring with a trace.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The dimension of a module over a ring with a trace

A finitely generated projective module `V` over a ring `N` is the range of an idempotent matrix with
entries in `N`. If `N` has a trace `τ`, the sum of the values of `τ` on the diagonal of this matrix
depends on `V` alone and is the dimension of `V` over `N`. For an inclusion of factors of type II₁
of finite index, the dimension of the larger factor over the smaller one is the index.

* `Published.Subfactor.moduleDimension` is this dimension.
-/

noncomputable section

namespace Published.Subfactor

variable {N A : Type*} [Ring N] [AddCommGroup A]

/-- The *dimension* of a finitely generated projective left module `V` over a ring `N` with a trace
`τ`, an additive map with `τ (a * b) = τ (b * a)`. The module is isomorphic to the range of an
idempotent matrix `p` over `N`, which acts on the rows of a free module of finite rank, and the
dimension is `∑ i, τ (p i i)`, the sum of the traces of the diagonal entries. It does not depend on
the choice of `p`.

See more: jones-morrison-snyder-index-5 p.2 -/
def moduleDimension (τ : N →+ A) (_ : ∀ a b, τ (a * b) = τ (b * a)) (V : Type*) [AddCommGroup V]
    [Module N V] [Module.Finite N V] [Module.Projective N V] : A :=
  let h := Module.Finite.exists_comp_eq_id_of_projective N V
  let p : Matrix (Fin h.choose) (Fin h.choose) N :=
    LinearMap.toMatrixRight' (h.choose_spec.choose_spec.choose ∘ₗ h.choose_spec.choose)
  ∑ i, τ (p i i)

end Published.Subfactor

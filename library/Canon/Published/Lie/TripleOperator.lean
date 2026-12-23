import Canon.Algebra.Lie.BelavinDrinfeld.Constant
import Canon.Published.Lie.TensorOperator

/-!
# The operators of a Belavin–Drinfeld triple

The constant r-matrices of a Belavin–Drinfeld triple are tensors in `g ⊗ g`. The invariant form of
the Lie algebra `g` turns them into endomorphisms of `g`, the operators of the triple.

## Main definitions

* `Published.Lie.IsTripleOperator b T f`: the endomorphism `f` of `g` is an operator of the
  triple `T`.
-/

open TensorProduct Module LieAlgebra LieAlgebra.BelavinDrinfeld

namespace Published.Lie

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {B : LinearMap.BilinForm K g} {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H g]

/-- An endomorphism `f` of a split semisimple Lie algebra `g` is an **operator of a
Belavin–Drinfeld triple** `T` when it is the operator of one of the constant r-matrices
`r = ∑ aᵢ ⊗ bᵢ` that belong to the triple: `f x = ∑ B(aᵢ, x) bᵢ` for the invariant form `B`. The
r-matrix is built from root vectors that are adapted to `T` and a Cartan part that is compatible
with `T`.

See more: Schiffmann, On classification of dynamical r-matrices, arXiv:q-alg/9706017, §2 (after Belavin
and Drinfeld, 1982)
Convention: the form is evaluated on the first factor of the r-matrix, so that `r = (1 ⊗ f)(Ω)` for the Casimir tensor `Ω` of `B`; the usual `B` is invariant, symmetric and nondegenerate. -/
def IsTripleOperator (b : (IsKilling.rootSystem H).Base)
    (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (f : Module.End K g) : Prop :=
  ∃ (e : Dual K H → g) (r₀ : H ⊗[K] H), IsAdapted b T e ∧ IsCompatibleCartanPart T r₀ ∧
    f = tensorOperator B (constantRMatrix b T e r₀)

end Published.Lie

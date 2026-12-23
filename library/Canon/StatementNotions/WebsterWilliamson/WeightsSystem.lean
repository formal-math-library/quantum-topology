import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmoothSpace
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem
import Canon.StatementNotions.WebsterWilliamson.PointwiseWeights
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.Dual

/-!
# The weights of complexes

A complex on a quotient stack has weights at most `v`, if the pointwise weights of its cohomology
sheaves satisfy a bound. Weights at least `v` mean that the dual complex has weights at most `-v`.

## Main definitions

* `WebsterWilliamson.Weil.HasWeightLE v K`, `WebsterWilliamson.Weil.HasWeightGE v K`: the weights of
  the complex `K` are at most `v`, or at least `v`.
* `WebsterWilliamson.Weil.IsPure v K`: the complex `K` is pure of weight `v`.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` has weights at most `v`: the pointwise weights of its cohomology sheaf in degree
`j` are at most `v + j`.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
See more: bbd-faisceaux-pervers p.127 -/
def HasWeightLE {S : QuotientStack k} [S.IsAlgebraic] (v : ℤ) :
    ObjectProperty (RationalComplex S F E) :=
  HasLattice fun L ↦ ∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L) (Set.Iic (v + j))

variable {S : QuotientStack k} [S.IsAlgebraic]

/-- The complex `K` has weights at least `v`: its dual has weights at most `-v`. On a smooth stack
of dimension `d` the dual is `RHom(K, Λ)` for the constant sheaf `Λ`, shifted by `2 * d` and twisted
by `d`. So the pointwise weights of the cohomology sheaf of `RHom(K, Λ)` in degree `j` are at most
`-v + j`.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
See more: bbd-faisceaux-pervers p.128
Convention: the stack is smooth, as that of a closed braid is, so that the dualising complex is the constant sheaf up to a shift and a twist, which together do not change weights. The dual complex is not formed, only the cohomology sheaves of `RHom(K, Λ)`. -/
@[nolint unusedArguments]
def HasWeightGE [Fact S.HasSmoothSpace] (v : ℤ) : ObjectProperty (RationalComplex S F E) :=
  HasLattice fun L ↦ ∀ j,
    HasPointwiseWeights ((dualHomology S F _ ℓ j).obj (.op L)) (Set.Iic (-v + j))

/-- The complex `K` is pure of weight `v`: it has weights at most `v` and at least `v`.

See more: webster-williamson-geometric-construction-colored p.10 -/
def IsPure [Fact S.HasSmoothSpace] (v : ℤ) : ObjectProperty (RationalComplex S F E) :=
  HasWeightLE v ⊓ HasWeightGE v

end WebsterWilliamson.Weil

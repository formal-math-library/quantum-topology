import Canon.StatementNotions.WebsterWilliamson.Adic.DualComplex
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.PointwiseWeights

/-!
# The weights of complexes

A complex on a quotient stack has weights at most `v`, if the pointwise weights of its cohomology
sheaves satisfy a bound. Weights at least `v` mean that the dual complex has weights at most `-v`.

## Main definitions

* `WebsterWilliamson.Adic.HasWeightLE v K`, `WebsterWilliamson.Adic.HasWeightGE v K`: the weights of
  the complex `K` are at most `v`, or at least `v`.
* `WebsterWilliamson.Adic.IsPure v K`: the complex `K` is pure of weight `v`.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] (v : ℤ)

/-- The complex `K` has weights at most `v`: the pointwise weights of its cohomology sheaf in degree
`j` are at most `v + j`. The weights are read off a lattice, but they do not depend on it. By
`WebsterWilliamson.Adic.hasWeightLE_iff_hasFiniteFiltration`, the condition is that of the source:
the cohomology sheaf of `K` in degree `j` has a finite filtration whose quotients are pointwise pure
of weights at most `v + j`.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
See more: bbd-faisceaux-pervers p.127 -/
def HasWeightLE : ObjectProperty (RationalComplex S F E) :=
  HasLattice fun L ↦ ∀ j,
    HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L).obj (Set.Iic (v + j))

/-- The complex `K` has weights at least `v`: its Verdier dual has weights at most `-v`. This is
tested on the charts of the stack, the smooth maps `x` to the stack from closed subschemes of smooth
affine schemes. Let `M` be such a scheme, of dimension `d`, and `i` the inclusion. The Verdier dual
of `i_* x^* K` is the complex `RHom(i_* x^* K, Λ)` for the constant sheaf `Λ`, shifted by `2 * d` and
twisted by `d`. The shift and the twist change the weights by `2 * d` and by `-2 * d`. So the
pointwise weights of the cohomology sheaf of `RHom(i_* x^* K, Λ)` in degree `j` are at most
`-v + j`.

All results are about quotients of smooth varieties by groups. There `K` has weights at least `v` if
and only if the dual of the underlying complex on the variety has weights at most `-v`
(`WebsterWilliamson.Adic.hasWeightGE_iff_hasWeightLE_dual_forgetGroup`). On a closed subscheme of a
smooth affine scheme, singular or not, the Verdier dual for this one embedding decides
(`WebsterWilliamson.Adic.hasWeightGE_ofLattice_iff_identityPoint`), and in general all charts give
the same (`WebsterWilliamson.Adic.Weights.Sanity.hasWeightGE_iff_verdierDual`).

The dualising complex isn't constructed. On singular varieties, that the formula on charts gives the
source's Verdier dual is a standard fact, which isn't proved here.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
See more: bbd-faisceaux-pervers p.128
Convention: the Verdier dual is formed on the charts `x` of the stack, as closed subschemes of smooth affine schemes with the inclusion `i`. The dualising complex of such a scheme is the constant sheaf, shifted and twisted, which together do not change weights. -/
def HasWeightGE : ObjectProperty (RationalComplex S F E) :=
  HasLattice fun L ↦ ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
    (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ), HasPointwiseWeights
      ((homologyFunctor _ j).obj ((chartDual F E hx).obj (.op L))).obj (Set.Iic (-v + j))

/-- The complex `K` is pure of weight `v`: it has weights at most `v` and at least `v`.

See more: webster-williamson-geometric-construction-colored p.10 -/
def IsPure : ObjectProperty (RationalComplex S F E) :=
  HasWeightLE v ⊓ HasWeightGE v

end WebsterWilliamson.Adic

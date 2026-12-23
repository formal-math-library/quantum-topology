import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.Charts.Strata
import Canon.StatementNotions.WebsterWilliamson.PerverseStrata
import Canon.StatementNotions.WebsterWilliamson.PointwiseWeights

/-!
# Perverse complexes and weights on the stack of a closed braid

The space of a closed braid is decomposed into strata, products of orbits of parabolic groups. For a
complex that is constructible along the strata, the degrees of its cohomology on the strata decide
whether it is perverse. Its weights are those of the Frobenius automorphisms of its stalks.

## Main definitions

* `WebsterWilliamson.Charts.IsPerverse K`: the complex `K` is perverse.
* `WebsterWilliamson.Charts.IsPure v K`: the complex `K` is pure of weight `v`.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` is perverse, and constructible along the partition of the space of the closed
braid into the orbits of the parabolic groups: on every stratum its cohomology sheaves are locally
constant, and for every stratum of dimension `d` with the inclusion `i` the cohomology sheaves of
`i^* K` vanish in the degrees above `-d`, and those of `i^! K` vanish in the degrees below `-d`. The
dimension is that in the space, not in its quotient: a complex on the quotient is perverse, if it is
perverse on the space. -/
def IsPerverse : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ Weil.IsConstructibleAlongStrata ((toSystem _ F _).mapDerivedPlus.obj L) ∧
    ∀ (J : Finset (Fin w.length)) (d : ℕ), stratumDim k J = d →
      (stratumPart J false L).IsLE (-d) ∧ (stratumPart J true L).IsGE (-d)

variable (v : ℤ)

/-- The complex `K` has weights at most `v`: the pointwise weights of its cohomology sheaf in degree
`j` are at most `v + j`. -/
def HasWeightLE : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ ∀ j, HasPointwiseWeights
    ((Plus.homologyFunctor _ j).obj ((toSystem _ F _).mapDerivedPlus.obj L)) (Set.Iic (v + j))

/-- The complex `K` has weights at least `v`: every nonempty closed substack has a nonempty open
part where, for the inclusion `i` of the substack, the pointwise weights of the cohomology sheaf of
`i^! K` in degree `j` are at least `v + j`. -/
def HasWeightGE : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ ∀ U : QuotientStack.OpenPart (braidStack w k), U.1 ≠ ⊤ →
    ∃ V : QuotientStack.OpenPart (braidStack w k), ¬ V.1 ≤ U.1 ∧ ∀ j, HasPointwiseWeights
      ((Weil.closedPart F _ U true ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F _ U ⋙
        Weil.restriction F V _).obj ((toSystem _ F _).mapDerivedPlus.obj L)) (Set.Ici (v + j))

/-- The complex `K` is pure of weight `v`: it has weights at most `v` and at least `v`. -/
def IsPure : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasWeightLE v ⊓ HasWeightGE v

end WebsterWilliamson.Charts

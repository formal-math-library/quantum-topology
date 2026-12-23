import Canon.Lemmas.StatementNotions.WebsterWilliamson.BraidConstructible
import Canon.StatementNotions.WebsterWilliamson.Charts.HalfTwist
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex

/-!
# The sheaf of a closed braid on the charts

## Main definitions

* `WebsterWilliamson.Charts.braidSheaf`: the sheaf of Webster and Williamson for the closure of a
  braid word.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack

/-- The sheaf `F_L` of the closure `L` of a braid word. It is the exterior product over the
crossings of the complexes `j_* E⟨1⟩` for the generators and `j_! E⟨1⟩` for the inverse generators,
where `j` is the inclusion of the open cell of the crossing, and `⟨1⟩` is the shift by one with the
half twist, for the fixed square root `r` of the number of elements of the finite field. -/
def braidSheaf {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
    [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E k) : RationalComplex (braidStack w k) F E :=
  (ofLattice _ _ _).obj ⟨(List.finRange w.length).foldr
    (fun a ↦ (twistShift _ F r 1 ⋙
      extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : IntegerRing E)}))) 1 ∅)),
    constructibleComplex_foldr_unitShift w F ℓ _ _⟩

end WebsterWilliamson.Charts

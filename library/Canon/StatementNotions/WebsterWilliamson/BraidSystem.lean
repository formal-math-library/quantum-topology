import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidComplex
import Canon.StatementNotions.WebsterWilliamson.HalfTwist

/-!
# The sheaf of a closed braid

## Main definitions

* `WebsterWilliamson.Weil.braidSheaf`: the sheaf of Webster and Williamson for the closure of a
  braid word.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

/-- The sheaf `F_L` of the closure `L` of a braid word. It is the exterior product over the
crossings of the complexes `j_* E⟨1⟩` for the generators and `j_! E⟨1⟩` for the inverse generators,
where `j` is the inclusion of the open cell of the crossing, and `⟨1⟩` is the shift by one with the
half twist, for the fixed square root `r` of the number of elements of the finite field.

See more: webster-williamson-geometric-construction-colored p.15
See more: webster-williamson-geometric-construction-colored p.16
Convention: the exterior product with the complex of a crossing is formed by the extension from the open cell of the crossing, and the functors `⟨1⟩` of the `m` crossings are applied together, as `⟨m⟩`. All strands have the colour one, and the letters with the sign `true` are the crossings with `j_*`. -/
def braidSheaf {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
    [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E k) : RationalComplex (braidStack w k) F E :=
  (twistShift _ F r w.length).obj ((ofLattice _ F E).obj ⟨(List.finRange w.length).foldr
    (fun a ↦ ((restriction F (braidStack.openCell w k a) _).mapDerivedPlus ⋙
      extension F _ _ (w.get a).2).obj)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSystem _ F
      (1 : Aut (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (Ideal.span {(ℓ : IntegerRing E)})))))),
    latticeComplex_foldr w F _⟩)

end WebsterWilliamson.Weil

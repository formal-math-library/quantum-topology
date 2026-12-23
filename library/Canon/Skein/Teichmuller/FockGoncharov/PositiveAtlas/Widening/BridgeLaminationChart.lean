import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates.Injective

noncomputable section

namespace PositiveAtlasLaminationChart

open AlgebraicGeometry

/-- For a positive atlas `A`, a chart `α` and an ordered group `R`, the chart map
`x ↦ pointOfCoordinates α x` is a left inverse of the tropical coordinates of `α`: a point of
`X(R^t)` is the point built from its own coordinates.
See more: fock-goncharov-moduli-local-systems, p. 19, unnumbered.
Catalogue: qt-def-lamination-space-fock-goncharov-tropicalization. -/
theorem pointOfCoordinates_tropicalCoordinates {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (α : A.Index) (l : A.laminationSpace R) :
    A.pointOfCoordinates α (A.tropicalCoordinates α l) = l :=
  A.tropicalCoordinates_injective α (A.tropicalCoordinates_pointOfCoordinates α _)

/-- For every positive atlas `A` of rank `n` on an irreducible scheme, every chart `α` and
every additive group `R` whose linear order is compatible with addition, the chart map
`Rⁿ → X(R^t)`, `x ↦ pointOfCoordinates α x`, is a bijection.
See more: fock-goncharov-moduli-local-systems, p. 19, unnumbered.
Catalogue: qt-def-lamination-space-fock-goncharov-tropicalization. -/
theorem pointOfCoordinates_bijective {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (α : A.Index) :
    Function.Bijective (A.pointOfCoordinates (R := R) α) :=
  ⟨Function.LeftInverse.injective (A.tropicalCoordinates_pointOfCoordinates α),
    fun l => ⟨A.tropicalCoordinates α l, pointOfCoordinates_tropicalCoordinates A α l⟩⟩

end PositiveAtlasLaminationChart

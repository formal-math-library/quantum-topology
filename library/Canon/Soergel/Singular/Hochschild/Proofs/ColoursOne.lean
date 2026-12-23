import Canon.Soergel.Singular.Hochschild.Statements
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DiagramFiltrations

/-!
# The uncoloured geometric invariant: proof

With all colours one the geometric invariant of Webster and Williamson is Khovanov's triply graded
homology.
-/

namespace Soergel.Singular

open WebsterWilliamson in
/-- **The uncoloured geometric invariant is triply graded homology.**

Route: a weight filtration of the sheaf of a closed braid comes from its complex of graded pieces,
`WebsterWilliamson.exists_spectralObject_weightPieces`, over purity for the closed strata,
`WebsterWilliamson.hasPurity`; that the choice of the filtration does not matter (the uniqueness of
the weight filtration, by Beilinson, Bernstein and Deligne) is
`FurtherNotions.WebsterWilliamson.nonempty_iso_of_isFiltration`; the equivariant cohomology of the
strata (the theorem of Bernstein and Lunts) is `WebsterWilliamson.linearStack.exists_values`; the
maps of the complex of a crossing are `WebsterWilliamson.exists_linearStack_equiv`; that the closed
braid has the Hochschild homology of the bimodules, term by term, is
`StatementNotions.WebsterWilliamson.Edge.nonempty_cubeHomology_equiv_tripleHomology`. Departures: the
graded pieces are written down and shown to be pure
(`FurtherNotions.WebsterWilliamson.exists_weightPieces_iso`), so that the function–sheaf dictionary and
Gabber's theorem on semisimplicity are not needed; all crossings are treated at once on one quotient
stack (`WebsterWilliamson.exists_vertex_iso`, `WebsterWilliamson.isMapsEquiv_braidStack`), which is
isomorphic to the stack of the diagram
(`FurtherNotions.WebsterWilliamson.isIsomorphism_closedBraidMap`), so that convolution, the tensor
product formula, equivariant formality and the equivalence of the equivariant derived category of a
point with differential graded bimodules are not needed; the calculations are made with compatible
sheaves on charts, which have an equivalent derived category
(`WebsterWilliamson.exists_rationalComplex_equivalence`). -/
theorem colouredHomology_one_equiv_tripleHomology_proved {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] [IsAlgClosure Fq F] (ℓ : ℕ)
    [Fact ℓ.Prime] [NeZero (ℓ : Fq)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E Fq) :
    Nonempty (Adic.WeightFiltration (Adic.diagramSheaf F (uncolouredClosure w) r)) ∧
      ∀ (W : Adic.WeightFiltration (Adic.diagramSheaf F (uncolouredClosure w) r)) (j k l : ℤ),
        Nonempty (W.page 2 j k l one_le_two ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          tripleHomology (rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-k)
            (j + k - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  ⟨FurtherNotions.WebsterWilliamson.exists_isPerverse_diagramSheaf.elim fun W h ↦ ⟨⟨W, h⟩⟩,
    fun W ↦ FurtherNotions.WebsterWilliamson.nonempty_page_diagramSheaf_equiv W.isPerverse⟩

end Soergel.Singular

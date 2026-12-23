import Canon.Aarhus.SurgeryPairing

/-!
# The wheeled Kontsevich integral

The Kontsevich integral of a framed knot is a series of Jacobi diagrams on a circle. The inverse of
the symmetrization map carries it to a series of open diagrams, and the inverse of the wheeling
operator is applied to the result. Since the composite of the two maps is multiplicative, the
wheeled integral of a connected sum is, up to the value of the unknot, the disjoint union of the
wheeled integrals.

## Main definition

* `Published2.WheeledKontsevich.wheeledIntegral K`: the wheeled Kontsevich integral of a framed
  knot.
-/

noncomputable section

namespace Published2.WheeledKontsevich

open Jacobi
open scoped Manifold

/-- The **wheeled Kontsevich integral** `Ω̂⁻¹ σ Z(K)` of a framed knot `K` in `ℝ³`.

* `Z(K)` is the Kontsevich integral of the framed knot.
* `σ` is the inverse of the symmetrization map. It carries `Z(K)` to a series of open diagrams.
* `Ω̂⁻¹` is the diagrammatic differential operator of the inverse `exp (-∑ b_{2n} ω_{2n})` of the
  wheels element.

So it is the series of open diagrams that the wheeling operator `Ω̂` takes to `σ Z(K)`.

See more: bar-natan-lawrence-rational-surgery-formula p.46
Convention: a knot, the link with one component, whose framing is an integer; `σ Z` is `Ω` at the unknot with framing zero; components without legs are kept, so the wheeled value of this unknot is `⟨Ω, Ω⟩⁻¹ Ω`; complex coefficients. -/
def wheeledIntegral (K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    FullOpenSpace.Completed ℂ :=
  FullOpenSpace.completedDiffOp ℂ ⟨GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ),
      FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
    (GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
      (FullOpenSpace.ofOpenAlgHom_mem_degreePart ℂ)
      ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
        (completedSymmetrization_bijective ℂ)).symm
          (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral K))))

end Published2.WheeledKontsevich

end

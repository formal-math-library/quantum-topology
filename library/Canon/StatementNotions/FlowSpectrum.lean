/-
The Khovanov spectrum of Lipshitz and Sarkar.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Khovanov.LadybugLeft
import Canon.StatementNotions.FlowFraming

/-!
# The Khovanov spectrum of a framed flow category

Lipshitz and Sarkar build the Khovanov spectrum of an oriented link diagram from a flow category.
Its objects are the Khovanov generators of the diagram, and its spaces of morphisms cover those of
the cube flow category. A framing of the cube flow category gives an immersion of the Khovanov flow
category with a frame, which is perturbed to a framed embedding; then the construction of Cohen,
Jones and Segal makes a space from it. Lawson, Lipshitz and Sarkar show that the Khovanov flow
category is the flow category of the Khovanov functor to the Burnside category. It depends on the
ladybug matching, for which there are two choices, the right pair and the left pair.

* `StatementNotions.IsFlowSpectrum D o J X`: the formal suspension `X` is a Khovanov spectrum of the
  oriented diagram `(D, o)` for the set `J` of quantum gradings.
* `StatementNotions.IsFlowSpectrumLeft D o J X`: the same with the ladybug matching of the left pair.
-/

namespace StatementNotions

/-- The formal suspension `X` of a pointed space is a **Khovanov spectrum** of Lipshitz and Sarkar
of the oriented diagram `(D, o)`, for the set `J` of quantum gradings: a spectrum `X^j_Kh` for
`J = {j}`, and a spectrum `X_Kh` for the set `J` of all integers.

The flow category of a Khovanov functor `F` is isomorphic, over the cube flow category, to the one
that Lipshitz and Sarkar make from their moduli spaces of resolution configurations, and up to
stable equivalence its framed realisations are theirs
(`StatementNotions.exists_isFlowSpectrum_iff_moduli`). These moduli spaces exist
(`StatementNotions.exists_isModuli`). All conditions are written out in
`StatementNotions.exists_isFlowSpectrum_iff_cover`.

The objects of the flow category are the Khovanov generators with quantum grading in `J`. A
realisation `Y`, framed by way of the cube flow category, has one cell for every generator, of the
dimension of its vertex in the cube. Then `X` is `Y`, desuspended once for every negative crossing,
so that the dimension of a cell is the homological grading of its generator.

Convention: the Khovanov flow category is taken as the flow category of the Khovanov functor to the Burnside category, as in Example 4.21 of Lawson, Lipshitz and Sarkar; a spectrum is a pointed space with an integer; framing, perturbation and embedding are choices, so the spectra of a diagram form a class.

See more: lipshitz-sarkar-khovanov-homotopy-type p.39
See more: lawson-lipshitz-sarkar-burnside p.32 -/
def IsFlowSpectrum (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) : Prop :=
  ∃ F Y, KhovanovB.IsBurnsideFunctor D o J F ∧ IsFlowRealization F Y ∧
    X = Y.suspend (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))

/-- The formal suspension `X` of a pointed space is a **Khovanov spectrum made with the left pair**
of the oriented diagram `(D, o)`, for the set `J` of quantum gradings. The construction is that of
`StatementNotions.IsFlowSpectrum`, for the Khovanov flow category with the ladybug matching of the
left pair in the place of that of the right pair. Up to stable equivalence these are the framed
realisations of the covers of the cube flow category with the points, intervals and faces of the
source, for the left pair (`StatementNotions.exists_isFlowSpectrumLeft_iff_cover`). They are also the
Khovanov spectra of the diagram turned over (`StatementNotions.isFlowSpectrumLeft_iff_turnOver`).

Convention: the Khovanov flow category is taken as the flow category of the Khovanov functor to the Burnside category, as in Example 4.21 of Lawson, Lipshitz and Sarkar; a spectrum is a pointed space with an integer; framing, perturbation and embedding are choices, so the spectra of a diagram form a class.

See more: lipshitz-sarkar-khovanov-homotopy-type p.55
See more: lipshitz-sarkar-khovanov-homotopy-type p.41 -/
def IsFlowSpectrumLeft (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (X : Topology.FormalSuspension.{0}) : Prop :=
  ∃ F Y, KhovanovB.IsBurnsideFunctorLeft D o J F ∧ IsFlowRealization F Y ∧
    X = Y.suspend (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))

end StatementNotions

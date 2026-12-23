/-
Mod 2 Khovanov homology of links and Conway mutation: proof.
-/
import Canon.Lemmas.StandardForms.EvenMutation.Homology
import Canon.StandardForms.EvenMutation.Statements

/-!
# Proof of the mutation invariance of mod 2 Khovanov homology for links

The invariance of odd Khovanov homology, read over a ring in which `2 = 0`.
-/

open scoped Manifold

namespace StandardForms.EvenMutation

/-- **Mutation invariance of mod 2 Khovanov homology**, proved.

Route: the corollary is the theorem on odd homology read modulo 2
(`StandardForms.EvenMutation.nonempty_linearEquiv_of_isMutant`): a mutant is isotopic to a turned
pair in space (`Knot.Link.IsMutant.exists_turnedPair`), whose codes differ by turning a disc with
equal signs (`Knot.TurnedPair.exists_codes`); their odd complexes are isomorphic, homology does not
depend on the diagram, and odd and even homology agree where `2 = 0`
(`Knot.TurnedPair.nonempty_evenHomologyEquiv`).  Departure: the kernels of the arrows are compared
through the colours of the regions (`KhovanovOdd.nonempty_homologyEquiv_of_arrowKernel`) in place
of linking matrices. -/
theorem nonempty_homology_linearEquiv_of_isMutant_proved {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.IsMutant L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') (i j : ℤ) :
    Nonempty (KhovanovB.homology (ZMod 2) D o i j ≃ₗ[ZMod 2]
      KhovanovB.homology (ZMod 2) D' o' i j) :=
  nonempty_linearEquiv_of_isMutant (ZMod 2) (by decide) h hD hD' i j

end StandardForms.EvenMutation

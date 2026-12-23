/-
The multicurve basis theorem for the skein module of a marked surface: proof.
-/
import Canon.Skein.DiagramSkein.Statements
import Canon.Lemmas.SurfaceDiagram.Bracket

/-!
# The multicurve basis theorem: proof

The isotopy classes of multicurves of a marked surface form a basis of its Kauffman bracket
skein module.
-/

open scoped Manifold ContDiff

namespace Skein

/-- The multicurve basis theorem: for a marked surface `(F, B)`, a commutative ring `R` and a
unit `A` of `R`, the classes of the multicurves, one for each isotopy class, form a basis of the
Kauffman bracket skein module of `(F, B)`.

Route: the published sketch has two halves.  Spanning, by resolving all crossings and removing
the contractible loops: the Kauffman relation `LoopSkein.mk_eq_of_isKauffmanTriple` applied at a
crossing given by `SurfaceDiagram.exists_isKauffmanTriple`, by induction on the number of
crossings, and the loop relation `LoopSkein.mk_eq_pow_smul_strip`.  Linear independence, for
which the sketch cites the confluence theory of Sikora and Westbury: the cited result is
replaced by `TripleRecursion.exists_stateSum`, which builds the Kauffman state sum as a function
on diagrams that satisfies both relations and is the identity on multicurves; it gives a linear
map from the skein module to the free module on the classes of multicurves, inverse to the map
sending a class to its skein class (`exists_basis_loopSkein`).  Departure: confluence is not
quoted but proved, in the form of the hypotheses `SurfaceDiagram.tripleRecursion_axioms` of the
recursion: smoothings at two crossings commute
(`SurfaceDiagram.IsKauffmanTriple.exists_commute`), the smoothings at one crossing do not depend
on the chart up to isotopy (`SurfaceDiagram.IsCrossingChart.isotopic_of_isSurgery`), and
smoothings commute with isotopies and with the removal of a trivial loop
(`SurfaceDiagram.IsKauffmanTriple.exists_of_isotopic`,
`SurfaceDiagram.IsKauffmanTriple.exists_of_isLoopRemovalOf`).  The argument never uses what a
trivial loop is, only that the property is invariant under isotopy: it is written for the module
`LoopSkein` in which the loops removed are singled out by such a property, and
`exists_basis_multicurveClass` is the case of the contractible simple closed curves, the skein
module of the statement.  Of the structure of a marked surface the proof uses only that the
marked points lie on the boundary: that the surface is oriented and second countable and that
the marked points are finitely many is not used. -/
theorem multicurveClass_basis_diagramSkeinModule_proved
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Module.Basis (MulticurveClass B) R (DiagramSkeinModule R A B),
      ∀ (c : MulticurveClass B) (D : SurfaceDiagram B), D ∈ c →
        b c = DiagramSkeinModule.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A S.subset_boundary
  refine ⟨b, fun c D hD => ?_⟩
  obtain ⟨hD', rfl⟩ := MulticurveClass.exists_of_eq_of_mem hD
  exact hb D hD'

end Skein

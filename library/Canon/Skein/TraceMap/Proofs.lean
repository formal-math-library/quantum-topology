/-
Proof: the trace map of a thickened surface at `A = -1` is bijective.
-/
import Canon.Skein.TraceMap.Statements
import Canon.Lemmas.Skein.CharacterRing.TraceMapBijective

/-!
# The trace map of a thickened surface is bijective: proof

The statement of `Canon.Skein.TraceMap.Statements` is proved from the isomorphism of Bullock,
Przytycki and Sikora for surfaces and the density of the unitary representations
(`Skein.bijective_traceMap_thickenedSurface_of_compact`).

## Main result

* `Skein.bijective_traceMap_thickenedSurface_proved`: the trace map of a thickened compact
  surface is bijective, for `SL₂(ℂ)` and for `SU(2)`.
-/

open scoped Manifold ContDiff

namespace Skein

set_option linter.unusedVariables false in
/-- **The skein module at `A = -1` and trace functions** (Charles–Marché, Theorem 1.2); proved.
Let `S` be a compact connected oriented surface and `π` the fundamental group of the thickened
surface `S × ℝ`.  For `G = SL₂(ℂ)` and for `G = SU(2)`, the trace map from the Kauffman bracket
skein module of the thickened surface over `ℂ` at `A = -1` to the algebra `T(π, G)` generated
by the trace functions on the representations of `π` in `G` is bijective.

Route: Charles and Marché obtain the theorem as a corollary of two results: their Theorem 1.1
(the trace functions of the multicurves form a basis of `T(π, G)`; the linear independence is
their Theorem 5.3), and the fact that the multicurves form a basis of the skein module of the
thickened surface, a consequence of Reidemeister's theorem.  Departure: neither basis is used
here.  The theorem is deduced from the isomorphism of Bullock, Przytycki and Sikora for
surfaces and from the density of the unitary representations, which the source states after
its Theorem 1.1 as a consequence of that theorem: restriction maps
`T(π, SL₂(ℂ))` bijectively onto `T(π, SU(2))`.  The parts are put together in
`Skein.bijective_traceMap_thickenedSurface_of_compact`.
(1) The trace map is onto for both groups, as for every 3-manifold: every element of the
fundamental group is represented by the core of a framed knot, and the trace functions span
`T(π, G)`: `Skein.SkeinModule.traceMap_surjective`.
(2) It is one to one for `SL₂(ℂ)`: through the projection of `S × ℝ` onto `S` it agrees on
links with the isomorphism of the skein algebra onto the ring of invariant functions on the
representations of `π₁(S, x)` (`Skein.exists_algEquiv_invariantRing_of_isReduced`, for which
the character ring of a surface group is reduced,
`Surface.isReduced_groupSkeinAlgebra_fundamentalGroup`):
`Skein.injective_traceMap_thickenedSurface`.
(3) The trace map of `SU(2)` is that of `SL₂(ℂ)` followed by the restriction of functions to
the unitary representations (`Skein.SkeinModule.traceMap_su2_eq_unitaryRestriction`), and this
restriction is one to one on `T(π, SL₂(ℂ))`
(`Skein.injOn_unitaryRestriction_traceAlgebra_thickenedSurface`).  The fundamental group of `S`
is a retract of the fundamental group of a closed oriented surface
(`Surface.exists_retract_surfaceRelator`), and the property passes to retracts
(`CharacterVariety.injOn_unitaryRestriction_traceAlgebra_of_retract`).  For the closed surface
of genus at most one the group is commutative
(`CharacterVariety.injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_le_one`).  In genus
at least two
(`CharacterVariety.injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_two_le`) a trace
function is a combination of traces of words in the matrices of the generators.  A chart of a
handle `(A, B)` of the relation, defined on tuples of matrices of `SL₂(ℂ)`, has among its
values, up to multiples of `A` and of `B`, every representation whose handle does not commute
(`CharacterVariety.exists_handleChart_eq`), and at unitary tuples its values are unitary
representations up to multiples of `A` and of `B`
(`CharacterVariety.exists_unitary_handleChart_eq`).  The words are sorted by the parities of
their numbers of letters `A` and `B`, since a change of sign of `A` or of `B` keeps the unitary
representations (`CharacterVariety.sum_filter_trace_listMatrix_eq_zero_of_unitary`); for words
of the same parities the combination of traces at the chart, multiplied by powers of the
determinants of `A` and `B`, is holomorphic along families of tuples and vanishes at the
unitary tuples, hence at all tuples by the density of the unitary tuples
(`CharacterVariety.mem_unitaryClosure`).  So a trace function vanishing at the unitary
representations vanishes at the representations with a handle that does not commute
(`CharacterVariety.sum_trace_listMatrix_eq_zero_of_not_commute`); and these representations
meet every component of the variety of representations, whose equations are a reduced complete
intersection (`CharacterVariety.eval_eq_zero_of_forall_not_commute`).  Irreducibility of the
variety of representations is not used.
The hypothesis on the Euler characteristic is not used: the proof covers the disc, the annulus
and the closed surfaces of genus at most one as well. -/
theorem bijective_traceMap_thickenedSurface_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hχ : AlgebraicTopology.eulerCharacteristic S < 0)
    (o : Manifold.Orientation J S) (x : S) :
    Function.Bijective
        (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
          (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))) ∧
      Function.Bijective
        (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype) :=
  bijective_traceMap_thickenedSurface_of_compact hE o x

end Skein

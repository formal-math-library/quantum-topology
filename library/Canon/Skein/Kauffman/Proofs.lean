/-
The Kauffman skein module of the 3-sphere and the Kauffman polynomial: proof.
-/
import Canon.Skein.Kauffman.Statements
import Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations

/-!
# The Kauffman skein module of the 3-sphere: proof

Kauffman's theorem on the Kauffman skein module of the 3-sphere is proved by diagrams of framed
links of `ℝ³`: the Kauffman polynomial is defined through codes of regular projections, the
skein relation reduces every framed link to trivial ones, and a curl on a band reduces the
trivial links to the trivial knot, so that the skein and framing relations remove a trivial
component from every nonempty link.
-/

open scoped Manifold

namespace Skein

-- The statement takes the `C¹` structure of the sphere from its analytic structure, through the
-- `C³` and the `C²` structure.  The lemma files imported here bring further ways to it, by the
-- least smoothness needed for vector fields; these are given low priority, so that the statement
-- below is the same term as in its own file.
attribute [local instance 10] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1

/-- Kauffman's theorem on the Kauffman skein module of the 3-sphere (Theorem IX.10.2(i) of the
handbook): a trivial component can be removed from every framed link, the module is free of rank
one on the class of the empty link, the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹`
times that of the empty link, and the class of a nonempty framed link is its Kauffman polynomial
times the class of a trivial framed knot.

Route: the handbook states the theorem without proof and attributes it to Kauffman; the argument
behind it has two halves, the existence of the Kauffman polynomial of framed links and the
reduction of every link to trivial ones by the skein relation, and the proof here follows it.
Both halves are proved in `ℝ³` with its standard orientation and carried to the 3-sphere, which
is `ℝ³` and one point, off which framed links and their isotopies are pushed
(`Skein.exists_isKauffmanPolynomial_sphere_of_euclidean`,
`Skein.KauffmanLinkModule.mkQ_mem_span_empty_sphere_of_euclidean`); the algebra which derives
the last three assertions from the two halves is
`Skein.KauffmanSkeinModule.free_of_isKauffmanPolynomial`, and all is assembled in
`Skein.KauffmanSkeinModule.kauffman_sphere`.
Existence (`Skein.KauffmanSphere.exists_isKauffmanPolynomial_euclidean`) is Kauffman's construction:
the value of a nonempty framed link is `a ^ (f - s) * Λ P` for a code `P` of a regular projection of
its cores (`Skein.KauffmanSphere.exists_isCode`), with `f` the total framing, `s` the sum of the
signs of the crossings of a component with itself and `Λ` Kauffman's invariant of regular isotopy of
diagrams, which exists and which a new circle multiplies by `(a + a⁻¹) x⁻¹ - 1`
(`Skein.KauffmanSphere.exists_isKauffmanLambda_addLoop`); the value does not depend on the code and
is an isotopy invariant (`Skein.KauffmanSphere.kauffman_eq_of_isCode`,
`Skein.FramedLink.IsotopicB.kauffman_eq`, by Reidemeister's theorem,
`Diagram.PD.IsDiagramOf.planarChain`); a twist of the framing keeps the codes and raises the framing
by one (`Skein.KauffmanSphere.IsFramingTwist.isCode`,
`Skein.KauffmanSphere.IsFramingTwist.framing_eq`); a trivial component adds a circle to the code and
keeps the framing (`Skein.KauffmanSphere.IsTrivialUnion.isCode_addLoop`,
`Skein.IsTrivialUnion.framing_eq`); and the four links of a Kauffman quadruple have codes which
differ at one crossing, with the same difference of framing and self-writhe
(`Skein.KauffmanSphere.exists_isCode_of_isKauffmanQuadruple`: the quadruple is moved to a standard
position by `Skein.KauffmanSphere.exists_isStandardCrossing_of_isKauffmanQuadruple`, where the bands
of the three other links are `Skein.KauffmanSphere.exists_bands_of_crossingChange` and
`Skein.KauffmanSphere.exists_bands_of_smoothing`, their codes are
`Skein.KauffmanSphere.exists_presents_crossingChange` and
`Skein.KauffmanSphere.exists_presents_resolve_of_column`, and the framing is read off the diagram by
`Skein.KauffmanSphere.framing_sub_selfWrithe_eq_bbTwist`).
Spanning (`Skein.KauffmanSphere.mkQ_mem_span_empty_euclidean`) is the induction of the skein
theory of diagrams, on the number of crossings of a plane diagram of the cores
(`Diagram.PD.exists_isDiagramOf_link`) and on the number of crossings at which it differs from a
diagram of a trivial link on the same curves (`Diagram.PlaneDiagram.exists_isDiagramOf_unlink`,
`Diagram.PD.IsMarking.exists_crossingChange`): such a crossing is the crossing of a Kauffman
quadruple whose two smoothings have fewer crossings
(`Skein.KauffmanSphere.exists_isKauffmanQuadruple_of_isMarking`), and a framed link whose cores
form a trivial link is a multiple of the empty link by the relations of the framing and of the
trivial component (`Skein.KauffmanSphere.mkQ_mem_span_of_isotopic_unlink`).
The first assertion (`Skein.KauffmanSkeinModule.trivialComponentRelations_eq_bot_sphere`) is
proved in the module of the skein and framing relations.  There the classes of the empty link
and of a trivial framed knot span (`Skein.KauffmanLinkModule.mk_mem_span_pair_sphere`, carried
from `Skein.KauffmanSphere.mk_mem_span_pair` in `ℝ³`: the induction of the spanning half, in
which a curl on a band and the two relations take a trivial link with two or more components to
one with a component less, `Skein.KauffmanSphere.mk_annulusLink_add_two_mem`).  So the class of a
nonempty link is its Kauffman polynomial times the class of a trivial framed knot, and since a
new trivial component multiplies the polynomial by `(a + a⁻¹) x⁻¹ - 1`, the two relations remove
a trivial component from a nonempty link
(`Skein.KauffmanLinkModule.mk_trivialUnion_of_mem_span_pair`).  Hence the relations removing a
trivial component are spanned by the one for the empty link, which is the empty-link relation
(`Skein.KauffmanLinkModule.trivialComponentRelations_eq_span_sphere`,
`Skein.KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_sphere`).
Departures: the two halves are stated for the module of the skein and framing relations
(`Skein.KauffmanLinkModule`) divided by the relations removing a trivial component from every
framed link; by the first assertion this quotient is the Kauffman skein module.  The proof holds
for every commutative ring and all units `a`, `x`, so the two hypotheses which fix `a` and `x`
in the ring of Laurent polynomials are not used. -/
theorem kauffmanSkeinModule_sphere_proved
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (_ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (_hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1) :
    KauffmanSkeinModule.trivialComponentRelations o
        (LaurentPolynomial (LaurentPolynomial ℤ)) a x = ⊥ ∧
    (∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (KauffmanSkeinModule o (LaurentPolynomial (LaurentPolynomial ℤ)) a x),
      b 0 = kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅) ∧
    (∀ T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsTrivialKnot o T →
        kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x T =
          (((a : LaurentPolynomial (LaurentPolynomial ℤ)) + ((a⁻¹ : _ˣ) : _) - (x : _)) *
              ((x⁻¹ : _ˣ) : LaurentPolynomial (LaurentPolynomial ℤ))) •
            kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x ∅) ∧
    ∃ F : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        LaurentPolynomial (LaurentPolynomial ℤ),
      IsKauffmanPolynomial o a x F ∧
        ∀ L T : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          L ≠ ∅ → IsTrivialKnot o T →
            kauffmanSkeinModule.toReduced o (LaurentPolynomial (LaurentPolynomial ℤ)) a x L =
              F L • kauffmanSkeinModule.toReduced o
                (LaurentPolynomial (LaurentPolynomial ℤ)) a x T := by
  obtain ⟨h0, h1, h2, F, hF, -, h3⟩ := KauffmanSkeinModule.kauffman_sphere a x o
  exact ⟨h0, h1, h2, F, hF, h3⟩

end Skein

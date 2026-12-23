/-
Invariance of the normalised Kauffman bracket of oriented tangles: proof.
-/
import Canon.Tangle.KauffmanBracket.Statements
import Canon.Lemmas.Tangle.ClosureAssembly

/-!
# Invariance of the normalised Kauffman bracket: proof

The diagrams of two isotopic tangles are not compared by Reidemeister moves.  The isotopy is bent
so that all end points lie on the bottom face of the box, half twists near that face add crossings
at neighbouring end points, and the family is closed up by small arcs below the box: this gives
isotopic links, of which the closed-up codes are diagrams.  The invariance of the unnormalised
Jones polynomial of link diagrams then gives the equality of the normalised brackets of all these
closures, and these determine the normalised brackets of the two codes.
-/

namespace TangleB

namespace PD

/-- **Invariance of the normalised Kauffman bracket** (Khovanov, Proposition 11); proved.  The
oriented codes read off plane diagrams of two oriented `(m, n)`-tangles of one isotopy class have
the same normalised bracket `K(D) = (-1) ^ x(D) * q ^ (2 * x(D) - y(D)) * ⟨D⟩`.

Route: the source gives no proof and names Kauffman, who compares two diagrams by Reidemeister moves
and checks the bracket on each move.  Here this is done for links: Reidemeister's theorem
(`Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`) and the check on each move
(`LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`) give one Jones polynomial for all diagrams
of a link (`LinkPoly.jones_eq_of_isDiagramOf`, `LinkPoly.unnormalizedJones_eq_of_jones_eq`), and the
bracket of a code without end points is read as a Jones polynomial
(`TangleB.RawPD.normalizedBracket_eq_single_invert_unnormalizedJones`).

Departures: Reidemeister's theorem for diagrams of tangles is not used.  Tangles are closed up to
links instead (`TangleB.RawPD.Presents.normalizedBracket_eq_of_isotopic`), by the wirings of their
codes (`TangleB.PD.presents_toRaw`, `TangleB.PD.normalizedBracket_toRaw`), as the codes on the way
are not known to be planar.  Isotopy is an equivalence relation (`TangleB.isotopic_equivalence`).
An isotopy is made vertical near the faces (`TangleB.exists_isCollared_family`) and bent so that all
end points lie on the bottom face (`TangleB.exists_bent_family`), which renames them in the codes
(`TangleB.RawPD.Presents.of_bend`, `TangleB.exists_bent_codes`).  Half twists near this face
exchange neighbouring end points and add crossings (`TangleB.RawPD.Presents.swap_of_isTwistOf`,
`TangleB.exists_twisted_family`) until the end points are sorted (`TangleB.exists_wordPlaces_eq`).
Small arcs below the box close the family up to an isotopy of links
(`TangleB.exists_cupClosure_family`), of which the closed codes are diagrams
(`TangleB.RawPD.Presents.isDiagramOf_closeCups`, `TangleB.closed_codes_of_sorted`).  The brackets of
all these closures determine that of a code (`TangleB.RawPD.normalizedBracket_eq_of_closures`):
every pairing without crossings comes from cups and caps
(`TemperleyLiebB.isDiagram_induction_cups`), and the form that counts closed curves is nondegenerate
on pairings (`StateSum.eq_zero_of_sum_mul_pow_eq_zero`). -/
theorem normalizedBracket_eq_of_isotopic_proved (m n : ℕ) {c : ℕ} (T T' : TangleB (n + m) c)
    (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n)
    (h : Relation.EqvGen TangleB.IsotopicB T T')
    (P P' : PD (2 * n) (2 * m)) (o : P.Orientation) (o' : P'.Orientation)
    (hP : P.Presents o T) (hP' : P'.Presents o' T') :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  have key := RawPD.Presents.normalizedBracket_eq_of_isotopic ((presents_toRaw P o T).2 hP)
    ((presents_toRaw P' o' T').2 hP') hT hT' (isotopic_equivalence.eqvGen_iff.mp h)
  rwa [normalizedBracket_toRaw, normalizedBracket_toRaw] at key

end PD

end TangleB

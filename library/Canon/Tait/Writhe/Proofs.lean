/-
Proof of the Tait conjecture on the crossing number and the writhe of reduced alternating
diagrams.
-/
import Canon.Tait.Writhe.Statements
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Tait.CrossingNumber
import Canon.Lemmas.Tait.Writhe
import Canon.Lemmas.Reidemeister.Assembly

/-!
# The writhe of reduced alternating diagrams: proof

A diagram of a link is a diagram of every link isotopic to it, so the two diagrams are diagrams of
one oriented link, and two diagrams of one oriented link are joined by Reidemeister moves through
planar diagrams.
Along the moves the writhe, the signature of the corner form and the Kauffman bracket change
together; for reduced alternating diagrams the signature and the extreme powers of the bracket
are known, and comparing them leaves no room for a change of the writhe.  The distance between
the extreme powers, together with the number of pieces of the diagram, which the bracket also
determines, gives the number of crossings.
-/

open scoped Manifold

namespace Tait

attribute [local instance 2000] chartedSpaceSelf

/-- Route: the argument of Murasugi, which compares the signature of the link with the extreme
powers of its Jones polynomial, run on diagrams.  The results that the published proof cites, and
the lemmas that stand for them here: Reidemeister's theorem, in the form that two diagrams of one
oriented link are joined by relabellings and oriented moves through planar diagrams,
`Diagram.PD.IsDiagramOf.planarChain`, applied after the diagram of `L'` is read as a diagram of
the isotopic link `L`, `Diagram.PD.IsDiagramOf.of_isotopic`; the behaviour of the Kauffman
bracket under the moves,
`LinkPoly.kauffmanBracket_of_addsCurl_true`, `LinkPoly.kauffmanBracket_of_addsCurl_false`,
`LinkPoly.kauffmanBracket_of_addsBigon`, `LinkPoly.kauffmanBracket_eq_of_isOrientedMove_triangle`
and `LinkPoly.kauffmanBracket_eq_of_iso`; the extreme powers of `A` in the bracket of a reduced
alternating diagram, due to Kauffman, Murasugi and Thistlethwaite,
`LinkPoly.extremes_kauffmanBracket`; the signature of a link as the signature of the Goeritz form
of a diagram corrected by a count of crossings, due to Gordon and Litherland, with its invariance
under the moves, `Goeritz.cornerSig_of_addsCurl`, `Goeritz.cornerSig_of_addsBigon`,
`Goeritz.cornerSig_of_flipsTriangle` and `Goeritz.cornerSig_eq_of_iso`; and the value of the
signature for an alternating diagram, `Goeritz.cornerSig_eq_of_isAlternating`.  They are put
together in `Tait.linked_of_planarChain` and `Tait.Linked.writhe_eq`.
Departures: the signature of the link is not defined; its place is taken by the signature of the
corner form of a diagram, a quadratic form on the functions on the faces that sums weighted
squares over all four corners of every crossing and needs no colouring of the faces, and the
lemmas show that under each move this signature drops by the amount by which the writhe grows,
which is the invariance of the signature of the link in the form used; the Jones polynomial is
replaced by the Kauffman bracket, which a move multiplies by `± A ^ (3 k)` when the writhe grows
by `k`; and the second move is only used between planar diagrams, where it keeps the signature.
The numbers of crossings are compared in `Tait.numCrossings_eq_of_planarChain`, by the argument
of Kauffman, Murasugi and Thistlethwaite: the extreme powers of the bracket of a reduced
alternating diagram with `n` crossings and `p` pieces are `4 n + 4 p` apart,
`Tait.Linked.numCrossings_eq`, and `p` is the same for both diagrams,
`Tait.Linked.numComponents_stateGraph_eq`.  Departure there: the published proofs quote that a
connected alternating diagram is not split; here `p` is read off the bracket, which by
Thistlethwaite's formula `LinkPoly.kauffmanBracket_eq_tuttePolynomial_stateGraph` is `δ ^ p`
times a unit times a value of the Tutte polynomial of the state graph that does not vanish at
the eighth root of unity where `δ` does, `LinkPoly.exists_kauffmanBracket_eq_pow_delta_mul` and
`LinkPoly.eq_of_pow_delta_mul_eq`. -/
theorem writhe_eq_of_isDiagramOf_proved {n : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.IsotopicB L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L') (ha : D.IsAlternating)
    (ha' : D'.IsAlternating) (hr : D.IsReduced) (hr' : D'.IsReduced) :
    D.numCrossings = D'.numCrossings ∧ D.writhe o = D'.writhe o' :=
  have hc := hD.planarChain (hD'.of_isotopic hL.symm)
  ⟨numCrossings_eq_of_planarChain (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) hc ha hr ha' hr',
    writhe_eq_of_planarChain (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) hc ha hr ha' hr'⟩

end Tait

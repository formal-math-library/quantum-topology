/-
The SO(3)-admissible colourings of a triangulation and the summand of the Turaev–Viro state sum.
-/
import Canon.TuraevViro.StateSum

/-!
# The colourings and the summand of the Turaev–Viro state sums

The `SO(3)` state sum of a triangulated 3-manifold at an odd level `r` runs over the admissible
colourings of the edges by even colours.  In the form of Kauffman and Lins, a colouring contributes
to either state sum the product of the weights of the edges and of the tetrahedra, divided by the
product of the weights of the faces.

## Main definitions

* `Published3.so3AdmissibleColourings`: the set `A'_r` of `SO(3)`-admissible colourings.
* `Published3.stateSumTerm`: the summand of a colouring in the state sum.
-/

namespace Published3

open TuraevViro

/-- The set `A'_r` of the `SO(3)`-admissible colourings at the level `r` of the triangulation `T`
by glued tetrahedra: the admissible colourings of its edges all of whose colours are even.  For odd
`r ≥ 3` their colours lie in `I'_r = {0, 2, …, r - 3}`.

See more: detcherry-kalfagianni-yang-tv-volume p.10
Convention: the source takes `r ≥ 3` odd; the same set, the admissible colourings with even colours, is taken for every natural number `r`. -/
noncomputable def so3AdmissibleColourings {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (r : ℕ) : Finset (T.Edge → ℕ) :=
  (T.admissibleColourings r).filter fun c => ∀ e, Even (c e)

/-- The summand of the colouring `c` in the Turaev–Viro state sum of the triangulation `T`, at the
unit `A` of the field `K`: the quotient `∏_e |e|_c ∏_Δ |Δ|_c / ∏_f |f|_c`, with the weight
`|e|_c = (-1)^(c e) [c e + 1]` of an edge `e`, the tetrahedral coefficient `|Δ|_c` of the colours of
the six edges of a tetrahedron `Δ`, and the trihedral (theta) coefficient `|f|_c` of the colours of
the three edges of a face `f`.

See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the quantum integers are taken at `q = A ^ 2`; the source has an admissible colouring and a root of unity `A`, and for other `c` and `A` the same formula is kept, with truncated subtraction, halves rounded down and `x / 0 = 0`. -/
noncomputable def stateSumTerm {K : Type*} [Field K] {M : Type*} [TopologicalSpace M]
    (T : GluedTetrahedra M) (A : Kˣ) (c : T.Edge → ℕ) : K :=
  T.kauffmanLinsWeight A c

end Published3

/-
The sign-change operations on the algebra of chord diagrams on `p` lines.
-/
import Canon.StrandChord.LinesAlgebra
import Canon.Lemmas.StrandChord.TurnLine

/-!
# The sign-change operations `S_i` on chord diagrams on `p` lines

Reversing the orientation of one of the `p` lines turns a chord diagram on the lines into
another one: the end points on that line come in the opposite order.  Taken with the sign `-1` to
the number of these end points, this respects the four-term relations and gives a linear map of
the algebra `A(p)` to itself, the sign-change operation of the line.

## Main definitions

* `StrandChord.signChange R p i`: the operation `S_i` on `A(p)` over `R`.
-/

namespace StrandChord

/-- The sign-change operation **`S_i`** on the algebra `A(p)` of chord diagrams on `p` lines: the
linear map that sends the class of a diagram `D` to `(-1) ^ k` times the class of the diagram
`D` with the line `i` reversed, where `k` is the number of chord end points of `D` on the line
`i`.  The end points on a line lie at the heights `0, …, k - 1`; in the reversed diagram the end
point at the height `h` of the line `i` lies at the height `k - 1 - h` of that line, which is
again oriented upwards, while the other lines, the order of the end points on them, and the
chords, as pairs of end points, are the same.

The formula respects the four-term relations (`ChordAlgebra.turnLine_isFourTermQuad`), so it
gives a map on the classes.

See more: standard textbooks
Convention: the lines are numbered from `0`, so the index is an element of `Fin p`; the coefficients are any commutative ring. -/
noncomputable def signChange (R : Type*) [CommRing R] (p : ℕ) (i : Fin p) :
    LinesAlgebra R p →ₗ[R] LinesAlgebra R p :=
  ChordAlgebra.liftLinear R
    (fun D => (-1 : ℤ) ^ D.count i •
      ChordAlgebra.of R (Fin p) (Diagram.ofRaw (D.chords.image
        (Sym2.map fun z => if z.1 = i then (z.1, D.count i - 1 - z.2) else z))))
    fun _ hT => ChordAlgebra.turnLine_isFourTermQuad R i hT

end StrandChord

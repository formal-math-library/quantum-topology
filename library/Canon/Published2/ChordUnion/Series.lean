/-
The disjoint union of formal series of chord diagrams on circles.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.Links2.ChordUnionDegree
import Canon.Lemmas.RingTheory.GradedCompletionAction

/-!
# The disjoint union of series of chord diagrams

The Kontsevich integral of a link is a formal series `x₀ + x₁ + x₂ + ⋯` of chord diagrams on the
circles of the link, and that of two links far apart is the disjoint union of their integrals.
Since numbers of chords add under disjoint unions, the union of two series is again a series: it
collects the unions of terms by their number of chords.

## Main definitions

* `Published2.ChordUnion.unionSeries R a b`: the disjoint union of series of framed chord diagrams.
* `Published2.ChordUnion.reducedUnionSeries R a b`: the same for unframed chord diagrams.
-/

noncomputable section

namespace Published2.ChordUnion

open ChordDiagram

/-- The disjoint union of formal series of framed chord diagrams, as a bilinear map: a series `x` on
`a` circles and a series `y` on `b` circles give the series `x ⊔ y` on `a + b` circles, whose part
with `n` chords is the sum of the unions of the part of `x` with `p` chords and the part of `y` with
`q` chords, over all `p + q = n`.  The circles of `x` come first.

See more: le-murakami-ohtsuki p.31 ; le-murakami-ohtsuki p.10
Convention: coefficients in any commutative ring, where the source takes the complex numbers. -/
def unionSeries (R : Type*) [CommRing R] (a b : ℕ) :
    Space.Completed R a →ₗ[R] Space.Completed R b →ₗ[R] Space.Completed R (a + b) :=
  GradedBilin.extend (Space.degree R a) (Space.degree R b) (Space.degree R (a + b)) (union R a b)
    fun _ _ _ hx _ hy => union_mem_degree hx hy

/-- The disjoint union of formal series of unframed chord diagrams, as a bilinear map: a series `x`
on `a` circles and a series `y` on `b` circles give the series `x ⊔ y` on `a + b` circles, whose
part with `n` chords is the sum of the unions of the part of `x` with `p` chords and the part of `y`
with `q` chords, over all `p + q = n`.  The circles of `x` come first.

See more: D. Bar-Natan, On the Vassiliev knot invariants, Topology 34 (1995)
See more: le-murakami-ohtsuki p.31 ; le-murakami-ohtsuki p.10
Convention: chord diagrams with an isolated chord are zero, as for unframed links, where Le, Murakami and Ohtsuki keep the framing; coefficients in any commutative ring, where the source takes the complex numbers. -/
def reducedUnionSeries (R : Type*) [CommRing R] (a b : ℕ) :
    Completed R a →ₗ[R] Completed R b →ₗ[R] Completed R (a + b) :=
  GradedBilin.extend (ReducedSpace.degree R a) (ReducedSpace.degree R b)
    (ReducedSpace.degree R (a + b)) (reducedUnion R a b)
    fun _ _ _ hx _ hy => reducedUnion_mem_degree hx hy

end Published2.ChordUnion

end

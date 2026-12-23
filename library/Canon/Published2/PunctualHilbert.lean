import Canon.PlaneCurve.NestedHilbert
import Mathlib.Algebra.Module.SpanRank

/-!
# Strata of the punctual Hilbert schemes of a plane curve germ

A point of the punctual Hilbert scheme of `l` points of a plane curve germ is an ideal of colength
`l` in the local ring of the germ.  The ideals with the same minimal number of generators form a
stratum.  The series of Oblomkov and Shende sums the Euler characteristics of the strata.

## Main definitions

* `Published2.PunctualHilbert.generatorStratum f l k`: the ideals of colength `l` that need exactly
  `k` generators.
-/

namespace Published2.PunctualHilbert

open PlaneCurve

/-- The **stratum** `m⁻¹(k)` of the punctual Hilbert scheme of `l` points of the plane curve germ
`f = 0`, where `m` is the function that takes a point to the minimal number of generators of its
ideal.  It consists of the ideals of colength `l` in the local ring that `k` elements generate, and
no fewer.  Its topology is that of the Hilbert scheme.

See more: maulik-stable-pairs-homfly p.2 ; ors-hilbert-scheme-plane p.3
Convention: the local ring is that of convergent power series, which has the same ideals of finite colength as its completion; an ideal of colength `l` is given by its image in the quotient of the local ring by the power `l` of the maximal ideal. -/
def generatorStratum (f : convergentSeries) (l k : ℕ) : Set (nestedHilbertSpace f l 0) :=
  {W | ∃ I : Ideal (LocalRing f), Module.rank ℂ (LocalRing f ⧸ I) = l ∧
    truncate f l I = W.1.1.toSubmodule ∧ I.spanRank = k}

end Published2.PunctualHilbert

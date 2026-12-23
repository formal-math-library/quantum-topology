/-
Core circles of solid tori and the complement of the cores.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# Cores of solid tori

The solid torus is `S¹ × D²`, the unit circle times the closed unit disc of the complex plane.  A
tubular neighbourhood of a link in a space `X` is a family of disjoint solid tori in `X`, and the
link is the union of their core circles, the images of `S¹ × {0}`.

## Main definitions

* `Published2.SolidTori.core f`: the core circle of the solid torus parametrised by `f`.
* `Published2.SolidTori.coresComplement ν`: the complement of the cores of a family of solid tori.
-/

open Metric

namespace Published2.SolidTori

variable {X ι : Type*}

/-- The core circle of a solid torus in `X` that is parametrised by a map `f : S¹ × D² → X`: the
image of the circle `S¹ × {0}`.

See more: purcell-hyperbolic-knot-theory p.14
Convention: defined for every map of the solid torus into a set; the source's maps are embeddings into the 3-sphere. -/
def core (f : Circle × closedBall (0 : ℂ) 1 → X) : Set X :=
  Set.range fun z => f (z, 0)

/-- The complement in `X` of the core circles of a family of solid tori `ν i : S¹ × D² → X`.  When
the solid tori are tubular neighbourhoods of the components of a link, this is the complement of
the link.

See more: purcell-hyperbolic-knot-theory p.14
Convention: defined for every family of maps of the solid torus into a set; the source's case is a tubular neighbourhood of a link in the 3-sphere. -/
def coresComplement (ν : ι → Circle × closedBall (0 : ℂ) 1 → X) : Set X :=
  (⋃ i, core (ν i))ᶜ

end Published2.SolidTori

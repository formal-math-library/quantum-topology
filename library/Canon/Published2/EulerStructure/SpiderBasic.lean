/-
Spiders: arcs from one point to points of given cells (Turaev).
-/
import Mathlib.Topology.Path

/-!
# Spiders

A *spider* consists of a point, its body, and of arcs, its legs, which run from the body to one
point in each of given cells.  The cells are the cells of a fundamental family in a covering of a
CW complex `X`, or simply the open cells of `X`.

## Main definitions

* `Published2.EulerStructure.Spider C`: the spiders with one leg for each member of a family `C`
  of subsets of a space.
-/

namespace Published2.EulerStructure

/-- A **spider** in a space `E`, for a family `C` of subsets of `E` (open cells, in the source):
a point `body` of `E` and, for every index `c`, an arc `leg c` in `E` which joins the body to a
point `foot c` of `C c`.

See more: turaev-surgery-formula-torsions-sw p.15
Convention: an arc is a path, a continuous map of the unit interval that need not be injective; it is parametrised from the body to the foot, and its orientation is put in as a sign in the chain of the spider. -/
structure Spider {ι E : Type*} [TopologicalSpace E] (C : ι → Set E) where
  /-- The point at which all the legs start. -/
  body : E
  /-- The points at which the legs end, one in each set of the family. -/
  foot : ∀ c, C c
  /-- The legs. -/
  leg : ∀ c, Path body (foot c : E)

end Published2.EulerStructure

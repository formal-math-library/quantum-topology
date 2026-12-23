/-
Families of essential curves on a surface that are not homotopic to each other, in minimal position.
-/
import Canon.Published2.CurveHomotopy
import Canon.Published2.CurvePosition
import Canon.Surface.CurveGraph

/-!
# Distinct curves in minimal position

Let finitely many curves on a surface be essential, no two of them isotopic, any two of them meet as
little as possible, and no three of them meet each other in pairs.  By the first part of the
Alexander method, curves that are isotopic to them one by one and have the same properties are
isotopic to them all at once.  Only the second part of the method is about curves that cut the
surface into discs: what a mapping class does to them determines it.  As in `Canon.Surface.Curve`,
the curves are subsets of the surface.

## Main definition

* `Published2.CurvePosition.AreDistinct c`: the curves `c i` have these properties.
-/

namespace Published2.CurvePosition

variable {X : Type*} [TopologicalSpace X]

/-- The simple closed curves `c i` on a surface `X` are **distinct curves in minimal position**:
they are essential and pairwise in minimal position, no two of them are homotopic, and of any three
of them two are disjoint.  Then curves isotopic to the `c i` one by one and with the same properties
are isotopic to them all at once.

See more: Shapiro, An Alexander method for infinite-type surfaces, arXiv:2107.06909, Section 1,
Alexander systems, properties 1-3; Massuyeau, Lectures on mapping class groups, braid groups and
formality, Definition 1.10
Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Hernández Hernández, Morales and Valdez, The Alexander method for infinite-type surfaces,
arXiv:1703.00407, Definition 3.1 (conditions 1 to 3)
Convention: the curves need not fill the surface, as in the first part of the Alexander method; closed curves only, where the usual statement admits arcs; homotopic for isotopic, the same for essential curves; no boundary, and punctures are not points of the surface; any family, where the usual statement has finitely many. -/
structure AreDistinct {ι : Type*} (c : ι → Set X) : Prop extends ArePairwiseMinimal c where
  /-- Every curve is essential. -/
  isEssentialCurve : ∀ i, Surface.IsEssentialCurve (c i)
  /-- Curves with different indices are not homotopic. -/
  not_isHomotopic : ∀ i j, i ≠ j → ¬ CurveHomotopy.IsHomotopic (c i) (c j)
  /-- Of three curves with different indices two are disjoint. -/
  exists_disjoint : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    Disjoint (c i) (c j) ∨ Disjoint (c j) (c k) ∨ Disjoint (c i) (c k)

end Published2.CurvePosition

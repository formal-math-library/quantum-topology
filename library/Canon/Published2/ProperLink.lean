/-
Proper links with arcs and circles: their end points, links in the usual sense, and links among the
singular links.
-/
import Canon.Lemmas.Clasper.SingularLink

/-!
# Proper links, links and singular links

A proper link of a pattern is a proper embedding of some intervals and circles in a manifold with
boundary, and two of them are equivalent when an ambient isotopy relative to the end points carries
one to the other.  This file relates these links to their end points, to links in the usual sense
and to singular links.

## Main definitions

* `Published2.ProperLink.endPoints`: the end points of the arcs of a class of proper links.
* `Published2.ProperLink.ofLink`: a knot or link in the usual sense as a proper link without arcs.
* `Published2.ProperLink.toSingularLink`: a proper link as a singular link without double points.
-/

open scoped Manifold ContDiff

namespace Published2.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The end points of the arcs of a class `τ` of equivalent proper links with `a` arcs: the class
of a link `γ` has the value `γ.arc i 0`, the initial point of the `i`-th arc, at `(i, false)`, and
the value `γ.arc i 1`, its final point, at `(i, true)`.  Equivalent links have the same end points:
they are links of one pattern, and the ambient isotopy keeps the end points fixed.

See more: habiro-claspers p.6
Convention: the boundary points of the `a` intervals are named `(i, false)` and `(i, true)`, the initial and the final point of the `i`-th interval, so that the value is the restriction to the boundary points of the embedding. -/
def endPoints {P : Fin a × Bool → M}
    (τ : Quot (Clasper.Link.Equivalent (I := I) (P := P) (c := c))) : Fin a × Bool → M :=
  Quot.lift (fun γ e => γ.arc e.1 (if e.2 then (1 : unitInterval) else (0 : unitInterval)))
    (fun γ γ' _ => funext fun e => (γ.endPoint_eq e).trans (γ'.endPoint_eq e).symm) τ

/-- A link `L` in the usual sense, a disjoint union of `c` embedded circles in the interior of `M`,
regarded as a proper link without arcs: its circles are the components of `L`.  For one component
this is a knot, regarded as a proper link with one closed component and no arcs.

See more: habiro-claspers p.6
See more: habiro-claspers p.7
Convention: `M` is a manifold of any dimension with or without boundary; a proper embedding of circles avoids the boundary, which is a condition on `L` and holds for every link when `M` has no boundary, such as `ℝ³`; the pattern `P` of a link without arcs places no point. -/
def ofLink {P : Fin 0 × Bool → M} (L : Knot.Link I M c) (hL : ∀ j s, L j s ∈ I.interior M) :
    Clasper.Link I M P c where
  toLink := L
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' := hL

/-- A proper link regarded as a singular link of the same pattern: the arcs and circles are the
same, and the set of double points is empty.

See more: habiro-claspers p.46
Convention: the number of double points of a singular link may be zero, and the singular links without double points are the links. -/
def toSingularLink {P : Fin a × Bool → M} (γ : Clasper.Link I M P c) :
    Clasper.SingularLink I M P c :=
  Clasper.SingularLink.ofLink γ

end Published2.ProperLink

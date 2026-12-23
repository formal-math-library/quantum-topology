import Canon.Lemmas.PlanarAlgebra.Annular.Gluing

/-!
# Composition of annular diagrams

Two annular diagrams are composed by gluing the outer circle of the first to the inner circle of
the second. The closed curves that bound discs are erased and counted; each becomes a factor `δ`
in the annular Temperley–Lieb category.

## Main definitions

* `AnnularTL.Diagram.comp`: the glued diagram without the curves that bound discs.
* `AnnularTL.Diagram.circles`: the number of curves that are erased.
-/

namespace AnnularTL.Diagram

variable {n p s : ℕ}

/-- The reduced composite `E ∘ D` of a diagram `D` from `n` to `p` points and a diagram `E` from
`p` to `s` points: the annuli are glued along the circle with `p` points and the closed curves
that bound discs are taken away. Their number is `Diagram.circles E D`: in the annular
Temperley–Lieb category at loop value `δ` the product of `E` and `D` is
`δ ^ E.circles D • E.comp D`, as in `AnnularTL.AffineTL`. Gluing descends to the classes up to
whole turns (`Diagram.LooselyEquivalent.comp`).

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §1: the composite `μ ∘ λ` of affine diagrams and the number `m(μ, λ)` of circles removed)
See more: jones-annular-structure-subfactors p.5
Convention: the diagram half of the product `δ ^ m • (E ∘ D)`, its exponent `m` being `Diagram.circles E D`: no scalar is in a diagram, so none is set to `1`; isotopies fix both circles, whole turns being `Diagram.LooselyEquivalent`; ± enter by `Diagram.IsShaded`. -/
def comp (E : Diagram p s) (D : Diagram n p) : Diagram n s where
  arc := Gluing.arc E D
  arc_arc := Gluing.arc_arc E D
  arc_ne := Gluing.arc_ne E D
  arc_translate := Gluing.arc_translate E D
  noncrossing := Gluing.noncrossing E D
  loops := D.loops + E.loops + Gluing.essentialCircles E D
  loops_eq_zero := Gluing.loops_eq_zero E D

/-- The number of closed curves bounding discs that the gluing of `D` and `E` creates: the
exponent of `δ` by which `Diagram.comp E D` is multiplied in the product of the two diagrams.

See more: jones-annular-structure-subfactors p.5 -/
def circles (E : Diagram p s) (D : Diagram n p) : ℕ :=
  Gluing.contractibleCircles E D

end AnnularTL.Diagram

/-
Cutting a surface along a simple closed curve and capping the two new boundary circles.
-/
import Canon.Published2.Surface.Capping

/-!
# Cut and cap

A two-sided simple closed curve `c` on a surface `X` can be cut open.  The cut surface `S` has two
new boundary circles, which are copies of `c`, and gluing discs to them gives a surface `Y` without
these circles.  It has the two centres of the discs as new marked points.

## Main definitions

* `Published2.Surface.IsCutAndCap c π e D`: the surface `Y` is obtained from `X` by cutting along
  `c` and capping.
-/

open Set Topology

namespace Published2.Surface

/-- The surface `Y` is obtained from the surface `X` by **cutting along the simple closed curve `c`
and capping** the two new boundary circles with discs.  The surface `S` is `X` cut along `c`: the
map `π : S → X` glues two boundary circles of `S` to each other, which gives `c`, and changes
nothing else.  The surface `Y` is `S`, embedded by `e`, with the discs `D 0` and `D 1` glued to the
two circles.  The centres `D 0 0` and `D 1 0` of the discs are the new marked points of `Y`.

See more: kuperberg-what-is-a-virtual-link p.1
See more: andersen-ueno-rt-from-cft p.2
See more: bdsv-modular-categories-bordism p.3
Convention: stated for topological spaces, the surfaces being the case of interest; the curve has two sides, as every simple closed curve in an oriented surface does; orientations, tangent vectors at the marked points and lagrangian subspaces are not part of the notion. -/
structure IsCutAndCap {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] (c : Set X) (π : S → X) (e : S → Y) (D : Fin 2 → ℂ → Y) : Prop where
  /-- The surface `X` is glued from the cut surface. -/
  isQuotientMap : IsQuotientMap π
  /-- The surface `Y` is the cut surface with two discs. -/
  isCapping : IsCapping e D
  /-- Each of the two capped circles is a copy of the curve. -/
  bijOn_circle : ∀ i, BijOn π (cappedCircle e D i) c
  /-- Nothing is glued outside the curve. -/
  bijOn_compl : BijOn π (⋃ i, cappedCircle e D i)ᶜ cᶜ

end Published2.Surface

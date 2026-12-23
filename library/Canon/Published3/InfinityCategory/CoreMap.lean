/-
The map of cores that a map of infinity-categories induces.
-/
import Canon.InfinityCat.ClassifyingDiagram

/-!
# The core functor on maps

The core of an infinity-category `X` is its largest sub-Kan-complex, which is `InfinityCat.core X`.
A map of infinity-categories sends invertible edges to invertible edges, so it restricts to a map
of the cores.

## Main definitions

* `Published3.InfinityCore.map φ`: the map of cores that `φ : X ⟶ Y` induces.
-/

universe u

open CategoryTheory InfinityCat

namespace Published3.InfinityCore

/-- The map of cores that a map `φ : X ⟶ Y` of infinity-categories induces: the value at `φ` of the
core functor, which is right adjoint to the inclusion of Kan complexes in infinity-categories.  It
sends a simplex of `X` with invertible edges to its image under `φ`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.43; Cisinski (2019), Higher Categories and Homotopical Algebra, p.123.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 1.2.5.3 and the paragraph after
it; Riehl, Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.2.5; Riehl, Verity, The comprehension construction, arXiv:1706.10023,
5.2
Convention: stated for all simplicial sets, where the sources take infinity-categories. -/
def map {X Y : SSet.{u}} (φ : X ⟶ Y) : (core X : SSet.{u}) ⟶ (core Y : SSet.{u}) :=
  coreMap φ

end Published3.InfinityCore

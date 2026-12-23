import Canon.Lemmas.Links2.CoherentDiagram.Cube
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Homotopy coherent diagrams of shape a linear order

## Main definitions

* `Published2.topologicalThickening J`: the topological category `|ℭ[Δᴶ]|`.
* `Published2.CoherentDiagram J C`: the homotopy coherent diagrams of shape `J` in `C`.
* `Published2.CoherentDiagram.restrict F f hf`: the restriction of a diagram along a monotone map.
-/

universe v u

open CategoryTheory

namespace Published2

open TopologicalThickening

/-- The **topological category `|ℭ[Δᴶ]|`** that thickens the linear order `J`.  Its objects are the
elements of `J`.  A morphism from `i` to `j` is a coordinate in `[0, 1]` for every element strictly
between `i` and `j`, so that the morphisms form a cube, which is a point for `i = j`; for `j < i`
there are none.  For `i < j < k` the composite of two morphisms from `i` to `j` and from `j` to `k`
has the coordinates of both, and the coordinate `1` at `j`.

See more: lurie-htt p.39
Convention: a morphism is represented by the function on `J` with its coordinates as values, one at `i` and `j`, and zero outside `[i, j]`; if `J` is infinite, the cube has the product topology. -/
@[reducible] def topologicalThickening (J : Type v) [LinearOrder J] : EnrichedCategory TopCat.{v} J where
  Hom i j := TopCat.of (Cube i j)
  id i := TopCat.ofHom ⟨fun _ => Cube.id i, continuous_const⟩
  comp i j k := TopCat.ofHom ⟨fun p => p.1.comp p.2, Cube.continuous_comp i j k⟩
  id_comp i j := by ext p; exact Cube.id_comp (i := i) (j := j) p
  comp_id i j := by ext p; exact Cube.comp_id (i := i) (j := j) p
  assoc i j k l := by
    ext p
    exact Cube.comp_assoc (i := i) (j := j) (k := k) (l := l) p.1 p.2.1 p.2.2

/-- A **homotopy coherent diagram** of shape the linear order `J` in the topological category `C`: a
functor of topological categories from `|ℭ[Δᴶ]|` to `C`.  It has an object `F j` for every `j`, and
for `i ≤ j` a family of morphisms from `F i` to `F j` that depends continuously on a point of the
cube `[0, 1]ᴷ`, where `K` is the set of the `k` with `i < k < j`; where the coordinate of `k` is `1`
it is the composite of a morphism from `F i` to `F k` and one from `F k` to `F j`.

Original citation: Riehl (2014), Categorical homotopy theory, p.242.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Definition II.2.1; prose after
Corollary II.2.6; Riehl, Homotopical categories, arXiv:1904.00886; Riehl, Verity, Recognizing
quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834
See more: lurie-htt p.41
Convention: topological categories are enriched in all topological spaces with the product topology, not only in the compactly generated ones with their product. -/
abbrev CoherentDiagram (J : Type v) [LinearOrder J] (C : Type u) [EnrichedCategory TopCat.{v} C] :=
  letI := topologicalThickening J
  EnrichedFunctor TopCat.{v} J C

/-- The **restriction** of a homotopy coherent diagram `F` of shape `K` along a monotone map
`f : J → K`: it has the object `F (f j)` at `j`, and its family of morphisms from `F (f i)` to
`F (f j)` is that of `F` at the function which has at `k` the maximum of the values of the given
function on the fibre of `f` at `k`, and zero if the fibre is empty.  For the monotone maps between
the orders `{0, …, n}` these are the simplicial operators of the topological nerve of `C`.

See more: lurie-htt p.39-40
Convention: the fibres of `f` are finite, as they are for a finite `J` and for an injective `f`. -/
noncomputable def CoherentDiagram.restrict {J K : Type v} [LinearOrder J] [LinearOrder K] {C : Type u}
    [EnrichedCategory TopCat.{v} C] (F : CoherentDiagram K C) (f : J →o K)
    (hf : ∀ k, (f ⁻¹' {k}).Finite) : CoherentDiagram J C :=
  letI := topologicalThickening J
  letI := topologicalThickening K
  EnrichedFunctor.comp TopCat.{v} (D := K)
    { obj := f
      map i j := TopCat.ofHom ⟨Cube.map f hf, Cube.continuous_map f hf i j⟩
      map_id i := by ext; exact Cube.map_id f hf i
      map_comp i j k := by ext p; exact Cube.map_comp f hf p.1 p.2 } F

end Published2

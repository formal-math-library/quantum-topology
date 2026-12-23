/-
Sutured and pointed Heegaard diagrams.
-/
import Canon.Manifold.Intersection
import Canon.Surface.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Heegaard diagrams on smooth surfaces

A Heegaard diagram is a compact oriented surface with two families of circles, the `α`-circles and
the `β`-circles.  Circles of one family are disjoint, and circles of different families may meet.
A sutured diagram is such a surface, with or without boundary, and circles in its interior.  In a
pointed diagram the surface is closed, each family has as many circles as the genus says and does
not separate it, and there is a basepoint.

## Main definitions

* `Published2.Heegaard.IsSuturedDiagram o α β`: the surface with the orientation `o` and the circles
  `α i` and `β j` is a sutured Heegaard diagram.
* `Published2.Heegaard.IsPointedDiagram o α β z`: with the basepoint `z` it is a pointed Heegaard
  diagram.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Heegaard

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold J ∞ S]

/-- The surface `S` with the orientation `o`, the circles `α i` and the circles `β j` is a **sutured
Heegaard diagram**: it is a compact surface, all the circles are smoothly embedded in its interior,
and the circles of each family are pairwise disjoint.

See more: juhasz-holomorphic-discs-sutured p.4
Convention: the finitely many curves of a family are numbered and parametrised by the unit circle; the surface may be closed. -/
structure IsSuturedDiagram [T2Space S] {ι κ : Type*} [Finite ι] [Finite κ]
    (o : Manifold.Orientation J S) (α : ι → Circle → S) (β : κ → Circle → S) : Prop where
  /-- The manifold has dimension two. -/
  finrank_eq_two : Module.finrank ℝ E = 2
  /-- The surface is compact. -/
  compactSpace : CompactSpace S
  /-- The circles of the first family are smoothly embedded. -/
  isSmoothEmbedding_left : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (α i)
  /-- The circles of the second family are smoothly embedded. -/
  isSmoothEmbedding_right : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) J ∞ (β j)
  /-- The circles of the first family lie in the interior of the surface. -/
  isInteriorPoint_left : ∀ i z, J.IsInteriorPoint (α i z)
  /-- The circles of the second family lie in the interior of the surface. -/
  isInteriorPoint_right : ∀ j z, J.IsInteriorPoint (β j z)
  /-- Different circles of the first family are disjoint. -/
  disjoint_left : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))
  /-- Different circles of the second family are disjoint. -/
  disjoint_right : Pairwise fun j j' => Disjoint (range (β j)) (range (β j'))

/-- The surface `S` with the orientation `o`, the circles `α 0, …, α (g - 1)` and
`β 0, …, β (g - 1)` and the basepoint `z` is a **pointed Heegaard diagram**: the surface is closed
of genus `g`, the circles of each family are pairwise disjoint, those of different families are
transverse, the basepoint lies on none of them, and the surface stays connected without the first
family and without the second.

See more: lot-bordered-heegaard-floer p.36 ; ozsvath-szabo-holomorphic-disks p.11
Convention: circles are parametrised by the unit circle. -/
structure IsPointedDiagram [T2Space S] {g : ℕ} (o : Manifold.Orientation J S)
    (α β : Fin g → Circle → S) (z : S) : Prop extends IsSuturedDiagram o α β where
  /-- The surface is closed of genus `g`. -/
  isOfType : Surface.IsOfType S g 0 0
  /-- Circles of different families are transverse. -/
  transverse : ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) J (α i) (β j)
  /-- The basepoint lies on no circle. -/
  basepoint_notMem : z ∉ (⋃ i, range (α i)) ∪ ⋃ j, range (β j)
  /-- The surface stays connected without the circles of the first family. -/
  isConnected_left : IsConnected (⋃ i, range (α i))ᶜ
  /-- The surface stays connected without the circles of the second family. -/
  isConnected_right : IsConnected (⋃ j, range (β j))ᶜ

end Published2.Heegaard
